import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10f1c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb6565234)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbf57723a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438841) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x85)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1942a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba56d236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f23c)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x11518f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x2022043f841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101153) (leaf 0xc8589310)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8569236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122894)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842f859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x123896)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xee19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4d82302)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c15d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x12e25449883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c4e89b)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e3346584b)) (.fork (leaf 0xe619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1422744d81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xcb58f240)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12581a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb355f2bc)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394568a5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb956b236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842e821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd4da2246)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be35c4f897)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a88d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20238440861)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161ef)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb224a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba354668c5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcad8e240)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x133836))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd9dac248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f2fc)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d4568a5)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120810)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xce18c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec4e89b)) (leaf 0x10f1a5)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc7d8830e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xce19431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc31833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12589a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11a804)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c32849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d88f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xe618c29833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1b235c6a8d3)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11d88a)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b124a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5d64234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c0f3444f918e23140f341dd83ba296a225c71b14b1111e51b8a3914e5110e2358acf08d9107e533820f083d07260e481f487ff1ed41ff44418f46297a198c33114c5107e29f852c869f29841a78ad106950d3e1a78a60883b08942b7441b881a298205ac0b514b9106652c87b507f9103e2948a6688131fbc42843ff927e193c34843fd94b2171c4de871a86070c0c17e81e2811b119c237808d091e07c21f4ca5b02e613bc0e943d584061dfc37b86ee879b05cc23e43c994ce1dfc5128a0a878329740b3826683af075c52d43bf8ac214921d9c95512be29ca1d7c56314b90e2e485838a875724ec4998a72874b0e041c181e286630cc446f838b921e07d21beca5d0ac20d9e059825c86b7048c09281f0868b2b243c84343946a2894296434194ba099c55b8262867f02cc52e433194c6236c0e488de865b0de41ba81e286570d541ad81f086533bbc77f42b38566352a193c2b31a910c8e1598d4686430acc6a2431f8566350a116c22d18c50c361168c60861708b462f4305845a317217dc22d18b508c61188c5485f308c462942f78462314217ac231189d0bce1188c4c846f08dc61b42f1846e30d2177c23718650bb611b8c3085d708dc61742e98016309a173c27b17a10b9613d8bce85c709ec5e642db84f62f2a165c17b175d096e12d8b9e857f096c5ce426984d22e4214fc269171d08ce5c0829f04662dca15ec29f16dd0ae652a85ea80a3293c02842b78e9e1bf439040818102078a15ac11914ad0ace69f80011a810ac644f88a314e5074e0e98a5a855f295c530805d069e00f408c42ab94ae0454016811a84f3260c4c281e6849b29643908af30e3d08ee5d38ba9015718840558a62846f30ac1018c2c84633124625817582ea2972117cc39155e30ea116cc5704123162115c65114bd05f660b8c15154e2faa005c00b18223002005c2ab02fa09ec5e98239178a09e45da825b174a08bc1168231046e08ec115800b1dfa3bec59a400b80162d0a115c22b16a108ee11d8b5a846f08dc5b4423184622de2116c22d171108be1268b9682fb09ec11c817b04b609a45f38be917aa2f5c5e88bc117862edc5d88b9f17220abc119822f16e22dcc5b68b6102fa2d7a157cb8116f6040452b42ab84f608e40bd8bfb17fa2fac1518be317a22f0c5d78ba7152a2ea2151cbeb17aa2a845eb429f853e2d740fc8b5e853f08bc5b0427b978e08145e4423982f609e45d9417b84f60a7c11c8233045e2e0c5c28b7d16e22dcc5b68b6102f62d7a14fc269172509ee12d8ba084f309e4134824d172909e612d8ba284d32e2c0018b8c84b72e641008b9a849b08b411c8b86845b08c41168b76846308dc1188b66846f08ec11b8b58847708ec1268efb1df22cca126c00b168108ee1158b4e847308b41198b74845b08c41168b64846308dc1188b56846f08dc11c8ef91dee2cc211cc00b167d08de1158b4c846708b41178b62845b08c41168b54846308c41198ef71dea2cba119c00b167908c61158b4a845f08b45a9822f04623bcc7788b2a8463002c59c422f84562d1a116c22d045e3bd47798b2c845f002c59d422d969208ae5298b448017293c59b400980122bc4005422980122bbc005422580122bb4005422180122bac005421d80122b8c005400780122b2c0054005800a2a0c0034209800a2a040034205800a29fc0034003800a29f40034001800229ec0014203800229e40014201800229dc00141f9800229d400141f594aa294453741f194a6293c53641e794a2295453541e3949e294c53441d98016293400441d18016292c00441cf948e002a0e6c9e70015072e40c80068393205c00341c7902a001a0e2c811000d070e407800683771f6c00541b38e22001a0d8c6e70005069e31a8006834b18cc003419f8c0a000a0cdc603000d06263008006830f17fc00341858bf2001a0c1c5f7000d06062fa800682ff17cc003417d8b5e000a0bdc5ad000505e600385ab000905de00385a90009052e00385a70009052600385a50009051e00385a30009051600385a10009050e001859f00010506001859d000104fe001859b000104f60018599000104ae00185970001048600185950001044e004859100150446004858f0015043e004858b0015042e0048589001504262c18008820b15f400440ff883a002207cc2f90009037e17b800481bb0bd400240d385e60012064c2f10009031e1778004818b0bac00240c385d20012060c2e7000902fe15c8000817b0ac400040bb855e000205cc2ab001102de0c480048123061c002408f830a0012046c1830009022e0c08004811305fc002408782f60012042c177000902060a5800080ff051c000407d828a000203dc0c9000901e6063800480ef0314002407581860012039c0c1000901c605f800480df02f4002406d81760012034c0b90009013e05b800480930234000404781160002020c089000100f603f8004807701f4002403980f6001201bc079000900ce03b8004806301d4002402f80e60012016c071000900ae0378004805300cc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8a4521468d934e13f4530468b840610a40aa814c8bab29643a985d48127080406680b3012517de51185f68ba708042e9459f84da05642cf859c8b0f080c27c45838922160a15dc001058a109c15d456b8c8e15aa279ca3b079a297215bc2b714b1102e15187d4801313cc004840b0aee161a296c0c701be11aa0c5c209092205a40f0815b031514a6533852d15c214a208cc11902391a1e3cf8a5e8197081406546838e9a296a340c52d14cd14be2978a668cff1c8c52c439b8736298a33ec0010fcd160611485808cf71e7452f467991c2298a33bc8ff14c919d646e8a628cd7000415d466991be298a333c21d12ed1996101814c87330e64531439d873a298a1cfc39f14c50e8e1d18a628843087421043a18742298a331c2010125196e0fc80348cb308240c54505844214120eac1d514b507060e08a588107000c04141b7836e29620dec1bd14b106fe0df8a58855b080c377426184c22972131c26314b9097e12f8a5c800f001c156426584ca29721a4c34914c1195e38f8a588cab1c8452c46538e362962328c22914850d461a88a60868f0d1c530464991fa2992322ca0f14cd190e5048a668c831e8c52f463f9422299a31eca0d14cd18ee5058a66822f045c52b4115822a295a293c52714cd18e6100860e8b9b1e7c52f449b8f36297a24ac0090b0d0bbe24a849b14e10b8e52c89bd0e3d013602685cd14b109a617782e3183e05f46108c01180a2fbc1348bd504562f5a171c2e3180118de701854b1c0918d63ce8a5e8073297c3da8038837306e452c463386220c640f1463181b603640f1462f94b6065c0b681d28c5b296c0b381ed03a9077652d816703c20772315cc990eae326a314c42f03c5046e08d8a568c4f269c58d89a08bdb17b45bf42e385c6302222bc4571d85189622b8ec0847708ec5d545dd8bba2eea311c2ff14c1188653187fb129a236a308ce9d09fa3a7a306c2431562091a305c4f709ce29c21fdca6307f618263fd88e286bb36c41ae8db28c0f380c4888e048c0b0cb41f883e08c071d8410381f5000a07c2300cd250546348a2ffc3d9153e0f8a2fec173090917ee1d2853083b7076c52d45f9943e286453945f7944a28a453182d108cd17d653082ff081a16aa2f9c2d10aa2119a2d9c90d121229ca1dfc8ad11620efc533434d859a123c23542e9941a22b453142e589ea064426442cb905e0a9e2df88508547297c52b82a70f9a296a13dc1610b0908e61d6891114c508de1a68a60846310ac2678466845f07e42d9422d916e22cc0f3417b9b620dac6d9400b845e17cc116823104b6311c11b82e50596002c0bd823904f6309c61482a305d22f5c60b866117510ba65d78bc305d22f5460a8bb701fa295a174cbd1177e2f3c5f28bf718023032165c2cb17be0ba40be8bf285cb0ba40be82e517ee303c0058c288be73194637422f990632042f98c71045e31ca2f9c25b18860be418682f198ca31b212dc2f10be60b8c607825b05ca2fe22f9cc2505c6302460042e384b62fd45f982a304d308cc5ed425b84660b2c5f0423385c617cc2fa825b04d217b411945f584762eb22f9c5dd177917b652b8b7b00d62df22f5cd31000e34ca2f3cd6b000a35b22f2ca611af20c5c6bd441394ae38dc2098e388a833a4c4df8e9488af115c75f85411d79115e22b8a668bc73b7c1148ee085cf3b9c0048ee885cb0b2c5f282e70bba08e45e042cb85ca178c11d82ca8bc717745df45e194c2357c1708d5c84bb097452e45df884602320ebca5b03ca016c0eb45dd976e02d45dc45db982a305c2ecc6e10dbe07d22ebc82d127e16f442845d58b821c8a2e9c8bb0c2e183a24cce79093239ea2e7ca630b9e2c8447045cf91b2298a2d8ca6714122c84507426784ce29722d7c04f00da09022d6c07b00ea09022d5ca61065607c42d4c05d069d169e4bd897d03cd169638e8a588b47018c1a345a1841608340f1459f952e09122cec26d02b2091a2a4c54904e2090a2cdc20d01251666268842d08cd165e247849103e11656530834d06a22a3452b4593913a229c0fa459194c61fec49c88b5144216322c7ca6311be2c54470458d91b6298a043c25d04c6021c2c5c26f03e116264da8829134516161208a910489160e0ad84428aff12440ad846a8afb12440ad846c8adf121c55a848080d701ac530456d8dc61b94539456b8c2e1a4201cca5f0f061e72013c3e914b9009601c8027004a295c530840d069d15a641381e688af3af475f8457144e298a2b1c7b50f39152e490891b03e914ae4148983134514964808a648a3f20a4428434b86962982289cc9f1969141e674827319d5047608e8a568a07238c53145018a8e091227fca5b03ba2ad40eb44f98df21bba278ca590e5e1c72274cea704423aa226dc6f903cd047e14d811e89af047c52b44c783ea1fd4471411994ae2a6408c44c387ba2b7c1ec40b5816a295a25ecdd51bd112be721821d1c8911ce7648472894f10ac293449394c213d41a54475917e23241ec445588aa3b4a239c4551da1118e2318a62838b109423941c38386071442741cb94b21ed40d9ca590e3a06cc38d41c9834e07d40e481cb109d11ce5338561083d118e1cf8acf074107260d381c888c31d443aa8a7288bf39e42498e7a88b32964394871c88af3af42a98ebe88ab3b341128ece88a72b841f044518f0a)) (q (ReplayFast.packedGroup 6 0x2440f8474b8e9621623cdc36303e11bf62b08530815f29643a786fd056e2bdc33f4095815e02523cbc4cb14e11e563a781f48f27117c73f4791814e1dc22a2ce6d1cf90a7e64c81f7193508ce2a2841c82fb08cc0be829e88bb1174242478d9b1e36920f4cc9903d2326a3c5cc3b02c230e2379c2790de51e261c586128f0f159c2b0863c89031204568848485ab298c3fe8a4f05a91df64de89bf0ed22962078c0f10c191dd6178830c8ee732643b08c9a8ee3057c11f476d8a7e14c23b2c9830ec91da60af846c8ecf26f44d141a78a06069c2c647658fde19f20c3c7fd030d1d8e2d985028ebf0c5418781e28eb702c4065475999321d7464d405b80b607523aacd4d05a6353a3a6cd4d0ffa353a398c48d0e611bc637882ac8e972bdc42b4749855a079a379c1e70de60ab23a3cdfb1c21025604a86628e8b103452b46eb80ca1baa3a1c9b1137629ca39dcb0b0b491cd67318e711cfd1cce20685fe847308e40f84731891629c2397c3df15ae0f6a394ccc719b91c8e4de88528e4326f430ec8531626215230ac6150c71066e2e28853033616922dcc5b9045d061e428818710b1131e531833107161874263471f871607d43fa867885cb1344172471d94c61fec519858c8e37171c4e3885089cb139426440d78f6a1e9a06ac0d501ae078a38cc2611566098a38bc22f03cd1c5611782788e271c3422847118b7a08ba387c19303c51c362df822e8e1710a421381e2887f261c21f8a668e0f054c0b786648e0b1fc433e47038f5e1e9a314c1910ac629622a9c5430aa618ea216c9b713550a762168628852b0a5414e8a708ddf057c26f82d10be62b9423246ed858619aa375c03f01ae063c32d46e98432085c0f1416d82da1992373c43d0876078a372c1e103ca07c235ac0a707351aae29e85308d53299c51089790c751006200894d14c50c6e18d831d03c51a9e4bf898103cd0b2616382c90d4b298c49c858c8d47297c3d786408643394c71783208d43382470d469f9bba37e234ecddd1be51a6e6db8dcc857f0afc6d046999b1636822f5cd8b1b4d17962f585e48d2f33bc681469599de3422301ccc319b118066618cde85f70bec65a45f198ee3242175c2eb191517be63b8c8a8bcf17843558e1c8bc317843548e0a8bc30c7c3538df4863f0c7c3528dde863f0bd43518dce85eb0bd43008db885eb0afc2f38da2857f178415f82f5063e35522f0c5e11b190afe2f182bf0d42346a2f1c57b0d3e34122bdc3030d3a33c2181c3030d36336a181c3030d323312181c2fb0d2e32da17dc2f30d2a3282179c2eb05f63232175c2f305d631e201ac00f001a07e40318303006915063ae81ff0c0513e610189810f0613e2274c9730be10aa64f085ee80a70aa402942d78af60b5a119c2330d690a7e1198c05053e178c60e42f384660bcc2a08c0688af13a422b46b189d21ac2356c6ad0d611b7673b8e848db739d474246d99cee3a0a36bce751d051b5672c8e688da7396473346d19c4e0c9a367ce011c2d1b366ff8e168d97380470a46c99bfe3852363cdd51bd51b166d68dc28d8736bc6e246c18616365a159cd0f05651afe68882b28d7b339467d46bb99ce33f235cccbd199d002e0058cac8d6f002c65546b5980a0bca119c6b504662f7235acbd917e10b9e76b82e6861b3b5417342f99dae3b6a178ced51db5096e12d8c94857b096c649400b84b6002c64b4269857a31ea12dc6b505e20c3417c826904b6311235ac2bd18fd1ace15e8c7c85cf3b6417344559d96115222bcebb08ad1ac675c84568c4b3adc31246af9d6a1892274ce9109d11ab674784e88bdb3a342f645dd9d1617b2257ce890bb90c9e71a8326864738cc19144139c6212bc2098e3c895f12bc72446ab9c0e1aa66f886a79bb61a966e586a39b6a18066cf85e78bc23622185cd5b06150c166ac830485ef355c17b45e59aa60bd22f0c31f0bca179c6a885e11ac1179e2f38d6e8bcb17946be42b39a420aca176cd1f05d90b6e68e82da8bd7346415f431f8d420c7c2f58d170c02349a2f5c5eb1a691a86680869f99da1a7666b869b99821a666598697993a1a5664482fb85d631d2179cc1b053d0bae2f1869505f60bcc61e8c1905d51a566328c668bc7300c2a0cbd917d908ee5b6823a86532dac11d42e786520b9c2f18ee485cf0b9c7764329865215042f18ee28a830b9c77544e989d23a942a08e9a89d313a475745ed8bda3a8c2a08e988bdb13a475645dd8bba3a842a08e968bbb13a47554327864e104c7204327895e3932191c323082638fa191c4af1c950c8619084131c750c862578e4686170c2c19085e11ad10c862f38d76861717946c24305860a0c2c2f08d668617179c6ba43058bca360a17bc2f7060a17846b243058bce35ca17bc5e51b010bd617a82f70bc2358a17bc5e71ae10bd62f28d7e85670acc17a86011a5d0bd62f58d3c85db0c9c17686011a590bb62f58d3a85b70c8c16d86011a550b6e2f58d38857f0c8415f86011a510afe2f58d36857b0af4185826918820bda15ecc6518d50a7e14f830505ea0bb461f429f98ca31a211dc2db0bba08ec15f829f057a17b220bca57082e2982174c53f0aaa1544174441b905620c420d83d8810f021c52e459b840202cc2cd414d8406065c0b6814c87f70fc41fd461387e2298c51083fa8c1f0804309860e8453) (q (ReplayFast.packedGroup 6 0x232453247f98ff219d2466c15d08c9232e0d2879e9187091454b82468743298c1d08a9707451aee35d8cd519c1230649c88b51261069634981a50d2122f62aa8a2110d11b56115867a8da736c44528db2864f0c9c36a42f7864e1b4a16dc2db05ed0af615e8ca69017096c65446d590161b522f3c80b1cc9104e2098e091c410c2e190874d04761e2c2f34305860a1d341858d98916f0c146ca480d860a364a209c41310190c8e71283228f87159c52e44fd89fa2982146c28d0f86296244ac015112921f60a0887c8fa705043e947a1861e0dd43d046b594c6154435a44e58ac2139244cca5d0ace20021acc35914cd1f2606787c89047109c3d0476590521d92383c18d0e0d17f62b085fc86230c4444c449f9196208a24cce791cf6126424f47eb8fd6298a2f8c6b30be120fe52b80b1023520f641f883d03cd22ce3fd89b510a122ae512863c914f1dec31d48a380ca0d1a44fca2114cd226621b866a912f388c19143c994ce26141e448958dce19aa26cc4d9091611ba449c979144218fa448c70b0f42078a3cfc79f03e9223e4568a66911b1bec156411d80c60472341ca310ca106260c481810d051bc638486f0886310c421981e28b6b16d4117488b881a0f92444c7fb0e3512be52b811b1516047217dc4af0da50bce2c5826083d30bcc17d851303d232121d8c3b114ca181c53144d794ae046c54684d6809f013c0368242910f3834442c80d1c3e104a441c0210032173415180870162297238cc021003229742c580b10e3122060988a5680f701d403d824280e301c403b82428f2b1d4c3ca41f383e6001a3adc021003e00642c5875a8763380c1d88e0490ff305c60a813114ad21e6038887890fb169c3f9867c8d431a84190487b918629922b4c82d0ad121e603b8240838329640e08a89037d21de1f68a6290eb297c24d8b070c8121ce248816b09010c5e18b8a6090e303740f84073847e01cc122486f99ba33ca3f0ca590b8e1f82124c551014e092239ac5dd10161cd23adc35b0eb5162e136858a90db0ddc2a1853090d727344e985b290d3299c2b0820f0a51219e45e88c103cd177e2a882cf0bbd0bbe093812905de0d6a3cbc4cd0f2d21962dd822e893f127c5384863927e171c3494861819a033c0f1485f9016398a42ec0a70b21216e0b8848090b3186c0fa485589de1212429c65f0cba079a426c0a701561a92425c115153a045a41bca5f0cbe20da423ca6307462a4c1ce48338ef620ca422c0c706ca07c2421c56314bd20de41b8a5e9083019c249483b80ba0462419c83314b920e63d8861f0d2120de3d7867a906b1dec5128a129067053c1368584904725fc411426194ba099454c82609063019c52b4825851208fa411c8270e09208652f877b0f5e18d240fc82b0f490a46148823e903b03140f8481b8536074a1ffc5c707fd206601d8033037901a615a80690229205e52b811b023202c402e8596902b0fc41bd872e89cb299c2b38a65117e18f2103c4cb09c907fe64c8c9b03fe081c0f8408b847e022c1214813824e04a45384165829e059433244a794ce14f425345f3899e17ca408c07700e208f2170c2e114c1203e29f86fc8fa71a9c38247b9928e254453946d194c628943e3467594c61ee433a461194be193c31a44af8fa61b42190c6110fa60c82194c329095d104e3e984128d671e2c35945e58e9a179217bc74d05ed0c163a683048d831d3436042bd8f160af2134c78b04d1096e3c5825a863f08ec3a6878b063e37ca15fc23b0f161d3415f43038f1608ec18142f584761e2c3a682f51b990bae11d878b05d5178e3c5823b0bc515ee11d878b0af6340a17dc78b04760bea179c78b04760bca0bec78b047605f235cc00b0d711ab619486ac88af0ca422b46b186521ac22f6c3290bd9177619485dc8dab184436a46d38c221b4a191c7d306450c9e3e98e29064d20363088e549017184472b48098c8e192c0f347fd92a21942169c7fd05a6298a208c56509d6104415085770929201e323864b04f120160b88664900707c42cb82cf08d100de0dc8037037d20060b982648fd3298c0f387e90fde16323f1c50719ed175652c85d50b821d4c3f147ff80c6078a3f6c357084229c23f5c675162619a23f4c8b91176079a3f3ca5701a2046a3f2ca590cfe1f8e58685a488c7298c1f884628fc31efc32947df84761e2c179851305f618ac643435992f218fa1abc35706b229c23eec32b05ba0d423edc7fd072e02ac2c640a9814e02a42c647d9814209bc12347918aa21e423eac35d1b4a1f466c38d8e8e3f18443e98e5b1b3a29846c88da51b82374c6f28dfb1c22388c1918e571cc61c7c72f8e550826387c7068df71bc237443c9cdbb1b7a0d746c386988e3f0ca473987930dba1ac42ee86b788aa1abc23987d080171e2c35b87d5190a1d5438f800a8fab0af4005475583d231c2308ce4f087e3942194c61114c108ee11d85cb06511d363a6875514c51f4e71689531c551f4676e82e68e3f09a412d42cb8e3e298a0e3c5bf0596071c42947cf89da13223e6c62b18e5016602c80250cb5061e49c81868f93018c01f865a8f8f298c3fe861f0b191ee657f850280af009402b865a8efb26d43be410588d2119c08287308f4b26f44d547a3937208a23d0c2c70cd51e7e42981c710a11bce0f387090de519ae16f866a8f3b) (ReplayFast.packedGroup 6 0x12a62548e7a952b090455582429527144c6644a8f8a26180a369cdb11b661b4c4508a72951b18942394a8b9b223692544cdbb148e37821b1cdb106c636ca3c9c793148d1fa651087e8950f1ec44ab4a839932326c0ff82050eb92a061078a5c94ff39b46f08e5f1bee221a16dcd0705b5025e04b86628d6f177435b413b827629c229dc28b0a75178e2f185e48957137c51344a9895212ac0f841a78ff628840d3442d92f210b253ec299056905b610b816c83e707cc32b48dd8ba2237253dc939105624c215fc2bf05ea1a6c53cc35d1b0d29de1fc85808ab3156429a868094eb1a6434d484b9096295a453ca67144a229a537c82b135529b64b889aa92e7299c1bb8972849b1c9c1264a6b92e21e92534ca5f0ef619ea529c0b103e129460ab8664949f29642e389bd0365293652c89b7119d292e52f877912b1170652c87530b821692524c2110cf5202e6428a5b05d6202a1edc64f07b527864a9893d07b925fe2f686b68e3b187c38e48b192961fec42846af88ae1894357480b8a261f340f447939b3a29846c88da50f251fa63fd858c8ec31fe442c475d8eba1d840fa478b82a610e23bac5670ac218fa047c32b051a1ed4047427f99d209fc67545b58b6a079a3a6c16b0cb114be4a587e8804b009429746af88aa11cc3ba45e18d5e11ca299ca670a661564340437b8a6614dc5384321851a19ea0f4c9e112fe07a2185c37b12fe2784185423b86f625fc4f0880b06421d3411d878b0bc2386a38fc8b106f61c7a3efc9e112fe1f7a34dc37b0d351b1e1bd86c6897b0dec25e431f86f625fc4f0880b063d0afe4bf89e1057d0c0e4bf89e106050bae4bf82ea8bc725fc4f085e28af725fc4f0857a82fb25fc0be451393c2144a35cc9e10d71002e4f0800b197a334222ac8b108a911ce4588472948f0dec6e84a4593c232ea521c9e1197129061bd8dd2947f01ac08c4a3d8aaa14fc31d471d92961c7251dc15f0a7e11c2297c0550cb50f8e533852f158e149a1edca57081a0f6219bc3370231010e1ed8aa307c500d60f18631008600d251ac0b1022d28c60aa8664945b010c06d80349453010c49d4a2782be14fc2334a0f852e04b441f4a0d82c61992505c63107b11e9e32787a685eb27841bd897f1b3a0bd235bc8b10d621ada504c50719a5023e52c81590382023c1224a03936e268a4ffca21014e298a34ac69505b527f65338a23114d24960ab892493f726d44bc89a291ef18f459488f6805b00b401d84fe90e301e401e887093db1fec4b449e982be2492458cec50f863b1a1bdcdc706f6371c53288b11b910dee531837b1b91279e0ba87c3090121064208a608e8b26f44d3428384561d14261427f850609fc0f8416d82aa05b24f2ca63115224f433449e1995e084465847e394ba335467087e28423084452e44a794ce15e41bb84a693bf11bc558846a93b7162c30649d9807607c24a6ce6d1c1a25324ebc2a30b991cd6708873493ab217c73843ab8756140a118c2d104611c3e0ca870e939f167c4e749d18d2e17924e7c58b03e2029412349cb85a211924ddc53f048926c60af89a8935b10ac29f876893530a243ec43df87c22b6c1ef4997915a29924cac40d01a20f724c7c40d01a20f8233bca650a4a2c8c33b49678c9e259a433c1e710ce19f24c5c38507b121de46488bf115a21dc1f0414d82ae05324c4c93f12a60f8a4c3c58b04cd25ae4b5897f97aa08ac5eb4977901a36a24bac7cb14e525ce29e842b094e2b1c2974735912e1cd23b4c4d10ed125c6414882f03cd25be0af88e08ef31ddc3bc81e692db0574120496b82fa30024b4ca631272140a4b3c7b50b9925962288a5e92c7065c0cc83a4880f101c1f583dc92c306540c983a492bb299c21a886892b70b341a68ab108dd1c460f882cf01191936326871092b3297c3d8863492af297c3bd8634929f0b6c6798d06929b221472f4945928a190a0adc15b092211921d1c15508cd01d61cd807507451a2e0b8868a85b7202c16d430b90160c2a2f2c80b0bc90bb640582ec8d7f202c35f42b390160aca15fc80b057d0bd640582f4928f15440af846515ca119a4a2cb110c7d25063858597088524ee06d80610cb5094612b82510c1924ce4a585c70d2124be533892d917e190a493c15d092211b2492c551047d24762838cf28a7714ec2c0491b9b6236cc0bd879a8cff19fc57b8654859705240bb82ca92331eac3db8a7290b3216453140058c3600140fa4915814203ea42cc85906611d6e050875a8ff3298c48587f8922701dc131490784e209ac5384905802e00441d249038162135a480ca5d04da05ac13048ff89da1a3247eca6106a22a3411b47a98f521f143204781935e27344d5477f8efe1e040f348fb9b62164c6d948f994c213ec0338346895b13f425689a6879b13ec1e648f794ce2324321480b9a2a0a34689425b9016096c4798c8e84b7096c65348f39932326c6438ac1190923a6325871091cf1a9c3a448e38aaa28841cf40b9847e02e41204439841610e440248e1814e0a2411f88df958608f21e6c5610799237641685b88f9306543e448db94b606440e948d994c2019c206834691ab25e42288a1280f7185c31c407183e2162c052804f80e201ec02780ca91a700b401d81d491a310343af84c2845b1fbc116867c919f29643a786ff0ca901ae0358a569193)))) (q (q (ReplayFast.packedGroup 6 0xb5e4a587b50b8e15ac53384c5137a2cb40e9884f0f06261443a88410b621f1445288a1088d0a9e05d82a714b90b56533877b11550a9e0b98a570536019c27a85730aee03442068119159e2c8c09482a716250a4646f8290854f156c5148a7d03da077a05dc4230176252c3da85c70ad62c445338a65115a0b4c4de8851109e0b940d98a57081a2be4420838d0b25061e50e86508177297453282d5084613d458882d3127226f41538a5714ce20ac0c3874b01761e0c3c2827910ce0b8446c40bb94ae0a6c0338a67115a13d405d8983130a09e4429840d01a20d3c4258acf113a02d4104860f03e902ee0b9829b14ce13d449784f30ace02ec240844d0992066430085a106cd0b5652e8b1114ce299445684f514ae019c14d871b081a2c5c42580bd071a0b5405982d6854f20b41534b2d92962c2a449c89314cd0a1e5388907050e090a595c17309050e1e564811485af0b5c1c34b2781d6022a591c0bb068d09d613a8356961b0a6c1f4473985c20f322a2ce6b08be1512300c19916190ab60ba873903a50a06156858702c211b213ec28104fa07c22c9c6010b251c1e37c86528427084c3834b218252108258fc8a514e52c760b481de95f313d446c80bb15f11cce0f7816903a91c6e1898732871315a438d404f8142013a0f5c1eb0cb10b5e16b8388963729742b0817304b9200652e856110012c661078a5c90df331c43782da959f295c58b8ace94a3065c109816f14a119261708648962f030406383529207295c0918902962b03040638348962705a42488480946709b45194a2994ae06640cb81e30c6228a2588c42b1621282e2068a0a962315e418984f51626258c58884c8962729742bc820f0a7e1bf2588ca5d09ea11342fe4b0d832e078a585c5c7137a25c44284a3382ba161237dc8ad14c90d1651986fb111a187c3d88175068a0992584ca57024620fa582c7b11607193c33d4b0199e60bb257fc18b03e120e6325883895fb36fc3634afb8ff6289a57cc9710836080c3184af79236081447d4af587d61cc242ccaf510b12ace5308d9d06ba2aca335c30f0cd52bd63fa867494ef20244ac42f98a9a29da173c2f905cd2bce41589a490db083c436462181561882191ce0d0645222e068888a95e322dc6d44aef9c1e0c8a55ecabd11f5024e10c80928c371a2430846018c361802576cc170ada3052575c1a503e91e2e0c9878a948b36745308d91148a36946c3835d153d0c36031865a85e30bc41864ae994be1dec3d8861095cf185c2c64acb9b0e29d241cc94b0b7a20e2546c17d0bdd22f66df88b888af37b434e4337917a163219ac335066d0ca67308e6d1d02177422b82f905ce2a34194845f1cf92a866c38a44810701740414a559bfa3842522c5eb148e367434c44739cfa11ca521c4250a7e21a2504c77b100e2562181ccbf06062744504857a86fb08641be47638f8a1f2c3b14a41941e1cc233cc54310d10dc649c8969160219e21b6c90706e20db2413c021010f02c4043437d94ba0a6c1be475d8296051442c44ab884a12aa2a0c54119311afe64c875d19351ade2f38e7108be39fc36e86b68cd70e0433543f7927a0fda116c827028608b2182c6bf06090ace15983048d831afc360445585661b0217cc45505f10bc622a82f08d8f290436348f79482379a45cca411bc90af615e8a4484b7096c52242ed9a1a0bb23bfcca514850f6e11583da8de71dfc37948959596299a43ec20b15411fa63f48a62834f069c53145598ab2299a141c64f050520ce47b8a66859705e4165483194c2105c418834a8fa704f443e4011802222522efc021003a177a270c13d0fa510ce108883282db10cc0b642938ae20a4a1f9c4e107e51c7638e8a628c9b20b432644ad937e12b23d0c4270f411d9645c87648bd301ac52a85e8857301ac15c47359bf61cd253eca57102629f45384ae392e22692570ca5710261f9a41dca57024a20ea2e8c0b303c516e62e885b895bf026c0494add85460ad22ecc68f0596176256dc05d026e0ad234dc6990d36378a56cc53f0a4d2b561468072959f0d6c15a45b5851a19ea0c0c809030216d2514c0b302290c261848a28946b027c2cd409781b202b404b45e5831e06340f1457b8af61792514c18f145112a62548e789103295c4408a3488a70974036826487ef0fdc22989e08d2b33cc34a4a0f941e295a487c37715850db61b6858a8faf37b46fb477190ae2c6c42742a985521f5a19ec53f0ee10cee19d833d02291f064a589b90f8110c621883e28c03243c33c45138a2618023e0c7c10d052b2e50e863e8d5f177419486ae948f36f45234ac985461902563c2970e610dee398837a958b10fc21288a695870fb41f04aad93721f043fe437b86f614da312cc17026e3052239c4570652115431282f908e60b9a29bc46f155a11a2149c4dd0a6e0fe4149858082771ec4404867a827304e409d407b80f6079a560ca2514cd2af6104891a8d2f1a5c2f2416d831a05b255dc29b0229247648e8a5c956b179c7384697951e1a5a559cda5153d2abe27e89790c4d2aae13c86268a77342c17643f38ae20fcc29d4a3b884a165c51d49bb82be26ea554cca314852a9e4d28b2713412a962d389a6954710945134aa182a620122a0c54119352a7e6dd8a4686db0db44834a9d8bde144a10ac213042a078a54dcac304bd) (q (ReplayFast.packedGroup 6 0x8ec3038dd8836306c40f8482594ba162c0f88585010a0982046c1f1059a0232351ca5f0ef61a8a3e9c0ab014e0ffa3d1ce0f11091e6e0fb81d485b323f41a5805d00c607c416c81e28b570a6c4814373834a1e521b7c9010b550db6136826f06da0dbc1b981f08f2f298448085c983e20cac16e88fc83c30d7c48341db8c6617220b3c1e102ce076a1d1c4d107451d363e287cb0b650eae2d983aa8df70a14122459982be1662103c20714cd0a5652d84f500ce0a5235bcad306911a3e3ab81ef14b518a614682110cf5183e11583d88bf7295c0f1863100c601a22f6c597009307c42c5874c8083010402483d88b27171c4e387248af70fc4445452794ce14fc21285268abf33542bd455994ae02cc55d453381360382279c5a1048913364a5856a854f108c2cb8768853f0a7430741ff9932326c0ff8a590c56296c14f82a6894b02d408a44a184221dec54a41c7838e07d2244ca5700ce046452e446b83ee169220ec7bb14361e8a202c3130505100e73586b687fb083c52e43af8032006c00e85f486d725c43e981e686a715142f642f98b8a1f9214cc70f09aa1322004c313001109f607382dd0691081e2b0840e8363165c16e8486829b252c2e3868e820b057424884688023299c51080108013295c206842314ba00243a5863105be23e207fc8a1163d03de519804e81e313342b9828f05f103860af8824817703dc078405382ba08f2004ca57081a019c14d8115016600245338a65115a01a408c874b017613d40b980e105be0b74514844d0b26077c0ae8b1309221d5c02987c3112611aa070cb2b06a600f42cb4053937e13443da80278b8e1692008c6a70c75002600487b5002210ac27a857905ca009c21585790a7e00441088199032e258c2fd852713f2281c502877514b9009e26489bf099e171c4a58a4f083215ac0d88b2d12e21fbc3fa819b10122baa004c011042213d40298a5700ce009c3bd8a5d0536295c215857901a2103410384c90a6604642668009102501660ab8584804f016429f8a5700ce014c0088211085613d42bc80d1081a081c26484cd127220ac52e829b14662994481883b023222a40f881270252009c498865f01c214a4299855f14e1016652b806700a610ac02c857901a210344ca814d14b9039e1b5879a81c31e0c3c28a0512ca25c407040598a7e0044108842b0af2149c29889f9140e28143ba8a5c80a710ac2bc89630022084429f86fd14b9004600887b50c9e19ea028c4a1094a204a013c83101862362008c0bb004e01442bc8027002202ec52b871b132a14fc1f58a5701a2103403384f5085615e426484cd14a20e9402c893b01ce0ad42578299054a1cc4082879702ba155c24382dd03e209f41d740518f6a171c4a58a57081a13d421585790992133426782e50cd6294450586310f6e0ddc1f183dd00b224ec07f840300a2014c20243e394ae019c56482b4829b0464107814d01ce15641d243af80de107219fc34b01860d1a156c2dd0911009e215857912c614fc58c86fd14b900462bc80110e0210ac4db82e50fc100462bc8027085613d4156802712f20042156c4c9133e133c13d4027936e15e401340eb8f6a2c0a032c2a30559009e52b80670a7e10ac03280eb116a1ed419f882b135619041518741004d03ae21582e509ea13cc26484cf0f6a0ff452b840d1442019c4ca83e301a219040758adc80cb18a4032433f9442284c1d786410df60a8c29889050c020cfc58d46fb841e2972314c42b09ea004426484cf105609ea008c42b017606644b180108ab3033c32d406588560b9427a87b50ab2295c2068067132a034432082a3056a03ac0328a5c8ab313cc26484cf07fb09ec4a585c707fa20a4417856b09b513ce4b183db0c510f8e37d8a130a7e10ac27a8a6509e60ebc52e82dd05be2c4c3a5820f0dfa035402785590749019629f842b00ca0f8a3dbc3a5141518fe31d863f0422226239cc2111085195e25e86c886ab0b741aa835286cb162c1b2890683230644317c6e503bd17263e481e2830f1edc0c3455992c6016220fc2e10b2905ee54f8a4506c605ec13f89d0842b22a4515890d13d90046533801104290a5614d862e85230a3414842878ea6195a10ac21515b109ee4a588888013157c004416582ca07ce16e81f081c31fbc39c867c80cb13d418989630992133410383810a7e0b943a5820f083e15642af83a501aa019432d84070b92241c14a8797050e09ec07081f281770c4c05d404f8b16013c0f8474b84160532307c1e30b4205321e0c7b505ad0e362c28241015624ca05dc42301760b1456682cd0f6a29745888a6714ca0e3430782110f0a053452b829b14ce2994456884104da249c1e088990aaa02cc31f874b03c521060b985928c1f299c4568173108205cc2aa89270c1e19ea420c63d0ace2c4c307867a8e9707e413c459394ae0a6c03384f5081a18c42c9460f94ae0a6c03384f5045610342c9ca29056a01a44ec81de889b18040f1806507d10e3653388ad08b605cc42a87c311250b5e404867a854f07bc0f840c181a60302114c05f0695061e4a48186817702ec26082288183030423f422981760b4c5888a65054e13d452e8a5700ce103414d8173045202ec1698b1114ce299415384f514ba295c033840d053605cc50e82d68453252c3da89bd04520b5a1b3c63107c1) (ReplayFast.packedGroup 6 0x2064bc8866805302fc0148080878b0d440188346874325e44fe408792020ebc52e80870be90e763da88ce86370b4c0544281841218da133c4fd134d01c60388a62848b202c42d421b8ace13945948642811705840a9844a80e3150c107808a800f231445688c9117e2c9452e821b000e29640388245045603fc421424594be29644de8a630b8e10643da85a5048a1d5c52b8a3502c2297c743821104161ce443a83c10636201c15187270e561be444c87a514c2106c26084b3098a0a0423380d3058e168411c80250bd9091607f83c1048a261444c424594ae28d40b08a5f1d0e21d41e087270e56080c4c286f90f4a0c6c530841b081a130425984c507be0a0423380d3072a0b1c12081e3004a162a07fca5914be1ed42e389bd0f06114440488e908b21a1a045ca63014e0e6c1cf808b0192013a038c00714b21a8c003821b118a099c52c89bd130a1bdc1ea87270caa1ebc52f4007800e295a01bc7090dea1d22003ce8714c20c4c52e88ad14c6231c59288c9118a001c06c8245000e036c06c8e8714c2297c11588ad14c60c4c206821b14ba15544fb89f110ea256431a8843051a0e7441788e900d61cf41a789ab137e26d407f829d02be1c3c2d0852d006e01c21cec8ad1d0e23245308a630626001c2278203104618c2122c39d0f1609121cec39d14c2297c2068e8714c20c4c21b883100fa01ac32288e908a10e76743878b0c610db652f877b12b10aa62a880fe84cf297c3bd8a7680e3167c03840ff858e1662003ce87119222fc5308a5f115a298c189840d043629744638b25118a0f7c23a83ef07ce15dc2bc84c10966001c4ce80ff1d0e11440fc88e9146a1e2c12340ff90ea191415187370e7a03fc52f88c5118e27dc43a87370e7a23a44c988e681ff23a42c1874902c2110c501848f102e283c13340079d0e22fc530840d062611d42bc84c5097612cc26088ad14c623241ef8953000e086c52f88c5118e297459282a9105e25c44cd899f08a2080c322887505461f143e5836d083a285451a80ff1192298418988ad14c6297451a820300c6208c0f140ff90620d2c0f1865b0b9603fc4c8884e86db15544b882031d0e29841898a350ed2057c23382c703c608e4012859685533a1c530840d062611d426284b31192297c4568a63118a297415482110ef6280422889ab0f4a07e44748a35136a01ac08c855102be206443c894085533a1c530840d062611d426284c114ba21f446488ad14c629745308e87062628d44638245135623244568a6314ba28d47438a61062621d4151840d08ea131425984c1164a26644da88990ed2057c23382c703c608e4012859684cf04cc0f8424783c601ac418424584f207e44484239881a17ea11ace7d1d6225fa113c487156e120a10fc313123d086e7438a5b0436298427a8a5d14ae0a6c033817311b5027e04f839c839729644de85c70395086e52e8a5b1d0e298410d84c514ae019c586421b94b226f446388c514be171c3da85a51d0e298418988c907b619ec01c8687140211444b881bb135623a40e7818303af102c15482b8838329644de87e083171dbc2d2416787de0f9c3984165859e14da086c29b14ad041e136818a8207057c2a888df13d103f6137898e80fb15e42b0886c80eb38141d88238800f295c45f8e87060e23244568a6307da010c52f84c10af22c9407e8979020623244568a6307da0b442a8839b000e089c11a821b020d001e45f88ad14c60fb42a888c905a201d41cd83a112f2231474383070086297c26284bb096613042bc8a5d164a001c108821f10ea191423882a3131a264c07c808500fa043443a8a5f0f6a0f0427c85c70111043604781c082071dec511864481fb298c74385f302c2057c20c408f806e1e72044c7270e49021652c87b50b8e194a03eca6307da296c0eb830902ce168416186ed074201d440e4007918e231445f8e87060e23244568a6307da010c0478e8714be12ec2b98577060e298c52e83c501b2001c1b6826d04de29841a582d900d6080c47481e6800f0f1474384bb0ae615dc1838a5d000e0f1474384c5097613040528a97048a0212003c549048e29840038a611d0e01f44c38630800f001c14b81030111001e5308a5d04ce03f408080b106960d5c003832a811f21dc2068a6081130d5c1a540078112001a042c0d91d0e0c1c5308085021a29841158a5f0546040c343808f06950436133810110620ebc1a381650c610216530807d010a0cac16c4107917e3a1c18388c9115a298c1f6804314ba043408388770202040c1a0410d821a3a1c26283c51d0e0c1c41884390c61043643b840d14c1041e08681070681282e530831309ea23623f0c6f70fc1281e52b840d00ce01a2501c4230e62110a2c0c5730b0127660528240931f029411e446b83ca11aa474c82f11d1261e161831092cb083c483824486cf10341b349638b9a2c3c24d406580ca252655c81d4927708ac32783e0923f0fc44c7491784221dec2ce8a5c8d6f298427d80670d6e23e2455c9791405175652c87b50ba902764c38a5c8127027404942bb85be0aea452c6e711430b741e6489d814a2a5244cc5550a861912444c29b14b9219e4da89a290b7321452d8a5918e218ac54e485589c613ac409441f883e1492428c917123e29ca420c56110b520c653084ed05be0d1a11dc31f0d42))) (q (ReplayFast.packedGroup 6 0x279612d8ccc8c07096c00541e983d2180a4b5c1e9199117c64b585f08d6725ac359417d82fa17c23d4c7a914c1247e415891e931f0c4c4f248e7931e295a340c68114cd236e51088e6893b082c24e466392f2236a095c8bf0cc50486095812084c3109413043a18742299a514ca2b14bd260606c8a28928b25145334037930200da012c0db004929a61a184c68fe31aec3f841a1834217b2159c53b05651fc63f882b294a326f4527c82b1345291e52e8cd50a0e1af2522c17d0d650e9e52e8cd50a0e0e9a521c423132d28d62aa853f05f928c641e89aa945f22b45324a2b8f5e29a2514c379146919fe33f8a588ab3295c206855880cb296c151817500c9287e0b6875e921f0bfc4874a1193f221d238cc71904512836268870f0991282e1078a328fff1ffc08c474b85ca1d2a504c35b01c62c9a1eec3e10a360f722acca5700ce156248fc317123e29823f0c8790b5e12ba3b6c70f0fc1015652b81f106b6015408c41f7841e1db202dca5b03ee016a4a4ca5b09f605cc40d829b00ce252202dca5b0536016a4fec22b0d0d27de1f58b2093e30fac0648b20834b171c0d2472392e21c8a018c031007a04624f6c8c914cd1a66533853f084a083c10345318af210d42984495948e367434c4415882a13dc24a481b94b6019c27d881a8b03297c14187b10cf5153e53188ad0da10f3616f83cc87df153c14583ef0b011676144859c92570c5c49583e084e709cc52e425f94ae20fc058825e85ab299c45682d483a725240e9476f89a21dba4f4cd9d14c21b0c3628a791019279618b88668b0b0b340f8415982b216124eec36103c1276605388d9824a011407d40c391b2030c1a549cb94c2103444049c986ea298a48ac1231229124e5308a0b0626103403380c30925263652d8c850c5626323f8c7e30a75147e4da87f10a3d13ae3e185110c850dce1b985a489c7138c2758a709367108c2bf476f88561dba122c2450c0526762e387b504f613344b8499b8f5a1eec53944b5862e26fc25a89a2878b0f140f84281850201d2428c8511c05265e16e848f044d10f645f8a64842710f410946818a7e109434046c38d8636746d449918ebe1c9a2f7c96b0bdd263e033840d1095206e52d81731035247648e82da931b323c5544987887e10d44d14143932e1dd201bc12b027e050c3c1803692ff154451948718ebe247a419c7c31192145441940c790e20d6c063839892c70084011801d0a7a1e4242ec0ab10b9256e1fc8af492a30a5c570494392b6162a42dca631152140a0cdc82b14b226f40cd43018602216a1d3cce119ed009e4de8026819704bc1d380ca919720ac433419b927e171c527819b119524b64b889fa8bc732fc28385e28ffb1eec3fe48e78aaa27fc1cd48db936e269a459c9b514dd079627e84f5134d077e02f81e503bd220653082df11f1039e44080e6916316f4458439d873a29621d4ce030752381244cc6ff0b2508a6530832b09f608a43d4489192e2268a442c971010119464d987bb1286286c32840ad815a299a428c8511c0921b650c8a370c7910264a5840890b7133c3e748598aaa14f42b34843921a27922cac5bd116505460a88a0c893b055c402431d886a0c7224bca6103e2039c16e8594880729946f686071bee38447068897110a0c9c20142ef85de125c24e88128dbb29944568a6300fa29722b1c56314bd195641589fa8b331b7419442c582d612120ccc2c50b31018652d819900c21952411ca67090a29943e1892c903b00840118a6106020cac16e84ed11f920660b0815f08952056212873108d9203e1bb86aa824304842b4870c829305240a28a590f2a17142d24663915a20545314585841e161212fc07704bd02b64bc80ac800718dc001807485af0b5c52f44d582d207c218ec4d506021f3a008ca67115a0042012c31d004902b651185668133026405686628b07160c0b24299860e0a62405c64b0c8e1a9a3f0c1e3053a28c23efca67116a00420eeca5b031e0a6c03081dc8fbb299c29e8425040d1f262b0842510e51ea63ee81f084bb2a6c12e4457910a115c70747a58af20c4c393479d84221dec37a4791884a05960f8859702c91dde4a58a2f138a1eec328476f85a62bea3aec2790ecd1d2e0048a588e4f0ddc2bd47258536019c0ef421b8ac2086a384c4d10b051bd6144879080af015c0f1424592d60912376c55113b107a63ef81e914b11bae4938acd02090ba629f82e914cd0af615e8c9904b609a46398c71157e326a1a2c77706890eae1d58a6285b30b64530421b8436299a33cca6312962162226c44d14b50986107880e847308e452b407d886a01f205bca5d02d6098405b84808337066c52c417b82f629821e0c3c114bd19ae53b8a5e8cab2c3452d45ab8b56295a20ec951083903ae0758a5e8ca72c1452f46459412297a2fdc1770eb917e633c8a668bef27b453145cb89fa27722b3ca670c8a2c9431d437f92c6297a17eca1114cd024e1bf809285770bf415d44a5854612920c3c9c9030d085610a8a62885f10bc3a54549862a1baa23ac20d15bd0c6618c87c888e3287c55644439486299a116c43b0cd504f609e822c80eb01d47014437803a00640ff441b8046007c0ff440b8aaa28942fb8a6315ca272a1b8c29b14ad06fe1b88a62811f11b404781be87cf17e431e43d58f52297a05fc9bd1349) (q (ReplayFast.packedGroup 6 0x1e6a10dc8bf0435229612c8ae08c931f0c32482268abb08ac48142a58aba0a9420a437d80ce297414d88a514ba05cc1be48a5914a297452381730ac213ec0c6821708a5291e37383cd03c5287e21f899693c70bfc56149c3861e0c540e648b794ce1e8437487dc8f3f21fc31287908337193c0cd400b8016291a13ac27506551d764bd85888dc32b5c45b445d982e1b8460a4449889211723aac8e90eb9015e3af80568e7f3644559427399d609cc6744147804600843114145828a051c47d417982ee05e447d462f8032006c31140ad94ce1dec05645eb9b0e2a842f588b68c331f0c24245e98c3222bc3f5445388a618ba293c2ff0505144e1d2826089d3289445688e489ab144c5734495892a3782218cc8f0ea90ae64e185a484631dec53341d399aa2bac52e404180821dec2218a5c839b295c318855903c506ee4de89a482ff15a43cf40c38ab2287a023ca670a7a10c2020c1bb14ce298439f87b100d6183c020867b0af2192c32385e909d2278c02380c304622972061c2a30f62183c5308a57081a0ad450384fb069e030c0e9803d09a9011e52c81c10b8e26f44b881cd0b4901060bf8a6114ae10340dd8a670e7e0a8c3d8806b161e08ac503838700820c5427d81d302de1d7c1d280470a4d01063278a61081a0f6c02083810bca0ae2587c7b10cf5183e115867a89ff26d42d389a2857313ec27f80c30dc908c62ac816d0ebd05fe5308a57081a06ec533873f0f62296420c85c7137a05fc2d282b909d2278c11881c114b220a41e04231839a0c4c0048a63080a0ddc39382310336183a0e6c9a5039e07320ddca5d14c21cfc151806b15f21ec452c81c10b8e26f40bf85a50376075c0e7867b0c8e201c53643e9898a0fa2487cb130361172e206890e839b07342e54615894a1852586caf10fa9060e6c785d282ff060c0bf85a495d72a4c5754b059526144a581c52b07812bee104862295f305cc27d81d291e721fc311470194b21c0420c4827862623ca307c60f0cf5174e5378ade8077297400c88268067174c30b88f511c900be017803b023100ae01580330231268627e84ed13412bd64df84d113452aa62cb8aa885e7321452d88f705d60bca509ca2f14251a5e52e8cd50a0e1a5a3eac8bd0faa22e2437c50710dd2bae66e8ae78a0e253a489ca5714ba02c44894ad395a6046256ec59706d1294e2238a170c790cbe168832e8f2b2acc55042f994b2271c467879505f207d2513c4ed14851b3e6c88d9d0f2636946f088b71bfa1b3c17b8e111c26181c6f78df693f7249c38842638546098a4e5c7af0521015652b80cf00a9263615189139226135a35ac6b514c525b652c87af015d251e4a983ed0b1925066c885ea8edb02cc3b6491b89a2289a44ec6a10b33179c73885988fff380c70283b114ea248455e471f83d22a3c43f854086ab13ec033840d06a908a653082ff081a08a2371ca5d14a60272363c94b0fd1188e48d8a608bff2b5c36345cf8a1614342ff419d833a2992201c5f1131a31ca1b1c26d12d90c36137889c833b08443bd87830f0a2974115864f15ba201c404864b12e227ec3b38a590c4e13f40ce89710002295c336811f0dea14bc2aa80f70a66038453080e5139610343ff419d97d632fc6008a4504b60e9c35c8a4719fe14ec182850719aa31cc0be8cc719ba253c361852b137226fc4628a571c323a1c5308d9d1292103457883630b1606745318dd712961fbc18684bd1d62100c303817d198e33744a78e5b1d0e21ac6f686c905f61c7c4e881e9182e1b8c60a44038cea173c2aa80ab09410c364fc853f15461f6c250419d8b16057c37689cf130217b44a0819d03560c5418643639b3a29841b1899715fa109475886231b0e363c6d28a9f116e100c16789468c47008401186230f5123de64288f695bf22e456bcd9d1b4908de11b8ad706912b761158a5d0f0a1e0c40388090c96295c4628a6100ba1034018897113f61d74295862714b226fc27e834905c21d9433e8a6305a6251a56cca57081a20ea4e5c429132d047e144876714b1033652b80b300ce0d6c066811e9177298c45d8ae692d715a420481e688f3295c06d811c85e72a4c3e6896a84630584380853d0461050616e847b08f20bca09fc13f02821e141e040179206165a00aca61002e00543af89ca95a700f41a7494384de165c4a14acf85461732554c42313bd23ce18b87668eff0844151849a8be317c4554877f11e617ba201cdd714c637846fe86cf080502362be808c83a7074c52d4659951e1a520b1c68f02c619620c5c5c503152b36289894f05b62a5e2838a968d6b0fc435a475595521d540be4935926a24c20f7c1ef03a91a463238690957f13f427a89a695771544470436989da089a1b2c17d180107860f083690b1507860f08364957329941c58676955b27943f1463394c218cc2d181e284ef0a5c13b80b104c52a761ab88fc953717bc5474a9799a62a3a280ca71120e140253bc46d159a11a2411ca5d19aa141c66e8b008bfb05cc2fe88228a5f14bc531417d82fa2aa43bf88f3151923de5228c8f0efe26346398a8c8fe31ae43f842b38c06279435d87e3056522e66e088b8916f370447b46c79b821b1a361c8b70d8529be45b8daa901b20343614a2b901a36aa176ccf505d90b6e67a82da857b0af4666400b857a002a12dc25b1995) (ReplayFast.packedGroup 6 0x363c6d28e6b1cb605ec27c8de11bee1ac413a87ff01bd12ae5308cbf17d6100c66386b304b61f8c4118639060a1b0c5328d9d15e21f343038a5b190a31cc2f78ded14b229742838cd51d0e33fc60084f91b221e4c370874704ea37dc6f08de31bae1bbc6c38a75028e05e45418599057d106e52f845f14b638646428c730bde296465f8403198e1acc12d87e3104618e418286c314ba29947438e5b14c233fc6f6841b0552298c6eb8607097a152c52e82a914c60984464842514b2057c26f84ab069a0b4c3b987850f0606744fc8a0512e219d431389a30f02242448689d31372266c3a686868ee729742b0820f10ea0a8c52b80868a97361c6c781831cd61d1c44b84731bee378455084f91801106e6f68cff08be3a1c72d8cbf10221bbc6c38d8f1cd629bc3e6854b19fe32fc30386c90d7a1d1c37085eb0d2e106c3ac8af7153e36946ce454b9bb2060c36686ad1bc21af455087470d2e380c70287730eb2152a408cded1d0e396c5318dd70c0e12f43648e6b0d7a1d1c2318d9c8e6b378439a87928b33305c60a887f0dbe2af2185c30b0b311bbe2a886ee8fa326bc4e68af28f9b2bf42ff835d0fa1196665f81470c5e05e413f8a830cb11efe53a81470c5e05e4541827f057e305c60a887f0dbe2af20bbca8f0f9a05da3a1c50719fe253a176cb01152e0bb222ec24508ba161410486788e6b1a5c3b987590cf11c7e52c8c710c562a6a06bc64f01ad0a2e211815f0ed20a9c408828505151bb62458731050a2592178ce5b1cd6117c06589d51bae0bc2267c4cf14ba108c4a1834085170a2c09787308bbf25e42ef42759cb609d22c2c4cf10fe18942c28aa88cf30e2c33c46db84de1bb21a9ce6106a51b1e21185510bde0bac638887f0c4a13444fd417797d605dc547456f9cfe08d21a9ce6b0db639b4740856f05ce0d4c2ab44f994ba141c66a8cbf17d61a5c4e881778eb207a438f81770bb502263da85c7138e21d41e084f90df2022231bc5db05d50a06312845d0501179e2f386c68bbf26dc4d340cb8822032a154c37704c103f62bb80cb87de13442ef878b0552057c2a889810e1e078c01282a70b1602c405280fd050a032c50142758d9609d2001c637000617044df892686531b6c194427585ee0c8c13a46cd9bda1ab46fb86b10d79100e3598402893339ac24c86cc86af275444383568e5b0af43f143579cfe397c736823485e3378473f8df7129a08d635c823484eb39ac72d845f05e107ae1ab827503d51c9621484fb0e161d7c45146f794b21efc013467f8d962a7c17d86d71bc2178452a867e8d771aec533460186461802372c9bd12e2268a35dc8bf1289051617d8de10dae2a7c2f0862f028a0b9c140872489070b7c24141ed8d9207b233fc2e7112e1aea300c2f70d9917f62ab82e68a93049c1ab41cd94c2295c00a81cc88e7275473f85dd0d96221c17d8e5f0bce39b423944f592121d0a21dce870bb907b617d873480ab295c02a8a6101a216ac52e405580aa07b452e8a6106e210ea046c4df01190f9e151864083db29840f68a6500aa22a45628a5d0f9222840f8837194ae034456c405580aa1dec32981ec819b1b9458e81f080ab295c530805514b2299c2a4837c8147111c1f34055814601545308a5d0cfe1ebc52b81ed0ef6108c27a806706e2183c481899702e6064441b86410cf619742fe80cd0c0119fe0f6817309ea295c3d7877b0cf61974211899700ce0dc430789030322190440d872d0cfe1bdc2b48741137a211c4d545fd82e6000416f81e7044e1bdc2cb867f0e5a016a066c1ed0ef613d42118997019a124442385fc90bf37b434146d98d96295417b86d88d9b1b5c36646c78bc21b1a423c77b106e28a432e827881bf1ab434e82f715de0bc2051c05503da26f4528852b130a214c514405583da295c533842514c60ddc530840d0146037c52e88b70f92015235dc9d50d751cd63a386d88e4b1cd42ab46838d5a37dc17d86830db31b5c44b86cd8bc22754363c2e70d7739fc35d46bd85f6225c178c6d713aa178473f82f10d7717742ab44139c1a104a2f3c5e70db11ae642f86d88d6337f470946ad9bf61b32341cdfb1c25180e30186bc8c931ae435e46398c061aea2f4c6b90d75178675886ac8adf3ac435845579d62178229cc0ab0c7105060a08a5c84bf097c52e45058bd2298a277caf914b5062e0c58a5889a71b1c53141e193ba0782257c96714bd04fe09f8a5e86ab0bfc1aa430188460c02205ca2308151276325886484bb097452e427784ee29721f7c4d307dd1216214849c8243197c0904463961a29821f1c3330a090d7e324848483db297452b829b01a205cc0f68a6115b215642d584fb11ce15242cb870b090a265c1298afe83db29740b98a5701a20d7c533877b14b21ebc2318411084613bc5308ad90b5610340048a4306260d240f883e314c6130c2ad8573098a204c0f68724804f009c52c443b94ce2994456843a88c70d7c5338a59145229644de852b0382202221dca6505aa2b143e1834886c31ecc4dc868286bf295c52e829b01a210942b08a6115b2240c1a4c4fb121d028e52b80d114c6048c05184af00de118a152c9551269037e52b8067081a034427d8a6306ee0b7419f8b1506920f4c06f835f06c20374152856f108e155c29c8a7c879b10ec1e6432f89be0cba3cdc1f100be))))) (q (q (q (ReplayFast.packedGroup 6 0xc061b180de852f0bac6f086970f2506566c38d8f1b4a06520e2ca5700ba00c41a5417f97d6221c3d18281063d037e0988adb03e1032e0e28a5b14c2297c06f842301ce10140658a590f6a171c4de85c1036620642f9817f14b6298406f80e70196296452f84050f6a1a1c1898a57137a171c2d2872b08b21e840d08203046907160e28a5c82ff171c52f87b5127e04fc01c81a502fd08d652f88e9027e09e453540cb94ba032c52b41a1881a18c426140e781ce071452e41958a262a8207fc81508da04d42cb40e794c2295c20680df0626296c0ca80e714ca108c2768a5d041e09842b08901120a0e0c50689bd0b8e29741078a5714c628bc52f87b5036617041c5867913de28444fc82a30c1e00ec0d8805d0062129420f40e78342037c530819514b60c4c52e8a6314be1ed452b840d01ce103452f87b5062629744c18985133e26644038a27027e1a1c39c81e7054607e42dd849d075e021c0358459099e2adc418876c81cf252c2e384cd0b8e297c3da8983130a267c40386350e462c2c38b86870d2603fc169806b054613444d980e7069d068652b8a6314ba298406f8a65115a181c6f68a271cd6108c0ca8dd714b6297c3da81a11c32193c3088687007204fc10882a30a96171c4de856912d61c3439e881e834332fc5f58403198e1acc12d87e3104618e41828a5d0a0e335466e8cff129e1b0c25e86c914be1ed46008a6101be117c72d82fb0b8e26f440c855f1cb6100c66386b304b61f8c4118639060a29742838cd519ba33fc4a786c3097a1b2417d8c0114ae117c52d862b190a0c046ce83af08c61d1c44b89d51cfe08d47368e5f110e37dc6f087930d2e2744175829710fe06822afcd8703061d1c44b89d51cfe08d41788a7e8a97297404383af0f862adc51a86eb0dc5144e54f88f30abd04c652b8131107d13ce2e882aa85e3363c13a41998b8e15a44608955033109d66ce8da504e90ae62a58abc8333118415c8a72832b295c06f842314c213b46428c730bde29642688cbf0806331c359825b0fc618e452d8a5d19aa208c3c58a5f19ba0c141788313099206542898dd714ba141c65f8beb0806331c66a8cdd19fe253c5318a5b14c229640ca8a65190a31cc2f7893d0c9e300427c87931bc21acc12d87e3104618e418286c3097a396c6ce8af10d9e118c30386af081a0c4c22f8e6b144e37b43a38df70646275473f82351cda397c209869d069a176c53d8d870b160bf42d8862f04f2066446e89f30cf208243ac8585057d0bc65318a5d08461e2c27684d11bae396c70c83130e8613243618195097a144c53286071bda1b2417d8a630c0e297467f8dd7180213e46c885d30e8e225c1788aa1156506660af832105d2066427945b194c2298c3578507084632fc6428a5b17d61f0c4f588ed10e617ec33a85850fea1afc15f42fd8c9e29ec4aa895f10561e042d8821105fa1f0c51b86cd06dd0bf617e8895142e16622d8c5b10c6a28dc4cd46cd9336220a35eca630c0e375c65f8d9d08c61d1c44b89d51cfe08d47368e5f110e1cd46fb46af915a2992317c2010f0a1c3c17481988bb710dc31282be8b3325544af864f0766266c3e286868a97052c2ed40df94ba037c0e2c1c514cd15163778d868957285c421434d990a1efc52d427f8f7a1d440134147917a1f540a3862f04fe253a06fccbf0806331c52e8cd50a0e337406f8cff129d0a5e642871f14b505de6428a5b14b231cc2f7817681bf037c14b834d14a22814075441b94be1144075434d852e297420d80df052e14fc70c8a650c0e109452e8ded0552375c1a6441b8552298a1a6ca5b1b3a298465f8beb0806331c359825b0fc6208c57887d50e8e225c22f8639060a1b0c3e68a5d0a0e33547438e5b14be33fc17a8a57180239ac2398df71bc21e4c13a89d11b4a09146c7887f0c4a02360468d86852f0a5c52f416382c6169214bca5b01be0a5c17ac13f0f6a26f4013852b01fe158c43a864b0e562aaa14bc0df197e100c66386b304b61f8c4118639060a1b0c66a8e5b08be0a5c06f8a5b05ea193c257813f007220f405f873d0ea90bd65308cbf0806331c359825b0fc6208c31c83050d8629946ce8af10f9a39ac6008e190c0e117c66a8e871cb633fc17a8a61197e100c66386b304b61f8c4118639060a1b0c6ce8af10f9a117c7438e5b06ba1bbc6eb88bd0d961af46f6874685eb361c6c78da504ea1b8436586bd1bda1d1a14bca631bb21bbc25e8d871b1e060c6ce8da514b639ac60085c7137a3a1c67f813f04ea37843668e190c9e29444158af3095e1cf438a4275997e2fac54f817b02f209142ed887f15f5037e06f8a5d05ea298465f8beb0806331c359825b0fc6208c31c83050d86106c52e80df04c2367457887cd14b6117c6428c730bde29642838cd514ca3a1c72d860704ea361c6c78c0106ee39ac3e48da502ee37b46eb88b919fe27443a3817b0d9e378436b8df70646275473f86af0a8a397c209869d14ea051c0bc862315060a5a17ac2a914c50a5e43f82f484eb297413084250a7e29640af84df0dd629dc1a6848b091a295c2068a5d0ac2083c1f983b9010e17d414b82a10b5a21e43f640df88be321463985ef14b232fc2018cc70d66096c3f188230c720c143618a651d0e298452d8ded0956298c6ec86ef097a361c0c18c0119fe32fc66a81771b3a) (ReplayFast.packedGroup 6 0x225c4ea856f1cda397c4438df71bc21e4a07fca6114ba37b45138e6b0172000c0418c7314ae300407f821108be396c3038beb0d6632fc12d84030fc633fc29d87f114b6297466380cb14be335466e8c850bde1d0c36180fd1bae12f436484f91b22174c3a382f714c21034189878b09a215e4456894b0a0e36743c98de11bee0c8c4ea856f1cda397c44384131c321a741eb83cf069a176c2628d8705fa28b415d89f303c6025c2cd87db155103fe52d8a6114be02e465f8beb0806331c06586b304b633fc3f887e30a76297400185790106321463985ef10ea0a8c735845f1cb637b43038cd519ba1d0c3618a5701fa375c25e86c9180213e46c885d30e8e0bdc2068a270aee0c4c456894b0a0e36743c98de11bee0c8c4ea856f1cda397c44384131c321a741eb834d0bb629ec6c380ff05fa16c417440ff94ae13440af846d0516205a041c0b9019615e400188ad0c0e252c22f8a5d0a0e2fac3598cbf04b6100c3f18cff0a761fc452f8e5b14c2331c2e387b514ae300407e8cd51bae33744a786c3097a39ac5138ded0d92020c3278e1905f603fc4e88245182e305443f86250cc207c410485d881ff36442e98747112e27542b78e6d1cbe221c6fb8de10f25020e5308a5d0196000c05c8ded144e39ac52f8cd514ae03f42b98577062630043da85c709a213b44a589330c6a1a4c56780ab0422020c2aa80ff14ae10340af83d7038a04c44ed81af0bd903fe70c8e5b1bae2fac3598cbf04b6100c3f18cff0a761fc452e8507198e33744a786c3097a181c36482fb019615e4456845f1b3a118c3a3889713aa15bc7368e5f110e37dc6f0879305e2274422e8d868107057c236823f0482122c24681b5035e07842c58139010502e606585790006181c22f8a5d0d6632fc12d84030fc633fc29d87f114be396c6638c8514b62964638862b0bde135436186971b2229bc2ff8e6b1bda1b2405c8dd70ba61d1c17b80ff0c9e386444b89d50ade39b472f88871bee37843c940ff9cd6117c72d86b3197e096c20187e319fe14ec3f88cc7190a31c42f78a5d14b6296431584d50d86032c52f86971b2229bc2ff80030c0e29846f686c90172375c2e9874705ee289c3da85c70af222b44a589330c6a1a4c56780ab042203fc2aa810914be29643da86870f8a1f2c52b8acf0072103409f8187115a252c1eb85690332037c48682090a0619e43f785b90835042670c86bc81ff295c206845f1cb61e541b18de101be37dc1eb83231c320d5a05cc6b3197e096c20187e319fe14ec3f88cc7190a31c42f78a5d14b6296431584d50d86032c52f86971b2229bc2ff80030c0e29846f686c9144e39ac2bc845f1cb615443ca86e10e8e0bdc05c864f1c32225c4ea856f096639b44938e5f110e37dc6f184190396058457b8d9d0be62b2a05cc7a10aa2295c20685730aee297c3da85c7129624cc31a8693159e02ac108836301be0eec3188157087205c41c680b909621b8c0f08a0308ce04dc1c8842080071acc65f825b08061f8c67f853b14ba141c6638a5b0006335466e894f1bb2298c17a86ef1b0e060c6c7815f0fe21b0c25e8a5f1d0e39ac2a8845f0196396c5308c8514ae3004206827518e617bc27c8aa11bc20ea4108819d0db603fc0848acf051a167c46181650496093c02e8481071e217c70c83d307ae2b4a07fc2f502be084436d8a57081a3a1c735855108be396c0d68a5f0f0a1e0c4b882f502be084436d8a57081a15443e485750ae20d9c5028791050a2bd402e8aa308da205407f8845102e0f441a741ad90be38641e983d7035a13f45688af3055e26fc2c141ad932e07144e78583035a17b21d4cdd919fe29742838cbf17d6100c6638a5b0006335466e894f14c60bd43778d871b1e321452f827518e617bc60084f915423784359825b0fc614ec0c187f10d8612f47438e6b08be032c72d8a6110ea0a8c3e587c506020a343dd836710be38643e88d9d10a20d343658a550d3e18021c7ca5700ba10340af85710dda078409a834f07a204621b3ca57130210340af85511502258c2ba85711376273c0f0805d069e0f443af82b5108204d4376430194be21d41518a57081a0bd40af8e871cd6154422f8e5b0c2218d436a8e19100e217c3138a810f9215d42b884fd0db61e4402e81c5056a12d409980fe84eb29745318a57130230045f586b3197e096c20187e319fe14ec2838cc714b6335466e894f1bb20bd43778d870306363c0af87f10d8612f453087a11d0e39ac2a8845f0196396c642862b0602367413a8e191bc2217c1fe851b0f9215d42b886db0f3e188c175869714ea1a7c358889708e6380c1d486ed108211a43af838f06cd0bd652f82f514b1000e52d80cb14be29745318a611bda15e473585511bb2117c5f586b3197e096c20187e319fe14ec3f88e5b198e321452b8c010d8e03f452c862b0f6a0c0426a86971c321b0c6c884bd0ba61ab417d87951bc237dc35881cb112e000c1ab439b8156166a180ca630aa2295c2068a5f0f6a0ef41eb83cf0c9e03ac43187d3073e0e6c567821101920c021cbc47f15ca11f218fc4630cb222f20a5ccbf17d6100c6638cdd14c2321452d8afd0f9a05e455e8659029618da0f6c5ef197e2b343e681ed0607300465f8d871b1e36942f586e10606065454f8c17182a082436f88fa820b1544082839706c5)) (q (ReplayFast.packedGroup 6 0x62c03481af013e03740f841af94c2295c033840d00d213ec52c841905ea1ed40b08027035e10fc413833f11f207c423d81ee81bb041c52e409f94c6154453084fb00460b741678165046e1c9406e8379013d062e52b801514c2019c27d822b01b218c4101816f0852072c52c82f50f6a26f42b181d5004e14ac4fe813f15c611440c5876b039e075c47441cb8bca21f452e41b594c2295c206801500ce15442118313036a0c4c211814d054e0b941eb8a06836b06d406c80db053e29720dac069098612cc4fd40cb8196110c52e41af94ae019c27d8a070e66200a0d6c597055a07c20ccca6100d20662065c00314c6297c212855114c2032c0af81ad0a3a144428d8349014a16b41cf83b507761f820d6c2a914b9032e212800314c2295c033855108320584444840d035a147428880cb069106b61548a5c8337298452b80670d6e01a40f9419984fa07c20a6ca590f6a066a09cc26b0df504de6c38d9d14c232fc3508e031c0a0ec41d6892103fe2af4139823a826320a420441099b3a0b6c3c6817a81ff32fc60080fe820b1a3c0ea40ff82fa331c66e8273129d03f6108856281bf10344f140cb8b5e21e408b40bf862e0cfa05cc88300760674564408d875e165c46685f480e7096c31c40038006110c52e400394ca000c2118a5f14c21acc65f825b080633fc3f887e30a76296c21f89e914ba141c6638cd519ba253c6ce8af10f9a032c31384fd1cd60bd474384270852146422f8e5b190a295c600863100e608443c28783033a25c437289a318e626e42f784f91b221e4c37080831302298c6eb86071bc21b6470c83cf073602e2039cc0114c22fac3598cbf04b6100c67f87f10fc614ec52d8003084610fc4f48a5d0a0e331c66a8cdd129e367457887cd0196189c4e989cd1cd63a1c28c845f1cb6321443a85670e56326c0398e19011a297c05f8b0714b6032c001843f0a32108c31389cd00e6386443a872b1936159c5308a57081a10a4213863118022fac3598cbf04b6100c67f87f10fc614ec4f48a5d0a0e331c66a8cdd129e367457887cd13a639ac17a8e8708be396c64289810dde1c2c6c380631b1e0bc408c8ded0dc21a0c6f08dd90c0e287450b88d703da15b40a68c72817f296c0658a5f000610fc28c84230c4e27340398e1910ea1f146008a6117d61acc65f825b080633fc3f887e30a7627a452e8507198e335466e894f1b3a2bc43e689d31cd60bd4743845f1cb6158c31a8c7302ee1eec4e888511b221e4c37080fc811b298c6eb8607143a285c2318aed052e1b62041ca57081a10a421386310e161d7c031803102820d1a039ca5f127e193c45f8611125e20ac3dd8a370b3224c2001ca6508be29742838beb0d6632fc12d84030fc633fc29d87f10196297c72d8a61198e321452d80030c0e22b40418e871cd6335466e894f0d8601cc327822b033a201c52b8c011c3221d431384eb081a0a8c3958d9d09fa21cc64d8af1132e1f3406f8c1705d61a5c6c887930dc2023467f8a5d0a0e32fc5f58403198e296c0418cd519ba253c359825b0fc614ec52f8073100e367457880cb0c4e067443a872b193632146008a61000622b42758873054608ac52b840d09fa265c06f8c1705d61a5c6c887930dc21fc436187cd160e191c17a86ef0602361c6f1834d14ea31cc57b86f10dc902366eb8de114aa1b6444b8a8108e6244c2a5869f0c462b2a039c6b3197e096c20187e319fe14ec3f88a5d0a0e331c52d808319aa33744a786c314be032c73582f51d0e000c456860708be396c5308a57180201cc10887850f0625c46ce8af10f9a02340828a5b14c2032c52f8a5d000622b404182f500e61e143c18971011a1acc65f825b08061f8c67f853b0fe2141c6638cd519ba253c3618d9d15e21f341088a57081a30040af8e6b1d0e181c22f8e5b07a60f5c01880ff1bae051c0848a5f0f0a1e0c4b880bf0eaa1cf4257410982ee27443c986cf1bc21b5c52a85e105ce155c2ee8e7f13aa0c8c6f68df6820b38640988a6117d61acc65f825b08061f8c67f853b0fe2141c6638cd519ba253c3618d9d15e21f340af845f1cb6321437786db020a03fc6c38623086e18946c782f105d61b8434b81088263375c0a386d91bc21e4c4e881770f6a02fc3aa873d0d0d042634d885e81ff154436d8105100500c652b80310b5102360af894b0a7e15d450289f913422bd44cb8aa308da1f6c250838f0b1501ce5f586b3197e096c20187e319fe14ec3f88a5d0a0e331c52d808319aa33744a786c31802158c0bb89d11b2229bc2ff8c731cd60bd474380030c0e117c72d8a611b3a1e4c37080ff19fe29742838cbf17d6100c6638a5b0106335466e894f0d66096c3f1853b1802032c52f856302ee27446c88a6f0f261b846ce87f10d8617fc31a87bb18e621d415182f50642295c0af8e6b1d0e000c303845f1cb62984642853f15020d9c19e80731bae02ac6f08a550172386444b84730d3e0d342ed808c81ff03fc52f86350f7621d43e288ad0fa229ec4aa8a530b3103fe70c80fd8db237846f18dd70a8a0d3205cca5f115a1f4453d84ab0b31020e001860708be29743598cbf04b6100c3f18cff0a761fc40658a5f1cb6331c6428a5b0af202e40418c730bde335466e87430d8639ac6f680ff0c9e295c6008e1901fa13e46eb8d91097a174c364874705f6) (q (ReplayFast.packedGroup 6 0x288433c41358296050444b832708be04d20c5c7b511d204fc26d8592802b295c52d8a5f14c2005452d800914c629740c0ca5b0536260414a844c811b1ed4046841882ff2ca431e416d86ea0c420a2ca631442182209bc1690d3a2ad409b8352826b2ad42f340c397d6321436380c2826337646c781831b4a05040a2885e822f369445e867e80af0f6426188c90e3900de53184250ac20efc534403194c200dc02b894b14be1ec441c811714be00dc098805714ba29940af877b0f621584212816d12ae21d430782a3122600c42bc84d1062613b409a84c88063252c5178a57081a1dec1ea87b10c1e191421285610f921f04512861f02f6189c27e886b036213a4334803105a614f425a846682db252452b411794b2171c2b58116826b25841ed41318886297208bca590b8e07044de813103cd030e5f5840305e62a4c60b8c1510fe1b7c2a0405780ae0c4c5318579006e030c52f877b0b01030e02b84a714c5015e02b8a5e80cb29640e089bd1121015e01b87b114c60ddc08b877b00ae296c3078a57081a05ec29e842502fe29743e485610dfa190432285750ae20a8c313891309fa059402e82ab038a046405984b5026a04cc3af81551029015e01b81170ef61ec4531860f00ae1dec3808a5700ce019202bca57081a019c1f3806902fe29742ac80c302da14f43bd85810a320f343e4805702c905fe3bd8a59038226f4581417b8eba26d43d8817b0c9623a44178aa70e7a17320bdc7b10ef2292c320866b0c8e25f444687371549045e2218a5c80cb26d43d8867b0c82192c32384ff0b4e25c43138abf111a1d0403240cd83c22a5203ec851022d00de5308a6500fa00dc0bf807d000600dc06685750ae205ea0bfca5f14b6298c4a580030ff626d43bb80cd0af205e44d3858914ba27342218451115a28843b1887482f7295c2068067131e0d3c52e81e105362002066ca6312961fec21f80cd0c2e22bc19b8a5c80fb01f45324179905e268a03eca610a86000c03e843f12f214a42b08a5c82d31a7c22b407d80fa29720a5c7d70d6101f603e8442828337b4356407d828236744158e19105e20a418b85610a0e2fac3598cbf00e6361c01b8cff08aa15e47438a5f0ae215d42a18003136a096c03e841d155e11440a58579155e0c5c2b0821302e6295c0e6840d0536019c0c7833f08a5052e52d8c85080621d40448cc70fc6269c7358a5718020a8c3e287cb0e563354411890118e6273420689810076326c07f880d12ee065431185ef09f221440a5830314ea1b2c6f18a55112e0c9c0b48e6b1b3a361c3fd8dd91bda1a7c34e817f113905a60b48dd91296288451785b311ca02ac30b8a9503ce078410182d882d31a7c4438ab506521a846f6869c8283000c4da80370af2268a01bca6114ca29742b0800300fa297c0b480370d01036606c80db0dcd00de531894b0ff625e420e8141144228bc30b8503121a295c4a48179105220bc4b8845111aa00dc43a8a390ec21f142e182b10ee105e64c789b510ce261c1308af502df25843e74169855229720a0ca63145e134a08bcde11bee1ac419183270d3a104c18541098e9e1bfc2c941058e9e2262066c94b12f625f40f389710b2901f60018a5900fa297c20c86f9133a298c2a18a5d084a21a205fca590f6a24fc4e385c70e0e0e22052c9790f6a271c2e38827081a0f6c4c4867b027e0694349851f08a225c40c081c680fb2964001807d14be22ac20c8829105e04fc26d408d8df20b5a03eca6114ba023452c8a5f001201f4531408d94b60bd452d8a5d14ca000c52c89c70b8e1b740528a5f08960e742ea899300fa0232052c7b514bd027e531827b0ff6252c51088bb12e1023633c8a62805b28ac56f40138f0619ea001c003005a023452b8309002a004c0e68a5c811b297c5308a59000600b43da8a57075e0054206888914ba0234108820d0416183c11c819b0b2e05740248026811b29740b98a6105fe13ec033840d069623e41d783550282021c04e86e308ee156c2b280b102ba1bac2a681ea80bf0cb44f1402d805a110c52e403d9b3a361c07f8d8f1b4a300465f8beb02f6023443f81e8805b000c02f802d007a027c052818f039a2972052ca6114ae0054052403d8006017c01e802c813f063404f403d807a063c0c681cd14b900f652b8015007a004c4448a6114ae103403384fb140e033419f89c314b9004e0098429039500f631880d90852072a016ca5f14b21ed42e38a61001226f42d282f509f6295c0338889002a10340c582b501ba02fc235802d022e00f206ec169020902fe034819903e202fc2e38720811b32fc5f585f1198e33746c38a6102122a7c0f481790571017e02f844314b9015e2f2805680bf000c046816f14be298c53087a10006023402f84fb0b8e1ed44de846b01ba045c01e416f94b205bc0c6818f039a29720b7ca6114c61e8404f80a514c100f6530805f14ae10343188489007a0d3c4e18a5c822f080c0b78197031a14ac17a880913ae075206ec09f014b295c31880570ab2297204fc48514b90126011868f00910236531855114c2000c52b8067013e0b441f6840d011a02941cc807900de045c14d8a5c811b000c531809f05a2298452b8067081a0bfc1a783550aa20c9404640cb8b92298204fc00314ae22245308a57081a297c0658a670006019c5318551036a) (ReplayFast.packedGroup 6 0x29bc4068afd1cb6298c6ec8d8f005a050417d821114ce216426284230e12134452e87a109da295c20685730aee0c4c5138ded004a37b45138e6b14c6108c38484d108be13b452b8a671cb636740e2813103e2001c41f8a0f00d213ac03b812f00f21cc45018233044e06a41f18a70804b00940f88075107e283c3a3812f112e126400384eb09a229742118a57107e283c12f812f0e62280c0ba8537044e058416982e10e9220a433e402594ae00bc012802b00fe06f2030c01514be299c531840506d900f652e8a6314be299c00a818d14ad00ce00a800b0422194a018ca65002a02b452f401594ca2974018882b0016000c52f8031041e299c09a8211006618443d688bf002a28dc327893f12620ecc4bc89cd116500ce0188a5f029a2974530894914ad00c60058031041e2972008ca67129622b451087fb0022005432380328063297c0018a67014a3864005821112f2159c5108dd919aa00c443a8cff00c231cc01e8de1026a28543e287cb0da6361c6ce8a5d0a0e300465f820d04162964046817713a229d464286b304b60e9c29d8977117a052c0398455101a2bf40a08897064e295c70c81691cd62ad41a98cff17d637b404f869d05021a82046ca57054629843a081910c4d018643a81a50ac500c65308a5714ba002c52f80030422296c033829b014a13bc52c818b0eba023200aca6702fe190a005c03114be0054030800b029a035c532400b8016299206bc82b0c9e24fc53384710ef61ec445f893114c2295c4af895500fa1f443d387c5014501f64a48a5c80172984030803114ce191466a80610062005452f80ad14ce01f422f8c010ef639ac72d8e1908e23a1c6c38beb0ace189c5128a191b3a27344e98dd915da030c642840305e61cb4005882319ba1b0440684bd01ae33fc48e40d79bda04c2061c74110e9020e31389d3139a1ec452c827f083201942e387b90f1e1a4203eca5b0062299c00a806114be297452b840d00ce2524020c77b0f6229640e089bd0a56183c40480410e06231c30a40418ef629640e0870312e201043aa406194ca37b4001803114ce297c00a8979136a05e40308081105211442b38a211bb2361c5f586b3197e01cc12d83a70d821a343138a5714c2029417a8a5d0aaa0c340618403198e208c40684bd1b3a25dc66a8cdd190a2604283813513a6273450a8aed1cd63a1c600824505d61a5418f86ad0106265c0ff8cff10ea022417886970f8a31cc1a686d300f9030e3a0887480c3018453040bf94b21be420c406194ba00540188a670006297c0308a57129229644558829011901860188a5f000600545338a5d0f0a1e0c4b888ab14b2252452b401594be0054327803114ce0184001877b12b1018652f803100c202b4532406194c200c452f8061002a02fc5328a67127e298c45a81450b22185c510864f0186298c32785910c2e1e0c2b488c1127e22d40a287fb026a0854475849f08a2175c4e0859881871f7c31e882d11da230205fc0bf14ae29744c083ef0626297c00a803114ce103421e8a65082213b43c580c30212184410d828d1202035c5338a65043610f44c089790c9e10342a9830d05b2078454a8539016a098c43a40d781ae29743538553061a0b640f0815f1185042622880d783f2091c32640c38002063c24f40bf8062299c52f813500c20054327893f14b217542e387b507fe271c08481c90fca0dcc3fb81c3017e213c3c2819f1136035c3e5846114ca28dc33b406194c2296c52e8a5700c20a540e6409999aa030c66e891c802b298452f8015000600c404c8a6514ce28943bd86450acd02660188a6714be00540018a5d14ae298c0ca83130ef61ec430788750b020a8c53284230e121e842068645098a2164345802502ca08e41bc8098804b00942794195832a00c452f80150006299c0cbca590ef61ec43228875038226f4013813f0e5629b20caca5714c629740188a6714be0054001818d94b6019c14d877b0316252452c418b8ac60fa42024135943627143fe40cd9bc205a409a401594ca297c01880ad0029010e5338a230ef6159c4058958802b29845328a5f006202940188a5f002a29645328a570086131452c80cd14b904de0008829032903364c083130f161e840af8a270db618c40f1802500c6196c2f681ab139d010e52e8043014b299c531894b115a05143fd8a2111760292021c4ed062610443c583ef03420b7c1ba816d11fa010c1c98395019902964da86a911261e0c478897111620daa04fce6b1bda04dc532401594c2299452f80150f6a04240188a67013e29740188a5f002a295c532840d014a062c0cd409f831a1d4c2c986f9013d02262288088832313b4206831300ce124c4408173047206420c5ca67027e12ec26084c510fa26040c5864b034a21d43c1845112e2113c0cb418b827e1ed4343803912e210b4395873d031600044628194834b299c4bc85c70f961f143cc85670112285428f88290f021ee20cdc0a514be00540188a6714ba295c532840d130206664e387b50b8e112c37c8161027e12ec26084c512e2201421684f111d2113c0f3819780020656270818f85c218ca052ca5d14be005420280a514be00c453387b50d0e271c2e3844b0fca116437c872b0469029652b8313081a130c06d8a5f080a1ed400a81090062299c00980a50f160cb20c6ca63115a)))) (q (q (ReplayFast.packedGroup 6 0xdf200ac00b002a109401680e7081a2974221800709be0bfc53188ad150e057c11583db07ee14343688466802b002c52e8561041e00b4340800b14ba1584107800705fe00b41d7801500722c1c05c8aaf0f2d00e60058a5d0ac225241078901000e00b400a83af12f2298c45682ff12962abc0a286270196243448489d3139a1b3200ac3af14ba1584107890107e60bfc21a84ed063a1044065896104ee025c29882990a6a0052016c02d08862972016c00b14c6001c28588ad0a3200e4005897914c6288452e88ad0a3614742b0800705fe103401687b10c3e1dec1b6864112760a8c4a383450fe604ea016c00b0a3a142c2bc851914ba158405b800b14ba1584003815f09be00b456a80b88073000c0af84df0f621dec51284670c1e1f1c17f840d07ed00964bc8025000d00b61d785f5059a28ea008ca6314b217543da81050cf1002e52b801114ce00b4001800b14c6288453288ad14ba296c0b98007053625e43ba863f04ba01b413682288023295c5338a650016298c456802d00061aa452f87850f060044442403392021c62012c7b501720092008c007075e299c532800b14c622b401680030d5208445108a5f14ba25e43ba890111261e143c1881d03e228dc51c897914c622b44b8894b028a1e0448488f113361c1440488828017002c019802d0d6632fc039825b14c2367452e8cd5074e33fc29d830513d233fc0168507000e0d7452f8a67000625e47438cbf14ca39ac5f58135119602043ae8627105e386404489cd13a611446398c0101fe159c008887515e228546ec87410e562bf445e8aed190a326c2f182bf0e7e033201acaaf0f5100ce533802d0006002c52f8a5714c200cc4a48a5c8067296409f80bf1259002e53084ed008e297401a8a57081a2604005803314be2964533813f005a000c32586a7000e2994183822b10ee26dc01c880914b206641058136807329643c185870df2093443a4033808e00b452e803514b2299c5328a5f0006295c00587b50c6a08444c0840d0331002e019802d0006297c01a806114b2295c20687b509da001c0058307050606842618687054626dc52e820b02e229640038307103a021c2c586e3013a053c080834708ee171c0b14033808e00b40018a5f006a299452c8a6714ae04fc3da864f0c2212bc01c821105461f2c3e2864f117e29740038979136e20f43288a31103a021c4e68775142a00cc539406194ae001c1d7403594ba001c005878b14ae260438789810069017e14d8a56808f001c0058a5d0302295a020c47f01f20e62016ca6514be00b45338a63115a1914453403d94ae297405884d700ee0d02016ca6114ce19140164033876624dc498402d94ca299c52f877b0f6200cc36a800705fe295c2068877006200f401680830acd00f65308a670c8a299452f80ad0f42001c17f84df07da0b44533877b0f621b5452b856710b2102c0ad815515d221d406f803d05460de40d1823906560cba016c00714ca297c056802d14ce1dec3d880330daa295c26284c115d219140cb885905a20e8c530803d945a103402f403394be299c3bd803314b200f44038562807b299c52f877b14ca159c0198a57000e00f452d8a6714be00b4532803309662984033840d008100f62058161083100ce5338a5f0f621dec532803d00661bbc003403d94c622b445388070cf500ce52f80ad14c900c64368a66805b299452f8a670ef600b452c8033005a296452f8a67145200c4530403394c622b445388070ac500c62938006805b299452f8a670f621dec0168a6514be02b43778006805b298c45688a7100e19ea015ca630c3e0adc2e08330804b0bfc4db88ff075e032a00ac2df1539002e161816c800f2984003800b041e2972003c00714ca299c456801514be1ec40058211114e201c31a4007802a002c10880070056297c4ac88750c8e00c40038015004a002c52f802b02f6298c10886530f42295c2068875054629743d886d5005a0ddc28b85090a1e15d410c82170dd21f243af823900c61e441f082b5022a04cc12b8167090100b652f801500160844015800714ca05ec22f8e6b10ea1f2c3298e191cb630041ea8cff1d0e37646c38beb0d66299c23886450ace189c6ce8a19139a030c39586d310a22bb4642840319360bac39682b303a614ec016403194b2070437b89bd12e21cac4d2402d8d8a363c4bb84bd022d00ae0128007002a002c1088a5b14be1ec452e802b005a29744a48a56805b29640e089bd0ac6202436a8a570c8e20a42958a0700ce103403289a514ce0e1c15a843f09fa143c12b88d3069100ae14d8a56804b0094005820f14b9009652f802b004a00540cb8a6680570054531800b0422295c0158a5d0432085c32988d10456036c1bb836d008d00ae52b8a5f000e00543d88a630016084452e8a6501ae183c20684c30f420c542d0402594c600540058211004a297410c82170ebe1602012ca5f000e0054533802500fa295a012ca59038228a44de852b1011001e52f800714c615e420280150af20db44b98a5c800f00f400a8a6714be065c531803108461c242688a5f007a0184005821110ea1f2c1518a6714ba00541ea84ed14ae30043d889570c96191c1158cff14ca00cc70c8d870d66191423884c50ace216450c800702e6281c0ef8710800f1b4c642840301321cb41598d8f0a76) (q (ReplayFast.packedGroup 6 0x5e52e80f914ce2994026801f000600bc01f8017079e11d43c581e3117e186c53082c90621007e001802f008a2a1400b83c701f203442aa801f15d2299a00fc079003e0084027864f0efe2c2203cc55501f2299c001896f14c62884153402f809a005c2b983c70aee0ef407c8a6714ca000c0688289122a01e442e80db09a2057c2118089005e18443da81b6811307c404482e904461f0c48040898ed2057c2688289122a07c404880eb036d01e6144891514ce22fc46c864f01f625643088a6100f215540af829080f3159c31e843f0f8601e2026c017078e0f3c1de80f914ce000c06882110ef61e0c3c2828908ea013405880f914ca299c00180a714c6217404440b191b2245c06d81f0809b0a242b48123135224540a9864f009a00fc0f18001147e1c5a044ca670ef6084400188bf127a29841b880d881030bbc06e80e702d6186200bc0f914ba005c0408a60802f299400b8a60810302045328a6709da000c5318289144222fc3fd85f712221d6c06f893d11761fa4054861b0d0a1e0c48b856906e2125c065885681031e2c06f800314c20c64040403b82be2aea00bc4d101be108c52e800301a20c643e781930102298c01d83710b420b7c32783690efe005a01dca5d01f202c4276842314ba03e453388bf01be000c3bd89b106e2036401d87970b2e248c07f403b82be001c1448a671272289c276842314ca295c1b8858b0492036416a808907921dec3e18853093600ec03a40b1944e000c0688a6706e202c42aa8a2501c22a4407b40b189da108c53388bf0c761e1c4c1898500ea214c058898d093503fe55b835e81f3298407c800314ba295c1c183810f16076a07cca5d0af20982071c00300d2083c1448579076e10ac0fb853f13760384127825301c6046a038c0d10512298c03883f113b1028e0518a6681cf0ba415340df86262982038ca6307e201c206ec003024a048c42a8547054d036e5138a6081b3289c2688289136201544ed8aa90aaa0c6a069c60d047a1554108863c819b238c06488da818713ec4cb40bf917e299a05cc33f06b502de5178144815b1eac17c4055944e03da011c055000500760108023003a15440b240a592ee01ea019c7471bee00ca04fca63058e1ad204cc0d1122902364d680d31235015602a8a5e80db1c3c0dc406994ba2994221806914be02342b0805514b601b452c8a610f921dec1ea8a25013e1094454893906c2295c3e880d1081a0dc414980a514be015452d837114ae1034068877b07aa2894454893906c220ac3e8865d0cbe24a413c8099149e20d44d081d1043a076448481b10756157450787ef10920a8c15087310de6199c4f38189098d029653d837f12aa0ecc151874d044a240c0df850500ea165c169809909ce13dc420822d03f21744570409f8ac214f4212837715d22a04207409994be1dec13c83d5088e20d204ac77f120502360468a63079e2ba404a8a5f0fba1ec452440958c9e297a036c82b00da1d9a046ca6306ee295c2b084250d56085c0468a6080d3295c5328a6109da158403484d1085602642bc80d10626103420887cf032625841bf837107ca01d42ae8a0f12b60da4240806504aa0252034ca5f00aa296404c87af0c82084404f8a5b12da298c49c803794b215e401b89bd00d1027e3d28a60813b118c6ce409994c213b421a8561054610340688371161201d204bc2a10829024e351809280770a8c01d40478cae011a049c2a3120501b652f806d104100d6545803514f22a22019c2f7064600ca03dc657117a01ea046c09313210226531893914ce28943b289830fde1aec478885a810f116c113408389220b12040c32d0af501e6177807880ff165c42081e280fb195c0c1807b85f61d1c44b80339cd6117c019407989020da40b581f280ef139403a406994b217143a9873b00d101d643981b080d301a452c407389c6089a036c65d0cbe09e2034c5c5050d019616f81da80870a743878150807300e415e401b82ba007c00d8597008501862cb8731025a205a024ccd514ba141c30140478e8e0bec44b8032806b250424a403393aa1ae401980350bf9000e0018a568087006c00f8048807323dc5228430806b39fc21d40339d0e1782016c4bd0d5900ae146867a804b15e40214013838a2982005c0dd14b500160098a5e8007002c52e856100060014212820f101d000e530802b00160014003800315d20db411585ca8007002c01585110a32298428e8579016e29740018a5f0a160014003840d05fe0ebc0128a59061a00d2015c44314b9001652f8a6500090056404807a800b29840028a5d000e002c20682ff0ac2083c019400594ba002c107803914ba298c0058005084a0efc2b080e70686005452c8a5b000e103417f87b5005627841158957008d00ae52c87b5137a00aa002c00b14ba15841078901002a296452d85d50072103400382ff0f6a298c5268005005a110c52c87b5149a26dc2ea840d000e0bfc5318a2112f21fe447f81f5075e08143d4400594c60e2c003864f115224f4441858f000a0dba01cc01514b6103400382ff0016297401c801514b2002c2bc8a5d0ac22a044808025088500e600180390885011e2218a5c8073298c30f8a590f6a001c4568a870ef619145128a1304560f5451c8a3707ee1fac27a802a805b0efc06c898a802b002c00380150612) (ReplayFast.packedGroup 6 0x226087810b011100de532803701ad0336533819714bd01c6276807080af015c53340bd817a033453341338bbe299a098c5610286299a097c3f10005025e2b280968237046c495412d8d46299a095c64514cd049e4ab8a66806b00d453041219452299a08fc47114cd013e027800282370e144f641178a56299a002c00514cd045617a8a6682271abc53341119156299a084c4d314cd04160ce8a6682031e7453340ff8a5e299a07cc54f14cd004e009869881d720cc53340e78caa299a071c88514cd037e3318a6681bb04ac53340db8026081a06cc0130885032e00985f8817b27fc53340bb9182299a05cc43314cd02de4038a6681631c4c53340af8e2a299a056c61314cd02a651b8a668127260c533409193e6299a047ca1714cd01fe5008a6680f31e14533406592f2299a030c98514cd01163c18a668027297403c8a610006083c52b8371081a019429f80130512057c4dd89b10526011409c8271084a265c2cb84f70c1611a40f089f08027004c03082f514b5018603c853f0006083c5198a5701a22984206806709f6018418b807e80cb0194009800314ae0344530840d06e201e41078979136a02444bc80650006295c0688a61081a01e41078289011e298c5178a2102be263c2e783dd0c4208fa048ca59104e099c2e7856101220194009800301a2103452f897914b2209c1ee83f10802298c51781a7030e02dc3a28a65121602b4435409194b616ac033833f1049023e001820f0de901e6009806514be008c52d8a5d0ac2000c048840107e2298c1b08a25145e0fac1fc877b011e0f545308a5706e2103453286450c4e13f443583fb0a060b4c2128873132e01d41ad80931206283c08c8a5905420dec03c84d9090e0ce42e7409194ba019452f8a610ef6023c52b840d07ba109418a830f0122000c1b886e901521ec452f40a98c820a8c48980750b2e0cec42080b30ebd024603285110a2a1cba047c00301a2295a046c00312e2047a043c33114c901c627e862680cb297c3278a6114ae00dc29f8003010e01c411682c114ba083c2b0837100ca2092043ca57081a20ac01b806314ba01fe52b801300060344212853f141615841b88119024606c42cb84fd0efa2692038c42514ae00dc0018a5d06e201c403f8065804214fc52e856100c9004e0098a5c80cb083c022882500ca2962040ca5914be0a34015868708a204842df845880e30e0c23a406994ae218416c863306660182032ca5f0f6a220a02eca5b052a0a6c226403780d2000a009c00314c20c4c2768561086a15e452b80d1081a004c034820f0a7e07dc519837100ca0e9403180608027295c530857900061c6c482805d0a46004c2658003062626541fc895301a2101c52f84350e4e298c3a58a5b0ac2025c5328037096e121448387b700c602ec32d406582e2013413781ac80c302e408c405d80c20a34530857914ca000c1898a570e4e297c21a8a630e96296c009871b0a4626544a98037081a173c068805c80c329842bc8a6500060c4c52b872714be10d4531874b14b6004c38d8523132a254c01b84ed14b226f4482840d0b9e0344095814900c2233c3c44061932a0fe40688407081a158404b837100f211b423781570f6e018c08c8b17141100de52c8a5f0f5e02bc01b401394be000c18984350af2004c268816f0e35017641d805480b31144533404f80d208c2026c20b00b100be52f802f14ad01162c5828902b2013a017c0030026299c0348045002600bc2aa895d14b90116531837700e22972017c0030026299c0348289005e0114215891b05a60134426833c809b083c52e404580061fec0098a67005e013453087a5008a1a92026c02f0006004c53380690ff6213414482110679011632786890c69005e0af828911b2162c069401394ca2ba4211805d14ba01841e380130006034400b80b501be11d443e8045009a048c4d8864f0efe046a026ca61144e13b403283c4808b2974001815f15760a240268045005e005c136808714421fec040408782be2974136800315760a2421184d1009a00bc00b857f0afa0b4c2aa8081909a25a447a80d280bb297403085730aee1344009802f000612fc0438ae90512057c23a8a6501b61c3c02e8125024e048c1ad808d0422020202ec0450006004c52e8ae908ea1c3c49c8017016a01841e38087005e037c3278a611062017406c877f0fcd021e03084bf0972064c52e8013000611d43878a6100ca021c188408d824a04a41ad80f713b614042aa80ab09460b244ef406194ba01845304089822604444a840799482165a030c4d101be108c208801300060344206888b09da1f3c1fc83eb03260dc423a8065044e2b1c030401395d2298400180df005e03440228a5d02be2aec03c8089127213441e1878b09da076c00980bd01b22aa41088b09054621d2044c04d008a00bc00b8a210bee299447a835880f3000c06883b914ba0a24106809b11b2036c4ed404d94ba013402285210a1a148c1c1838112c2000c03482890af200bc06f893900f21434291800300d20a2442e815f047d01e604684d102be1dbc506833d1362023c41584fd015226f44fa89aa809b000c2bc80d101be2974071888b14c101165748a6300060a24053810314b900be0018a57005e22fc532402f94ce2994034887b115201c452e4017802e295a00fc2111201))) (q (ReplayFast.packedGroup 6 0x3c4388a568017297c00e8a63005e002c0168a57001e0de41bb870b14ba000c0538157001e080c52c89bd022e15442d089cb02e200c4118810500f202e402c89250db61a1c571808d12e216f440184fd015e169439e805a80630f0452c402d803a29643da801d005e00b4531837903c6295c031840d06ee29644de811703f201643af800307e2110415182b514ba00c400d80268063298c2a88003014e031c1a7402f8006298c1ba809e801700bc00e8a590222298c0018039006e007452c802f14be00cc530803114b626dc03281e514ba000c005802f14be0194531801d14b200cc075803114b629740b9802314c226dc0f280350006029c22482908017043436a85c714ae0dc42d587e500ce002c0f84039923e295a01bc01d14b200bc52f803314c200c452d89b700ca079452e8a6300060fc401a80a714ca159c05e80eb02e60b740608040806b297c00e802f0aaa019452c80330ace2992019c111008a01e44b84031803a00bc0188a5d14c2298c0018a59014e04bc03289b714be044406f811702f2016424d863514ae1cac068840d0b8e046c171855302c2272a018c01d14b200bc09980030ce219bc3f2872b14be041443a402f81b2297200eca5d003a298c212853d06ee083c06d8a5c805b00c4001401d803a000c53180a7051200b40af83f1013e1ad41678a5d0b4209242c5802f0063034452b402b81260184015402d94c600740168a5f0c9e0012016c003001e003452b887114c10076531801d000627b401683a114bd00b6053828902062972015c85300090076531800306ea0de41f8802b005a1c2c00e8a5d02be000c14480a70b4209242c5802f91b2295a016ca6313da000c3778d870512029c1f88e5b005600fc07d802d14ae300401781dd14b900b601680030246295a016c02d14ad00be5228a630aa2297c001810114ca37b467f8dd910ea297402487cb0f8a25bc0838455006e00c408f812b190a38643138d9d00721f8c4e686d30d8a14ec42880a4805b298c2a8815f0006029c092835b018e200c2cb82cf087e11941cc89bf018a12d413388fc8057000c0688a56800f33fc4a7400580d2396c0028a5d005e000c6ce8a610a0e001c146862900560a242e68cff009e335452c8c71054632fc324826904b60e9c29d830513d229946f68371006a18ac01e8a5718020d94481840d0e5207c44a7897f15e2298c6eb81470c0e00b40198a8d01da12246424035800a29745308003000e0a342e682a306e2162c147862914b613ec0b982650aca156c52b840d01a2019c37184890c5a204a003c00714ba000c5308370800f000c0178a5d000e296402a803514c501560af8551006e238201ac00514ba001c639826900d229640af8e5b005e000c6ce8a6114ae3004068894902fa279431c8a650c0e015465f8abb0fc6375c6f6806f03fe07c40838c85151a2c14176830513d2195c019ccff03a61a5c04e8035006501be04a89b0800f03f4003882b005e06ec27e8767087e04840028a5d000629841b8800301ee276c2aa80a100ed001e003882b005e06ec27e8767087e26f408b8121000a29740018a610102084403f809100b22994041800314c21544558854d0a8e298c3ec893906e207c403a89db04121594055806f0661020e07b8370810320ac01781bb09fa1d9c21f8121000a297400180870aaa2ac4272808301fa1f640404087800604840028a5d14c203f407b8370800f20ac0178767137a045c090800514ba000c530821100fe024402c80b10b7e001c2a88ab114c61f6449c861d030a021c5308370810f07c44ed82090156021a003c00301ee001a040ca6103e20dc2037ca6105fe16dc52b822f081a034403581190a920d3a034c02f01cd001652e802f00062984034828d0cf6001403c883d051229644de89a500de268a034ca6500d2008c02a8a5a80d32984040843f00e20b7452e802f0006294452c815f00d202a2040ca6514ba29840618a5b00aa265c038806509ce13dc27e80bf091e00bc001882b03761f441528af314b226fc4dc877d02be277c05185550a9a14b416980c914c625a442680bb11da105c52b80d313ee241a037c4fd143d01a64158a610176105c52b8069062a168a034c42714c21c2c2d0809b08ea14cc30683cf0796153404b81e106a1015605f802f0462049c1ea837f006220ac3e882a50f6625d201ec0d114ad00be0178a590006298402a803d14ca02fc0178a590242000c07884231056298427683130176105c4aa895f14ae2974513841106e2162c040808f0aa21e844c0897f009a01a41ad81e30eb601bc23c408194ca295c208800301a220ac05d895f12aa105c05f802f14b203c421189bd14c213b404780d5051a02042e68093027a0a8c1708b0915b902060408a6681ab2984513882b0176299405f8423005e296409084ed000603dc4ed85550156028442687eb00ea07c43f788ed11d623bc3c382091572237402c403d94ba000c5318a61007a0dc202aca5b0012298c3d08a5d085e035402f8559089900f65308a270f4200bc52c8121000615442c5804d01aa03f451380030aa225fc02a81f1051a275c01e408f8006295c06882110efe18d40478b09123201d4110855b1149001e003837081532aec53140a3820216d4053810307aa0dfc3e580a314c901ce078842300e5023e04780a90c79) (q (ReplayFast.packedGroup 6 0xa841b882110062029c2a880130b16092c167800b000615cc1898a57081a11e40078051096212fc237400b8c0a0a740ab86650962119a004c00b003221d40048aad056600c403b8e5b0a7632fc04684a9001a2964361803b1bae0244735802108c63672009ca5d0006295c206804d0486078c0768478800329740018a57000e0a6c52d82a3002a000400986710ce619b43378a6306e2289c03e8a6514ba26f416581b30b82169440c81f50eae08142f6401394ba000c52b8007054600540008371063221d402c8211003a010a000c001006621d2000ca5d000629642688a6302be19b43258647101201a40008555007e004c548809b01e601b200ac0150f62012a00ac0070546023452c800314ba295c18c80d106e201bc021401194ca00140018a5701a210341898011001e0054302801714b21ed452e8a590b8e271c0458438802b001c1518a630072005403c40178f162972008c00514ba000c52b80d1081a0c4c01280070536296c54c8371098a016c261899514c603bc0228035005e2444008875b0085005600186890cda1a1a007ca5d0006295c20680d100c60464074865a801301f4023803d0066017a003c00314ba001c52c8a5701a2240c2068371001e02cc004800314ba0dc400a807f144e297200ac1f114ba296400d87b5004d002652d881b00ce13ec08c80ef01ca03b400a800314ba001452d840d01a2017400489c907bd0056005807d002a10fc014833f14ba000c0118a5701a2240c206802d002e155402a401594ba008c03a80c304b2276a007ca5d001e289c00188e714b6001c03f400f800629740078a5701a2135c07680e511ce296c0038a5906e2020402480fd13b5003e0018a5d000e29644738a5b14ae034426b80ed01ca10340078903002a29740018a5701a2135c094840d001e022448183710b2e15442a6854714c6182c03e8a350f8609740b581f105ba01cc113870b137a080451e89a3006625c200ac01514ba296421385a1010208fc4de8161010900560408015002f29740018a57081a03441b8802d00a607c200aca5d00e2265a003c00314ba02442838a5701a2240c6008a4500ae002c03e802b197e00ec12d8dd70c722994303801519aa0e9c003800314ba005402b8a650016295c03e802b05120344481840d06e202cc00b8555147a04c400f81f105ba01c41cb8075011e024a00bca5d0006295c059807d005600ec1b8859702be103406880130156039408c80630e16005c26e84ad009d005e03c846c800f239c26b88f701ca1ca40098b010aaa15342a38a3d060a04c400b801f088a188c72d8d9d13d237b403d800715e1005652e800300ae002c52b807d005600ec068890306e2165c206843f00c2021c01b801514ba02440018057006e396c21f800b14ca181c6008a4514ae01f40158cbf04b618e401d8dd701a2240c283854d0a8e33541d38ded002e013c27b84fb09ce23dc4098729066a2c046d883051b3a27a403d8af119fe253a00ac0130a6e02ac07282d302321f9c4a5806b016a163447480410029013e52e8003016a0dc42cb8a5700fa057c144840d01a201d411389970f861594129825905c207c42f680830a4a07f40fd80e501ea2444280811906662c8200bc00314ba295c0688903081a0dc404484d701de0394094860b00ea265c3e180168057013c015812a80af299452e8003012a015c2a88a631296295c268831301a2240c1b8840d004a0194554405794ba000c52b809501a2240c5328a5d00060c4c52b840d01a20dc41538025800a009402b409594ba000c52b831901a2240c1b8804394ba289c02181f08127000c52e8a5701a2046442580e504a100ee001803b14b9024670c8005800a297a047c0630e15010e2768423008605ac24884828087000c2d0859d0136010c0f1408d94be1ed434340218056008200ec02b003901860158060810f00ac04940838056034a00bc02b002d01ee015807a80af00ac02b40818056033203fc02b022901f6015811280f300ac084407780560412034c02b01fd019601580f880bf00ac071405b8056037202cc02b02590156015863e809f00ac453404b8056049a024c02b016d011e01586a8808b00ac05640418056024201fc02b158100f60158078807300ac44740378056019201ac02b113d00ce0158044806300ac1184007997e297466a8507000d00be067811c805b20ec2c5402b81b22972007ca5700c6212a002c00f0c9e0012010c00b14ca37b430380468033297406c8a61003229643da8a570056000c52e890305460082015c0d10005008643a81050d0d007611889b114b9006600c80d914b90066532800b111e006411888a70792024c3354019801629944478c01148a295c6f683b1000632fc0508289003a096c6c385e900321aa472d8a5d074e040c0098cff0d82375c51e853b0056203470c80d100fa298400685ab11ed006600180a10042006410889db14b90076001804b05120fd404c401382be0a2446f80e0801f036452e400d94ba335443740078e52001a005ca61003a2964005800d14be20ac0158766801b002c415801d14b2298c3b3843f01962972005c00d0016004c52e400d8006002c00e8a59005e298c0078a5b09f6008c00686b5059e297c20c87b502c2009c52e81730b42017c36d801b0f35003e00e8114801b000c531800b001a) (ReplayFast.packedGroup 1 0x298452f800314ba3004522837114ae001c151829b19fe23dc0048007054621d452e80050006295c20680d106260004261821f06f20dd400880071532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000060000040040060000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000060000040040060000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000060000040040060000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 158, 170, 182, 205, 206, 230, 235, 250] 0x4000840000060000040040060000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
