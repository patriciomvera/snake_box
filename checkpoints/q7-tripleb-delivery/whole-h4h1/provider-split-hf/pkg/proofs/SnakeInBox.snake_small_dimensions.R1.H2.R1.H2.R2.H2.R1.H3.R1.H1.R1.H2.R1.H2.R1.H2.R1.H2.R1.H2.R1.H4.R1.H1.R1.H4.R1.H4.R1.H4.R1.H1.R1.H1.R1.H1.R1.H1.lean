import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1bc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xf617c2d81b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x110a1f)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346588d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1a433863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11e23445883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d875) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b45288d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642a849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10e18d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3946686d)) (.fork (leaf 0x2022043e861) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2981b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x102169) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39867) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6a054)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x19222424809)) (.fork (leaf 0x1422744a88d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb355f2bc)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11b806)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f88f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5563234)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21842c857) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x10416f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf617c2d853) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0xf61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432835) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf616c2981b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21642b855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda19416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635469853)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39452865)) (.fork (leaf 0xf21d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce19c31847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xda19431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f18d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b819) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf61742d81b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8d6a236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10a17b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b819) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xce19431823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11a804)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642b855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109151) (leaf 0x2023e440879)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1a432845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0xf61742d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14624c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c698b3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c6284d)) (.fork (leaf 0xea19431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10e1ed)) (.fork (leaf 0x20220430841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f470881)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb5d64234)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x10a16f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d454839)) (.fork (leaf 0xbe16c2981b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb9d6c236)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286c5e08a1e85c33de40ba8f7a85bf3acc20b8eb485b73d0c7a28a3305b328d40ab411b95f62cec08d42d788922dfc22242d59d0a3a6a169cefb02e63bf2167cf9b059d0b46581858f06c9061e0c38fa4859f061c7d142cd9372121458142cb95962b1458a42c1959621ec575414595fa1f6c0a287d8828f2bf40a481470fad0aee57f858f03dd0abe7a185211e890aa67c786011f21061e7cf81871f410a6e52e88c105350a96407880d02a10a86405880902a10a7e42f87110e790a765c084468537273c5244211939e08420fac1f515fd0a66581829716ee0d9214bc369160505b60b68b0685272bf442f829195fa1a8452e87d8851f2bfc0c1858903810a3620a841102a507be0f78afe84ff275c4ec815084e325e44be815684df241c581426d874a0e840a7426786de0dd40a942659f823f420e1c1c31bf909860e18dfa84bf070c6fc425d838637da12dc1c31be906360c68d12849b0634688424b831a343a124c18d1a1909160c68d0a8323064468242418322340a11ec1911a0108e60c88cfe846f064467e4195832a339a11ac19519c908ce0ca8ce284630654670422b832a337a114c00b19ad089e0da8c80844b06d463f4221836a31f210dc1b518f508660888c5e835b06b46274217835a31320d7c1af188106ee0d78c3e832730c40dd8193184508560dd8c1e84270bcc5834211959a083e4578a1684172bec0558483022d0826499847b088907ae1d8814e83d32c0c2c381e5860e0d820f1c11b15f507867078e1103b722c41848b02838737c40008df2838307ac57f402b95f6045c015811c837329d457f8057160506c64ed89dd02a101361a1804d069506ae57e87df173a1f720cccc5718b2024e37780931609065666d816b19b9064667c8cfb030b061457f418f99d22d54675418d9a0e05c4684418b8e322c02085ccc7198a2d3464d4105995e0414658400b801633046578cb10226002c0cb81b51982042c6388c811926002c0da81111982042c6618ca71952326c6478c7f038231ba089cc851696321a085ccb1195e319c59f8c688017070c08581b51906065c63a81b118ca06b462a8113031a063c0c881950316002c7e78fcd17c9002e0058bf28317062c60041958332302a0c8c1951831063e0c88c28831b063461c41138356311a085c1b5032e04440d681af192e32646428c87190231c46398c6718d231846278c410216064c0c78c21184630746088113181d042e6188c2b185a042c0dc41c3836a065c0888cab195a326c0df8c93190231cc0e0cc5f18ae2cdc62c41bf993632145a38c86837706ec6068159181d06ee0c78c1083731d5457d41b598ee05bc63c4197822206c46314111836a06e40cb8193031e30cc61a8c2d1842308c60e8c110222303a0dcc1af188506d60d68c50836306c40d781ab188906c60d68c52835f30ec0018c3c835b31240af8c4a835706340cb8c36831b06440c68c26832306540c88c16832b06640ca8c08833306640d58fcd1f962f8a0d5c00b17e106660c58bfe832f06340c98c24831b06440c68c14832306540c88c06832b06540cb8fcb1f922f820cbc00b17dd06560c58bfc832706340c78c12831b06440c68c04832306440c98fc91f8e2f7a0c9c00b17d906460c58bfa831f0634601818f03223f147e18bda8323002c5f4418f83162fda0c6c18d031e3f1c7e28bdc831f002c5f5418d97f2062e57b8bf480172bcc5f3400980122e6c005418980122e64005418780122e5c005417580122e54005417380122e24005400780122db40054005800a2c940034171800a2c8c003416f800a2c840034003800a2c7c003400180022c74001416b80022c6c001415f80022c64001415980022c5c001415795f22bd4588415395ee2bcc587415195ea2be4586414f95e62bdc585414d9172001a0a5c8b3000d05263e28006828f1f0c00341458f82001a0a1c7bf000d05063de8006827f1e4c001413d8e06001a09dc701000d04ce36d800282531b5400141278d9a001a090c6c9000d0456362800682271a2c00141118d12000a087c0070d020012086c0070cfe0012084c0070cfa0012083c0030cf60002081c0030cf20002080c0030cee000207ec0030cea000207dc0030ce6000207bc0030ce2000207ac661001103be32f800881db197400440eb8c560022074c62500110376311800881b7188400440d98b4a002206bc5a3001103562d08008818b125400440c1863a001205fc31b000902f618a800481770c4c00240b98622001205bc30f000902d6186800481670c2c00240b185b60002057c2d90001027616b8000813706640024097832e001204ac195000902360c98004810f06440024083831a001203fc18b000901ee0a6800080f303040024077817e001203ac0bd000901ce05d800480df02e4002406d816e0012035c0b3000901a6058800480cf02bc002406580f20002031c07500010186037800480bf01b4002405d80d60012026c0690009011e033800480730194002403380c60012016c061000900ae02f8004805301740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x70e0e18231077e3782118c0071bdd086e130821b077e377a10dc0071bd9085e12f8217077e377210bc0071bd5085612e8215077e376a10ac0071bd106ee0dd824b019633c411e41bb9a2a346a0ccc199049208e41188cee8333345468c40ad843602b40cc8217037608541dd4397867a05443588396831f180c2ff818e869f057c052834e82ab05ac0d3817d02a90b267598eb5071e0b221cec8a5073906260c48ae4872705ac253815d02a90d660af839286af0a0c0b1835906ad12a60ac839680fb057c054807c8947057c1a7432d82ee0cb218ec7150639127e42f8b0085830024160449d8b16002423e863b0cc5072e39f8ba50e89066e22f81890ac218d4329417982e2147c0bc81f902ca066a0e4cafd03922d440e5411b8236047a24dc84b1601030e0b780c287af0f5c58244998002224a24bc901160512560c4865289272134580449190922c02247c95b160912364ab8b0485bb000416e448982e626ea243c90b160512162728b06890305ac0aa43d587aa2c121ecc3d916090f6e1ed8b0487bf0f7c582447382e6127a236c15f00f911960ac802e83e307c457f446389da2c1a22dc4e3160d115e2748b0688a7139c583444b89d62c1a221c171033505d60ba85a883db07b457f41cf839e2bf2220c1c915f901c60018070838b071457e443f83962bf20e6c1cd15f910de0b58796886b1f7c57e44338fb22bf2218c18915c90dae1b58b0286c30d84581442f953e2c22216c00915d510ae54b8b088853213c580441f95422c2220cca9d1611105e54c8b088233046457d4117822e2bea1e9c76715f508ce0af86dc8443212c58041af908e2c02089c0090cc5032e11980cb199e042c6628cc719a21ddc6588cb5193e06bc642818b190d032e1e98221196232bc0898221195e0f4c06581af1942322410d80ad0332085c0dd83bb042a306c5958c1c8227326c64f8113035d032e64280cb190d10364248b0086332c0442f8318838f071c57e440596122b3c403838c87ff034c068814e87f31fa413843f795fe069c0be81c087e72bec1618051022d0fae1cc828d07c10fa6256814e823b047457d436596060d841b282f900be054a1f1ca47178e28fa1ddc3bb185d08861108cb885530aa47ca43dd85523e4a1e9c221197506660cc8c5a815b02b463543d194e2291a1aac2850506054c175835506950f3e05582c304e50f3612a8b5704b10f267b78a771ee10f1e73083771cc50cfe0af83a5067d0f166cc88331b350f0e759897f1d690f060158152877f375c0888dd4877b369c6d48d991b3636345b58d8486cf398448b8e628593264458a4229888a2d14227422586962ca41a3421985de2c1202cc0590d6a2bea0f9cb05051a06fe582839908b20f7a0dac1f315fd065e58382ef0bfe13920cac97b12ee2c520c8cb0705d61474274418f953a24a4582418d8b1e06842aa4111960204441648afe822321f457d410586ce2c0a07fc1590d25002e0c783bd031a06440d68cf7032a089410c800b0222065c0da8cd7198a336464281bf01fe321c663871f18b103fe62f8c73020a321c6428cc7198a319c63480ff0e922bea082cc8118de31fc64a8ca7020a32f210cc219191e08a40858ca2844b08a40858225194e32fc0058cd8877b345468f418f9a6634c41de8d21031e348a1dec1ad19e6090412682359a2a34720d6c235077a088465f81ad044a32a21deccd5044232e46578cb119a6331c5a78cc4844306b46528ca3037e06be0c98c8a835b064c10c8c90832708841de83bf035a06bc1dd8192877f066462e43bd815a31b21ddc3bd07762bec61586b518590ef65818aff185a016c61543bb9856016461640079bc6001c6f243b99c3a001470f42cd859a2bec77784891dd90b3677682cd1ddd0ede5838f650aea3d9a154cb0705522c221dacfb103123eca113cfb900123eea112c219192a089c056819718e1086611283b5033208621dacc6f015b319c0568c68875f3314663878b0f0a055a1d5ce5b1cde39c47308e631caa2dec725433f811201f219ccb05067e0ce41ef43a982de054a1d1c00105ca0b721cfca47179229021ceca3314410c2e231845906161d021cdcf430a563d121cbc70f0d2e1a4a1c9c9310dc61b721c4c3930712054a0bdc61b02f60e5603f83918146054a0bdc17b06590e3e7598eb505be265c582438d96122a5c5e68a9e83d70eb40f5438780ce01ac129438380f201cc129437d96122b344e78a96816f100405b840682772bec3b2813b06d31dc40ab435585020a0c1438153070a0d545894363843a087c0a7435f8696013458384ed09ca02fc046815286bb218c15a8afc86b71184231874286b32ce412b43578506058c12c43558aae0e1c1a5434f843e01f219ec8c91196054202cc05915fd0cde583855f09561392198c51d0a3e054a09dcafb0eca04ec3b0432d850609ea03fc27304f201fc193c28502a50c964c9899902ad0c8e1298b3504ad0c863c6878f16290c76371873c86371f9c3f58b1486332c044068848862f3e5c30e8f9885533e3c7c882a9156a2c1218ac85f10910c4e46289db14810c462ff83d6861f2d640f8429b94ea0a6a186c9d313a20542185c6e916090c261b28b02860b353c6b242f59b320a246cd42f38ee61dd4165411f823e2bea09fc95d160904a6094813f02a10bc62fa825685c7)) (q (ReplayFast.packedGroup 6 0x2442ff83d48bfb331c3bb8cc48bf332143898c8683272c1474582df032517de30d818304e917ce5808807160221dc42345f1815a099469b82e08bdf0dc41b98b1285f7099c17d836a8bdb2c0c1e38e6e8bd70f1c73545e987923cf42e8851f09c613742f0c18709c20b3c2f045df917e230c0a844e988c20a7614e84488017099427485e91a6a179c2ef800a8bd306ec00545e7840234822f2cf0913aa3c2a132cce902da33aa056c5e5015a1a8c13245e595fa099402180ac8bc73b7c2358edc8bc33ebc11345df835a032a024c0490062119229fc1f90a7d174e2e98a1e8bbb1dcc3ba8b14827f2e9409f413b95f6055c357813a8bb72c1c57e857315fa2c1c0b48525090a00dc2d245d98b1215522ebc575160d175618082dc88d711ac4d28b048ba7052c50b422988ee08a22e8cf4f1ea20abc7978f36841b35241068d4a8b9f355424acd37096106662b785f90929064e7498ea71d79042e0c9810b0331173673585cb9c7e39522e4cd490fca352a100cd490402352a213ceb3084e3ad22e3cafb0156045a2e2c2350499170e6b88d788b83276c2dd43259d660c9475a45bf82d2112a2deca5d148116ee44a84988b731e6421b45b79d563b022dac47f15f516ce6ff82131c0116c606a8b12824f10cc09384348b5f294452d8b148b5b35e46c645ab800205422d4c69f0ee21d0a1e9cafb0ede1bd41e945a78abe06322d2c2e5029d168e3018b068b430f3c2ce859f830a285a2cec61b03060f3a185c4610ede0c2a2cdc0cd019e053a2ccc565007e0d0a2c8c27716b209e2220cafd08822d4c0e74411960a0bb420883de8b0f15e415245858d3203fa2c0c35d092515fe14181770ab515e634d80fe8aef129c252814e89470ec406684a282b7056c0ce84808adb0d145b883488ad70a14051827688a30ffc22845678dd21dbc3a045638222124a2b0cafd03fa00f40e4455b84f62d0413e430f95fe0c3c0f74559819e136a1f4c4ab07d1155e15e82c51625153658381690ae60bbc0cb8b8b08b515064398857093514fe0b281cc8a7b00dc290453983f207f4146453782fa1202292cafd0ae605a40e28b5d038d148e0fc81fd02a5114623d84508a430bbc2b98342894702a404284a289cf2bf401e81fd087d136e01a81a908c913667608ec305be3a9c7448e9289ab3c7c799424b9e1e3b8c12544d39d723b32266ce8f1d51132e7478ea28993399c73e44bf800e394225ece3b1ca10ee671d8e5684b7096c1dc44bb9b3e36d225ccd9f1b750ed61da8d88896f35d46c444b59aea363a170c2e11ac912ce6938d40845708ac69d44b19a4e34ea1dfc2d31e92136c79842d38462136c79a423185a608c426c8f1085a70b4c79042318462092c26a8ee4846308c42698ece846308c42668eba846308c42658ea4846308c42648e908463085425f8e7e842b078425e8e6883c3001c1df8e52800f078410a8231000e381a0f0c1e11c790856257821509763732257c4af097236da257c3b7096e36821dbc3b5096a362a1dac3b5096635da1dac2e10962359a170c245095e3542122c22b048a34f2115c237045634a2017c15900a600ba0c9c19309cd06660c98cb503320edc6664237832608dc1da8cb685530b8415444e385c2138a26fc4df09c5147e7a08f548a373cfc7aa45159e823d4a289cf3f1ea5144678b8f2c8a1f3c5c795450d9db2097a285ceb11d8d14267578ec68a0f3ac476245059d5e3b12281ce851d39140672e8e7289ff397c73944fb9cbe39d227cc2491c8d070e6e081c289ef370c0e144f59b2e36aa279cd951b5513c66cb8dac89db35b46c044eb9ade360a005c00b1ab913a60058d5a89cf32d411b419389ce064c64644e799123282113cfa9044d09367d3822684833ea47d642359f4e3eb2065c0cb1a8906ee0658d428017032c0058d46835b06ec69540cb89ce08d41268241019606b467a44e7837634ba272c1bb1a59089e7d58226830f3e740c342a99f1a0aa2271cf8b05510f767c483dc89c33e1c1ee42e19ec60b8226fcf6105c10eee7af83ba89bb3d741dd42619eb6098226dcf1d05a71364786425f9dd6097a12ecee904b90b3677382d3059a3bd2169c2d31e05136626a84d91dc20b3477844d985a63bfa26acecb09a73adc266cea109973a34264ce7b097f399425ece4f077f078471c42499c1a092211ece0b047908e670482388773381411841e1800e0efc1dc8e0303c2384a1dcc3b91c410efe7158e2c8387374c0e1421b9ba2086a10bcdcf042d096e6e58214800f12ec12d80071b920efc6ec4007800e379a25dcdb30973367425bcd87096b35cc259cd6309633534257cd39048b08ac692423799960662115c3b7095e091411b8ced199208aa257cd151a2d0ede65983b599123272056cc1d0159099660d80ac844f099411383b51f6d089e1138fbe84cb09941db83b51f690ede1138fbc85c30b847bb83b71ed90b861708f8087770eec7ba83b71ed50eee1708f7e84c309847b983b71ed109861708f7c84bf097c1668ef884bf0b4c783425d84ba0b3477b425d85a63c12125c24b059a3bca125c2d31e010926124824b03c2386a125c3b91c5109267158e34847b08f412481e11c3109261dc8e26847b38ac7194239847208f40f08e16847b0ee471242399c5638c2118c2310472078470a42398772388a118ce2b1c5d) (ReplayFast.packedGroup 6 0x54a0aec15d0a6d1b7e6af82231ac1181e6c28d910c0d118e2318b5708ad1b7634781850ab51b6e09a81188db30c9c1e646d785ca0ffa36ac55b079a044415a849a8da711ec57d46d18c6e3cea367c5ed068509661ab82588d9b12ec12d45ed8d46010c57e457b8bde2c4c2bd836a88d3020c04d855a84b30c9c0a9808f04b110262048b41081510fe6b882f51af217b21eac46907a905962918165087d1b2e064844c8d932c0c24180571606163c1b046c781a2034c1ff83e902ab05840aa46c59606163c1b046c38d822bec65785fd048909f6193827c82671af4099841e846f08dc360cc850316321a21acd7b1b1a10d235fc6131cb116fe583855f0b7d1af646288c702a11aee04982508803053c0548400846f08dc08585fd19611ae601c805f068d0f5658282ef07a9064658382eb03222d5c23146b78e861d042e48043056a071a331c4550cc505c6210899302e10e2673083891cc5119e10b8da31b71017673084671cc500b602e802d02311ad63288f228d67064c32843d787ae01cc1ef42178d02085a12dc68104b5086e340821a89ef1a0427b41c38d02070a0f0c68103c112fe34084be842b1a0410a417182e2054a357c2f705b91aae069805108c9145e0c185168b872684350873c8757396c1d543c59b4e0ef41e285c28d5339844928e62886b0bd46d14149824e052421a46a79e9a3c6c26a469b9e863d1451a867c8d2b215c4308b148d270a0c12b469184ae094c15a80930e79023604684628d1f0a1c1408b12825304a439e468d9606164c02b83608d17165c29d8a468d130ecc21546878b4610ba2bac575160d18462ad82830729159e3088b9d0acd1a16055847b08011a0e3c0878705b51a066e382b51b89032e0658d371a7d19fe73c83b31ced19f67a183a31e89165e2cb8a75160519ee38b85848cf30bb422d467796c6093a33ac55d05ca0d0a339c71b0e3a0542326cb0300ae11fc1b0423383fe07ec58940758dc608ca033c0750c9a019c061467195f611ec015466f88b20bbc026466d873211dc330466b90ee1c4442946699d7a3afc1e18e9f0995199e02180fe8ccb06e40e0466388be2c4a330c459089d1846374876f0e8513d67a583ba89e313d42788d991b3636445b58d84827b1cfc09e873c802f004400b81eb05fe11dc20045f983161242288cafb195e17e4085450f95f607ac23d80b70781097e12f85108473097c2874217842e08e20ddc1bb1aad032e0658d588a23184428842cd8c223ca2124c2cd1d723b4a11ec23d0b660924724465f847a3912309c23d1c850b36166861284bb3b5c12e45978b2e2bfa15ac2b510de2bf2083c10713b60cf410984988a7f14fc57e45bb917e16ea315c4770899170646285c08a8315742ba839e894b15045804467923a0e244928170874714d4315419988ce0662181c4a5075a0c0c1d145cf8b9e12ce27284b28adf2b3420f45698ade15a4589465d80aa0d8232dced504b9196602a84648caf1a8435183428cab17bc1a5411f8d2a03fa08ecafb023a2cbc08f450d8a1a143a035ce371c7d016602c8afe80cf019c03582548ca73af4328c6131da20b32327c02100320c9c04f85908637352418d8d4a825f04bc3bb8afa8c9b01cc03c825480eb01b403a82548b931d045ce874287f335246a585c907f105260a481568c97331c662812f0bfa2bea320c06d0c810d76580835d0c9308845dc849089a739845bd8e628497134c1254647960208842488111177209e2322cf370c873c6c791464180ea094a0e7cafd039e2cb40e6463f960206bc5d68428841f29d4107406f84a201bc12b45ed9b1a368a1d5c3ab0bd90c9e1418326820b2c0c0828b75061118f634b80fe8c73029c236462b8a66054c519862a8c6f18447934633822e2d0c08c4631862a2c0215dc05705a101865818aff009e163c1848061057518be3fe8ab3154518b6001842102a518ae00181568c532c1c177835e8c4f22b424c462594ba292a15cc2b904a1188e055811883c7078c03481168c43392c5818e6b1cda0d9c71b84bc86d31dbc1b442e985de15741a1405b85d20d2a02cc05b00b22c0a30fc2eb08b5090e03a806d049d08fe121823f0909123638e86b10af10f56582809107aa17fc5be83d682e305c40ab413f960a04fc24641ad84ca34dc57f8afd1a4608040d68d3f1aa50b4e2f185e5015a16cc13282d28a1b178c286424b8bca178c125423184ca17942f180ad0b6608c479c42cd8bc60b32272c26509c9096e2d9825a800f09942d980ad000e395a11cc5b3047108f62d9823c89f316cc27c41bb84ca06ea30ac2650359032e13280ca83c309942d980ad03c112fe05682650b6612fa1dac265015a0ed21dbc265015a0eda10ac0ad04ca16cc10a8e7c845702b4132822a895f099405684ae85c3099405682e0848b09940568244846f0994056823682170994056810a89db002c27644eb801613aa26fc3c909bd0aa61e482a889c70f2427143bb87920eea26ec3c909b914462f285108a1f1794287425d8bc6097212fc5e31db6097a309c5e51e2518462f28f148c1f1c5438b81508c1b1c5438b81b0830306042404047838e011c0e64609960a0bbc22c839907ad181e17a8da68c0b11dc22244738bde11cc58945bb915616ea301c92f12620542300cafd007e0ac429244238836108c58943d5960a))) (q (q (ReplayFast.packedGroup 6 0x362158ce9309b23a9c32d8ebd0c6e1944151cf3b1e463d3c79b84f505c109be7598eb5084e18b4192426391561262123c2c30afe06140be81eb07fe0b740ed82f7142e18741ca414b829604ca11dcd990546366a08fc6ad023e054206cceab0e163b0474980d8842b198c36741d995b2083a0cdc16901d906360e585ed05ae1bb43a0415d87661812022c5c90e861a940e340318062011209fca2f14622c5209ec30d02a1010e0218b0082672c0c1378ba1090d0456358858481eb24740ab40ef85be3a2206ac4ed09e6070c27c823709ca032c3848d7d1b22369c6de821b0c26392c72c84fb0a0608ac25b84bb04b618843858e991d56142c26c865b04be085474a8ea71d7a194428982cd01a903a67978f370d4d0366753865b1d7a18dc32880d59e763c8c7a78f3709c63d2c0c383bb0b8a031627082ce8087151c29d8549161205a4021818b0e22183457d820901da105c074853b0a8e2c240b480ed0086062c2a4871115f6082430687170446201c15288950b82076c06a8485083e17ec2ff861d027e258c23d80ab0892100c062842101b203d4015807e81d314ec2a38b0902d203b4021818b0a921c4457d82090c1a105c29d854702d203a4076c5a3090903a6021818b0a921c4457d8b0902d218341048223100e03a42a3853b0dfd03a623d844908aa117c20f861d15f602ac23d85470a76152c22b80d501b203d413c802b04c5036634785b1057e09e2021c04310ba2c243fe84908087010c075816901d214ec2a580d9039a217c20640eb856a1242074c04302ba0ecc0b4853b0a96152431880eb0bf617d40748afe81d705a42a3853b090903a62c687030de1010e0218b0902ba24bc1528a89151e201c4068223179a0ecc0b485470a76152c2a48597134204cc2c28a4b14ba115c24280e90bf603ac15a81cd008e03b457f40eb8a8e14ec2cb8a8f101a2a240998a4b090a115c2c28699100e088c07582b1048e08ec077858915fd03be09e873f0daa04540c28a1f0ba60b62075c5470a7612142fd80e908ae29742c282230766152c2a481cd008e03b457f4043808615f457f40439612057449782a5101a088c4948931076605a42a3853b0a96152402182b510be071c02380eb0bea03bc2a3853b0a920cf4581818d15fd03be33380ef0a8e14ec2a4818d15fd03be58186b115f62bfc223858d0e06198a021cb09100e057449782a5101a088c49883b302d2152407785fb0bea010c2fa859902b214ec2a4869703960dc4581833d072e03fc57d805915fe11ec05582c3088e16342c581188087010c15586f10b1a2bfa021c5f50bf614ec2a58549038e0734021837116060cf433386b115f62bfc161858d03aa0c842ad40ef8a8e14ec24240ed8b1a163c0ec81d504662c0c2ad846f0d620c9c2228afb01720b7436340eb89de066c12b80eb064203bc076826285a70c5c2f442658dbe1b042f842618dbe1b0433f868105a502b633f86df0d821a041e482650bca178c2d980ad077e0982118c67f0dbe1b043408230899319fc26440078dbe1b0434080068a0719fc28142d58cfe0b5225fc6c10dbe12fa1dac6c10dbe0ed21dbc6c10dbe0eda10ac6c10cfe1b7c10a44af8d821b7c25742458d820912085c6c102150c1636f830489db1b7c276400b8dbe002c6b68d82830f0c5c0c342cf862e0b3a385c67f1d011c2636f8d6a8e0f1b7c6b447058cfe3a0a378c663162611bc227458b826e198a1b8c5990b160dc423b80930de2113a0aec15d0afa2bfa0aec15d0e0a2c240b485470a7612143838afe8e0b2c240b4853b0a8e273c385415d8e1a05742a5853b16120ad40b4885f039a088c40387050b4617ec2fa870915fd1c3658481690a76151c4e7870b89021212384c9cf0b1a07640ea841f0642187413d47058a8e14ec242415d961205a42a3853b0e0a0574242870715fd05760ae8afe8e0f168c407880d0d7a201c111853b0a96165c4e7858f083e2c0c30e85bb054a1bec2c28a5d0d622bec1e780ab03aa164411d81cc8e0b151c29d89cf090a12062d1841684c70a14193809b017e02e41a38403081600dc131848103d51c061a5804d017e0c9a190c2810cc601341aa415d84462c244038701101e203419e859902d2151c29d854b0a92165c4e7858d02ba1c142d185fb0bea107c30e8acb158a1c1c52587d514b629440e585dd06422bec23d83cf01560b0c0f381188e0f1c0c3318b13068611bc01b81eb089d1c162a3853b09091c0e15581fb03991c062a485470a762c0c0c68afe86e317ec2fa87030bea17ec1b887010bdd1c0e1a584550cc61c0634782ab07991bfe4e78acd083e168c24246fb901a203c19e8a4a8df32684352873c81ab03542a3853b08ae05a458346f78e9a1d3c24b430d861a1ed450b46f3915e2882022c04508c9111e2238b49089d1bc6235873c8cab198c32a46ef813e0462376c46b06851bae01b80d3005d178601b86aa87a72bec38889b307a604ea2d8c4570b6203a624280e908ad1666230859883c31b7c33f86c103c21324370821485c30c5c27185e084571b7c360822b060a179c17046e78972085a372c9cf0809026e060809b02a50d062b983408dc3392c2698e4c89d71b7c6b584ea877b364c1de42bb85762c0a2dacb09139e10ba29bca5d148d0b5e3a08b9f0e890a9e0c587110b6a0b5a151c2a70546) (ReplayFast.packedGroup 6 0xc1425a45b19556107a0d6c1ad0e0d13ae30d847709d5166657f8d37040207822c5c39909c311642264139998e04d46624137998a04dc09c44bb89c22bea12dc4bb04b50ea67a18f4505b614d429983a883cf079c57d414b914a052c5104341807a0d022c2c47b0d9515f616181168ae30b3479d4343868617b439e44bb889212ea2b3ce37160639341e3819481eb398473186a901e9134e38584d30c41152e72a84e88a8f2c1c0b485710bf61212212c12d1625107617a8da2829b3acc75a841d084a2c4a0a5c14d029514ee6de821a8a23023c1f544938fe2217424944f59aa61c1a200c1eb0801016e1b7805a89df09bc12544eb860e07ac2ea840089d339ac38544e18586082a150cb09159e0a841c64385870a1a3a26dc09107d513265b18274897f08740be83ce897b0a447a244b988f60ffc22244af900e18fa237c3ff0c7109561298b5104a911b6051859088c7164405b832688af076c50b4449860a12da0b8ceb31d6a109c0b844478dca2c221eec7b3146a0b8a167c3dd059d05c64cc8170886f3a9c21ace6b0e163a4a16cc2d90e1510ce58182f906de0a5a205c037038d0e46205840705f20e4210bcdb9042d10b6040846c884300f41ba834687932c0c142832704ce0be414b413982722c4a1dacb0905e61774553841e87470bfc16e4317862e1c2a1a4c34b165a0d22190c0d1014e045a165c0af06c50a46299853502a503be74a8ea70cd203bc75e424781420472028c051018e136a104c9cf079100be01a802e83cf02ac31941d5897e0f1c264419b939e2b343174195897a1322093c8950c4d039e230834281c3066c58340d581c2037c1a140439612010c2c48afe808703540c589cf16021c4457d8aff00862c044e784048087010c161822316c60e3430e847b01560c8413a40438b2e010c57e89cf16022bfc2c78b03079216342be80d50e222bec2a3853b0586079c1df40d78afe0e5206ac0d5134214ec235834b01ae010c57e89a3133a2c242a385971602217c24882210446201c08880e7139e049c2c78afe824f2c0c1df8aff0b1a049c4e781110b2e21ec0f38afa824f075458089cf10be12444078319067a292c52884a5024e0b2c0ca85ae83ab079c57d41ab813e054a0caca31115628820a0cac5083d039e2c48afe81ab010c57e80d510be2c0206cc69d0ee2072a06ac14115fe163c581858d0afa14ec2a3854b0a92176458489cf00862bf42cb83bf01aa24c449780d904122c04069831909220b0c1e48397100e079a06ccb0115f62c2406a893100862bf44978aff032a3a7c2c78b030a76151c2a585490bb23cbc2c6857d139e34dc2cb83c901ce159c06c8127071905061118490824f20340d540d98b2e2bf45818931079238dc6908615019613ac38485110b9e1c1c6bf84f1195e2bec2fe8c9b045635ec1de84f709f23b241df8e4b15122b3c4298f831b0a044417a861d050e10d42bf814104f236fc0c281d50146086c6a48613076a396425c84fb042e38fc1d587050a0603645288a5b05e6072c34b87d1086e180a06cc3bf15fa2c0c1e48141030a0bd46c28afb0bfa32bc78d8b071a42292c1d1833d02da1e7c2dc81971ae209bc33e8e89095e036206ac53b0a8e2bfc1df858f1606152c2a485d90b1a15f458489cf00862bf42cb80d516020b0c1e48421024e0f4c2cb854b0a9214ec4e7858f16060f242a385d90b1a15f40a081850856285c407880d115610b2093c1e7100e124206acb0116122bfc57d853b0a8e0efc78d81951d3e15244e7804315fa049c0218d210a22173c3838afb195e124457f853b0a8e152c2a485d916122b3c7c182f50086348430a80cb0e1235fc3038d8515962b1457e8ec90bfa3c6c0ca8e9f0b1e2c0c79789cf1a6e165c3fe880f101a35c421f833d1b7e292c10d8a5d14a2296c71b85dd0c26039c64d856703961a743e682db1a960352093c41f01da05b414880e70ace0f4c0218afd0b2e2c242a585490a762bfc4e785470bb2163c581839d083e03b40b6812714a22bec14880e71c6e348430a80cb0e1214442e787071afe18bc6b88d79077a2aac5538ec9195e3cbc69b8d8505ea10fc7c18dbf0436184c64d85fd15fa126c43d85dd03961a743e682db1a9603520f3c47b028202ac0f381170232034c35c8246885b05240a84421959e02ac30e82870b210f264608624850f0a1c14083c887a7201c33541ab854a05260ac83968283156c1438420824f06ac093814902ae050450f43a395fa292c219833d0cae10dc22a845f0db903567258d2115fa36bc2528db90592085c71f83ab1caa1c1406a40e789d211840738342832b163c581853b0a8e152c2a485d90b1a15f458489cf0086165c4948acd042222bc0c28a21160e0efc29881951602107c16180ed02da0a4421088070921065629d85470a9615242ec8597139e2b342c78b03115e2884517839d160e08440a1818512522bec4d98b0105820f4c20f811110ee21cc555855b032a0a144ba86f5074510862ad82810793198c38043bf88c62c1a1b8c369039501d640280748643079c08b407f816e01fa18bce4d160638dc1e385cc80eb1bf403a42a38c6e0a8a186c3bb05c1010e0218b0681b3096c28280d90a1a144a17bc42702a63acc2108eb485b339345818e411caa17aa15fc9b5085903667258e410756395438286211d2e)) (q (ReplayFast.packedGroup 6 0x132074c42d0ace05c404d84cb0496194479280e9059a3cf42e8830c851f2c2414383c906e2217c35089a10396062414383710792217c35081cb07ee106a006c4eb001a0a3a0c4ca8317b2203c406885f14ba062435e8a4b14e20bca20dcb09101e20344e78a5d09261af420f8a4b154e29c453985dc87ef2c24406885f125e180c110874d118e161a143c85f0c4109ee2ae86170306146427e828704f50f2658383c9095612b42ac43c9960e001c0aa829f0ab10dfe3138066863f059c18f845a86e3062c3888afb00ae12ea1b6cb0904fe1a02191c161064502360468484863f025c04181f685730c2405a836082eb04440ba42a3854a105a14fc3ad074507a61b781e884c7054c17c836c823f0dcc08f425d864e0dfc34741e985f20daa077c0ef092905b616183f682bb0ddc2444145856a0ae207cc951129e116432b829e813b076c457864c80931c4442f814510be0dc2003c049000e027458380f395f6015c25683ff09750126003854f161201240b68b070cfa217c31082230afe1c44110887b101e0c6400380f3028e0bac26884cf095a11dc04e89d5042603e423b83b103d6015424c40f9889e0c7c07c8a75067a292c52d8a51076a072c34b8263054903e62c7842d020a0c9c0a9805504a602041f440f396122c1c17580490e22217c00384d1099e27542c783190c62189411086030446056434b83e903961d3407f854f14721a740ae842d00c60c9c12940b388ee015c05582c307fe048a024c007160e134426784ad08ee0274584858f0946166c1f4862d00aa012423280b3064e03e40a380f3095a02742cd854f053903e61d9844d0c4a03ce07c80f282db001c4ea8404828f2c243fe8ab30831019e193806702a5001e0038afb00ae12ec58381550dad04d657d812f0269001e3078d8516121a2c3fe8d7109da0bd427982231f060f1c583815505d60bbc1728e891b5e156464d885f0e2217f433e823701b215fc69b84e51a7e032c05d8d7d0c0e10fc29d8217047a197c27f82d5028e07a4027805700aa0e540a9832702f60ea40b88caf029e1874040855b1e5e08ac78d81d3096e352436689cf1c82107c76483ab0b4616c412a82530a0e34840b6850d000e0a4c28984e91c6e3a4c0f08ead099a19a4760865104ba0a8a0f4c14716122c1c345815505ca156433e82eb101e203430784770426273c24c800d076207a419e8263072d07a658482230afe1c4442f82130b1e10b41b081e907920e542ad83fb030a1a7c20d87770af20a922cfc66308e512664e782230426163c0a7862d051e05640e082a5030a106c063c8ab018d106e2bf858f085a0d841ca81db0c3a126451e8a16828f2c1c3078b090d161ff40aa82e50ab2163c5b882230cfa15fc388885f0cce0bac407880d08ee24a449783b30c062a3c54481590d2e053c0e580a90eee1d34254859f009e18bc0a9832702f6186430580810ab60f34061818503ba0f9c20d8555072e28f451c863509b6287c2e982ab028e0da22cfc159044611dc2bf858f072e28f4216836103d20f240ed859e8d3f02a42bf842d06c20f24317815307ce0204061459f8b3e156a34eca750df51a2e42f86208d032b341c64155843a0552079c0f3049d19fe0a7836302a915662518559029d183e58489cf0809147e42f860e85c3097431b8f3b0a3e3d3c17083bb1e963cdc76486b4851f18b40a78055051d183e3078490840f081c0a9467d8222199a33bc04f06110ae633b82b88cd701541b146178c2e0b1424e466790be1c4424d428b851617ba316c1a90c5905d60c281c081bb14a40ba40db81b6037422140bb8176179c27a41e795f6015c16181e68c7f0154082463992a23a222bcc6970395019e04580668407080c22144958af2016408240bb896612542bd40b3816602ec1b646278506189a0f3cafb0906079a317c32d0c5d18ce21683948c5f0e5405e83908b7316e47a1442d809e0dd408241a795f606a40d3814f07fe10b2316c1a7029d189e0b383228ab301542ac46258ffa216c31045bb93ae16ea20cc41917b2105a310c491175e10a210dcda304350d0e4a3894108b20d0a306c69f0ee21cfa09ac13502a51236388848c8b6b2c244038acf0b69181673785028be30d9c71b45eb91be29222f4c4610c55152e5818e4d078e152a04cc099029d09061208226826f04dc66345e59d7a09722f1c09b04b9178632f8e58891f1ba4247424d959a1bca11ac2350499176616180ab08f601fa2eac10b096113de73785b0896b030417c8402883b35c46bc84b508390fce7568ec087170ffc1f943859ae20edc17a86cc823f1a3c1c5838480eb1c5403a40f78e2e03dc08f43d390be0f4a08ac8c30e1e045211ec4f70479070e0e1823c89f313dc27c45cf838613e2120c187048108d60c382348a071c1428145cd8e0a3a622d8c7051d2d06ee0dd87088197032c384421b9b7e086a2bdcd550e0d136e2bd8b0288bb117426d414b82962c0a249c5b116110c861908afa891b124c580420994ea0822083c70315f9031e0818106805f031c01741938aea1a2a077c8c30919026e077819280f301e404d413f827e3d12216c0a5022d0d3e044834e83b31ed40ec4099813210b22e2c19f033a053a2e0c19f0bc112f625e8f428b7328bc7a2412f95f604bc3774385870a0c9a138c27112e9123e4be848e8b67) (q (ReplayFast.packedGroup 6 0xe8e17283a2891726742e442c793a2049a0facb0315fe0b1c24541b595fe06d459981f489172bfc2ca805709160c241338097010607b219bc47b0b15029e57d80a70ce10b9e58382e7066d128e055827c85f70bec0a9424d94ea093224ec9cf14ea28fa139c4c904e512664e78a75147d1256111842a891f1a0c09f44018c361002246c00715f9030605e80c108b511e615a849a858329ec16041f78586015c0fb41138c76044a160c9b7058111b60c587110da61132232c5ed0e89044e23c8112861f0724012830e868317fc1a0444f83d612e20c7c18f161110fe1148b02837706ec6a480cb0c2a348c6908b611a9506360c68b0286ef0ddc58341358eee04d2029c05315f503f628f8b0081ef03f407b433f843e0cfa174c2e91609038642f80e0842f29d410b41e983d22c0a216c625160110a63338b00883f10b4581441d891e2c12093c927024d066e494819a86370c6c580441b95422c220aac4ad02a910663248b00880f188458043f9925e16ea03ac92b00e90fde22c853c87df15bc584401d803a006407443e186c609f2022c741056a01121edcafb05860952119c6190c1608ca19fc0a9067d095657d80ab0ce10196031806504a9065e5838169032d0f2601e83c8832f15cc0cb43cd96020c64152851e87930dd42b643c58b2e291a1dbc0af07550ed613383aa85470a8c58443ab96060a5c599836a872f1064584405388fe014a186cf4b1f060c321bcc089043e094213ac3ed07de09d21bbc2910cf2054a0bcc28302f10cae142832a86e3068457e434386862c0a1afc4af16010d0e2c7864c850f17fc1434341811e094a195c08f049d0ca6463867a863b1234580431b84422edc0d7417582ea0c165ae81ec85e7062c22642e9811e10541ed42d39f060b3432182d285630dd41a0428f9d7e1942014c03900520462143c2e7090909ee1bc868e84e30f5c1af42478556095a115cb0702d20cda0b6caff0b1e015c0b642178b2e06e41b0406980ee01a420340bb89ca2bfc69b8d3f017508366bc86071b260f12103c2b5044612420e8c2ef07c1014e57d814f07fe014c0f140498766032423080488313128c079412595f60494123413f827e3d0a0aec9b30dea25d208fcafb014a15f207cc9a1063903ce1f4867e81df088c1e640e99a92352c57f820d040d038657e82b502d2071a061c45905d1013611187fd04a9012623d844c801b08dc2728d3f09ea12c4182841d1ae20edc17a86e6800f2c2400387fd10b6124458480070ffa216c0c5862508522bec08880570415001e0068afb00ae2c1c0038049053e12ec0aa83fe809312ac079400d88ee2c24074880f101a088c00689d5080a0f240708007160e0dc442f8b8d0b1e19f42bf80490c3a2b2c562849d031a047c0e587730eea0b82024c00d13aa012420f8b0901d2203c40680e1160e2e341e48371000e01345848aab10be126c252887b02b9013600689d5080a03a411183c9161219f42c780e1085a11dc0f483270ab6063430c860b0aa2153c0038b07171a012420f80f91d122a9c5558f1b1c6e0bd46c284a1193608dc272885f06e23e0c6d7849b1a6e21ec69f80bb087e085c71f8f2f01b201342c7842d02e235c464d823709ca032c6be8d911b4e13b42788e3709f20f1c726850105aa14ec3098e591cde16c4283854b1d263ab476082390a2611dc76482b11d3e0fd41fd8271089e0dac3628d2108be0ca42f781d302d20aac0e840498792217c1b88b0901d22034301869703961ddc00689d5080a2c1c0ac83e901522a2449783b3044619f42bf8477101e12842c7854f072e111422781e9085a0634031845508be0c9c0a9860b0c32126c1e6855b01861d340c283e701fe136c51e8a390556174c02440e990be1882070c0e1001a0f2442f83710d42072c2c785c308ee2c2440686e31342153c0c486bd08360ecc301844f065603ba070c85f0c4100361e4837110be2c2458380070b1e183c23b828704462034407828f0aba129433e82210afe21ec006861d17b22b1424e811f03961dd4170818c801b001c58383710792217c06c828f0aba013430782f51ae2326c11b84e5019635f46c28d911b4e38dc2c78daf0a76184c5848d371a7e02ec21f82171c7e0eac1108287044619f4252880f101a05547c180e1193608dc27280cb1afa36446d384ed09e238dc27c83c70b1e15746d7853b0c2613fc2818d3704420a7c06c85fd068624a43018ec91d123a7c00686970b623cbc0e58eab0ede1d343a8850b05b603fc657822b096e1b341dc84e909b2196c12f8513067a03a2070c3bf04f63cbc78d860f05ea35c464d823709ca032c6be8d851b22369c27684f11c6e13e41e3853b0c2613fc69f80bb087e085c71f83ab0a0621ec584885f01b23e0c4e78493083e2a9c07c80e11d1234842d882711d3e3aac285815d0a96136411c85131d920ac2170c5af067a29d4525418d8afe07a4319411f8d46195c1a3845f04ce047c236415d96122a9c4e7833d14ea292c52885af076a26744d7873f031a1a8c4a5815d068d0ac6216854b02e20ac2138cc9b046e12c479783c71c6e03642fe83c30a0e3b2428682f3060a12dc36683b909d23a4c7568ec105c23af4266856703c226cc457820f14ea32bc51081430eb209c2179c3f9063626744d687750e7e12243518377068d01361d482db0616) (ReplayFast.packedGroup 6 0x4b423a811885c70b8c50d81db0d910d3646a85ea868f1f54523433196060c1c241868c86371874196839483a317fc0e840bd960e0cc405e403383c600ca12dcd8505ea096a188c68305b61e2409f4295878e13da13ec2f508cd09e6177834c83fb390472682d91caa3a4c27d8ead0a1608e47608ec307863a7c75340e98c9603a2038c1fd009e01c2081c267020617ba121c5890a2d06ae0d5827c808f2bf42af8046844b2bf40d085650ac1026e74f809a81eb03d41e38b02841718140b184e483bf054c133803a836f062c407880d09fa2c0c57f8711092d00ee230803a832313dc28181638dc2395209ac61d09dd00ae57d80ab0055000600082a482470dbc11241038146182c14a827882030dbc175834681df06bc19d831b01dd03c60808103101e03f205fc2850662064205ecb0709420efa059cb070abe05a41df845b13aa168c1f7407b8a4606dc17680bf08b500e629181530072072202fc0ab0b3a2d8c2fb402f805e2c02018c33d147d00be0178afd07620eb401885c100bd00c60178afd07322c14161803104462c24223857f101a203c1d883ad090617040a784bf02fa0fc42ad828509fa0ed202fc0f3160d00be02f8399160a0b0c01882231612111c2bf880d101e0eb402b8483000e13f40178399160a0b0c223857f097e05f41f8855b050a0ed2017c1eb07fe02cc355820b090617b40178433026a1c4424f81ca80bf0e6458282c30062088c58484470afe203440783b1075a015c241862d09fa01ec2bf84fd017a0fc41b0829703be017c21984a2817b0f3c32781df06c901ee059807b097e156c1f88285076900c61888b09139e0e64582805700622c0422386890c3a082c25f81eb033e2bf442f840680632c041888b09139e1a2456783b302c60e645828417156612fc0f580310d5602ac139817700ae120c091820b0b460df4583871101e21ddc2f6831503962bf415a81690486054c25a80bd0ae6116a188cb09139e0e6458283ad07fe2c0422386890c3a12fa14dc223022206ba11bc2370af634dc25841c183822bfa0b6c267007700ec2b640618a962c1414d855302da1164580885f04122c0c23b811100c22bfc582839908da106418a82230afe2c1c2ff841105d2054a0b6c20915fe2c0c2148afb02da0c422a5c29b16020824581800715fd13d62d982f508cd114e27a85e702150f3623b858a870311242f38264853729744e78a41118e0c4c57f829b16060e0424b8b010e220f321c0c9cf14ba2904463831316020a940c5831484f72bec161862283d307a4581425d84ba0e04193425d84f60972178cb130d1e0bc2225c44b16e2114a28ccd8505ea363410d410b821615ec69b85d4838713b40e145039ce216c227dce710b9913967388502896f39bc2e644b38cbe396a24ac61309f506ee0dd8d7c801706ec00540cb819635f21a7c0cb0015099613284b6846f08dc2594181846e1392085c10b096502661ff809881f708740c040f781f603da0bfc19d02fd0346068834e80270ec400942fb843a0bea23cc9d509290cee0c58478858f231416341c389e20cec0e140bb817634dc0dd40bb801602ec6be84f11b5e173a18ec8cb063912a608584e4863b1ac425440bb9ae22c046d785cf0a32152c05d810b196221dc18e45399b0a0bd429c422585d608922a5cd8500160bd42794519801635fc27844ef8b46106a1b8c00706e100b6014802d038901a657d80a100d20462019c03302a50e4e23484ee82ff05fc1c944d3831618c21a7c3a5069d047e57d847f023d07b61988291049906e60dc859715fe07b45ae851882eb2bfc088818502e912ee0b784bc891b169c2464219960e0ecc494821904e10f4635e85bc823f2bec02b811e84c329441e84231846209847a6449795f6015c25d40bd85f202f420141218242125a237cb010e2217ca1a1c54b09a613a2188cafb16060d0c02b84bb02370bfc1ff409983d60262019c03300be046a08ecafb014201a408e40899602001c57f4015960a02241884013802a004c237405d998e3314325878500b915e65388a4f1495021604980850e810c1675989911d69070618281c086f7393458183c70a0107961bd827a83632c0c23b81e48293276c0d889dd029115d623d83ad088902d6581834308fe015c05a82d08adf2c0c17f83608677083429d433386760ccc24241638c3a10aa0aec97d02b9021e57e8163010e095a07cc0f90d7902c617f80b1081113fe42c8865162913ee27d84ff0dc2396203ac8c1115e0b1c03a44b1846e12c22accd3f09e913167a184c5160d14f62ff86268a3f2c0c01080230a3d06460c883268a7336446d341e988ee07a228fc477076910be407880d09f9003669b8aff15fa348c00640958c3a10ba043c087012a0732243c19306110486090848685f705f40ad413d9606099c2c9867705f501d656c807502790afe569887b14e60afa28cc5970cc90036100800c89fb0cf424e444182ce1a4a1dac3b516050a3657e857315fa14fc29c828d007a1102275c5a3072d012e57d804b0db50d2e2ba855d148d06d61a5846b09d5020e04b8083036913ae1a385ed044a1cfa26dc2ef037d134658283990821133e2ae80430aa906060b081808993165c53a8104862b0c5458044af95fa15940fc81c884572c1c172822a88172bf42b283e902d2102a1eac3d51609))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc58183eb16022c1c2b98447160a0bbc40385b50b4605a422d831509ce020c0f94455960a3cbc78d8b071d92116420884e287530f8c2cb832f06110bb65828b0707ee0e92060c0c105da0f7a1c9cf1b0a0e14347978b07094e0e4c23a83a8870f0e1c320811888630bfc2e243eb959e2bec5818afd1602201c23f83eb139e111c34483ef89c22c121f5c80703160c5219fc4c908ae0eaa169c53505a50196583857302d20bbc2ff8459032e0fdc19f845b0e0201941f443559d3e3cbc78d8355160d0c1e23b8303060d0ef649483ee867f2c1c0cb83f7067e0fa21d2cb07160a0bbc22c8197002a0fa21c5cf1b1d3e0a542868f2f1c6e2c1c71f831706ab130c749865b0716089a0ddc80d101e0cf2046c0cb037501ce58385ff05de19bc314808d0a2101b67a18f450a620e6c0b482230aba0e941e48355097a0134123806d00e50e9622a86630d1e091a124c4c3049109ae15a885f039905961ba8164824f1a6446a812705490946135825087273c6c58383f3099a196c32986d11e460e0628d85d107010e2e753826f8da23d0c7a2851b0a6a28d40c3826f074a09021bbc45900290da625d848e86b70ad435d434f901a0df211ace9f1d26130c1de41a59d3e3a245828f1b160e132c04d8f231e6e17440628235015a0eec7a5838b07263d0a039c07308e5068e0d186eb089d068e0d281a3089d05065538140827310c409c831083c3326c0f04165807a05920f0cafb195e078200ec01d0acd0ac658385ff02d215cc177845b0a6a116415883eb011e0dda17ecb070bfe1532128c195003b35c41d4801d069d086e1e38604810f3cbc74f8f1b05fa2c1a037c2f50435011e74984a6800b2c1c2ae81c7006e17b4023822b06c6021c037825704a2054c049800505d60da422d86b706b6268438042499d3e3a4c7538f2f1e362c1c2f184cb0da2146c0c38241015a13747a785d11e863d147918535146a09bc12442fd89863a4c75384c6827f0b6c17e813f0dd226743a0444b9d3e130c14a844a864b18741c6428f9e5e3c6c5838d710cb61b44188851b003a09ac12d819509960a3c79185d11e6e031418682411e863d140568a3507760c9412543119e5e3c6c3688b0702e20ea43298f4f1e463c6c5838f2f07520c421decea707790b4e1418442859b1334154865b059a0f0c283865305a50b3674f84b5099614341478f2305990b4e28682d2898f143432d86d10a36112c0c38f431e8a08d429a8a35015a09bc26a44c18aea113a247cf430d36131c1a0c285068111267a7830c83c317f40f0434f88920bd436642cd869e0b34247424b84960e2a1d2c4d50159005658283a500290c4679b830d86220c32200ce9f05be1002145cf43097a130433742038bde0a2c10144db8b2619742bb412595f611ec09244018a0a136a1dec5e5047210021c0c187077908c6056824081bb17bc2b480dc80173c8c118800a86cf137c11b42059eae137206ec583040a0372074c44901d20e02035c4b702c60d9c03544db8a1a136a271c2df094f141c1f98239094d123e0c3848e877b0ef412044df8bce156226dc5b7094d136628d8311055e3cba26ac65309ba3c8c2e842cf9e460b3a113c2951d4e143411384a78a26196c0c386d1091f09047a783bc8897143432d84018a261b440c38f4f046a0ef626e80ac84933af4124438b89aa3d32166c2cd0a290d3e1668f3c862318dc28a42cf8c6e3cf2154cead1d850a567558508844f3aac76141bd89da13ca0ddc34f09e1061e7c184de818b3e0c27140ad9f060312005c0ad0376185469f84b10af635e41de853b0d7e13dc7558ec10cb618dc79d8d8d08ce38fc72a84e91d263a9c75e86511e463cdc7a883bb059e002c27884f9092a0b54282850d0a360aa411381871f5d01ee0de807a807300e457e40bf817e2c1a09bc1371611044e30c8112802300441c5427f89b62c1212ec27f15fd07960f2825c81e303c458042798e2e18f20a3c147160509a62258b0681f7129c07d40f7919603da0a5c29504d10486090814b02ad00ce53a8afb058611fc02b803282cb15cc13c410195fa15cc080816485fb123c3c1831082cb05940a94113858a044a121c4a10c360bf428e824280bf0b0c02f428b8516099a183c3070801130e74f84c2861712f434d830b0791130e26c81631d5512d674f85090a0a3aac16f8e890321058e25b816309f510c6663878b19890e2e57d80ab08f60e2a04ac095161109a67258b030bc209a21edc5af08610be6133807102a500fe01f857305ca039a0a3c2f90a3d02563fe885d080e124457d818b07b60cdc58287fd139e2acc04a844710ba2bec16180ab08f6051c1d980b70bf204740a9817704e5004e009814e893f390472a834288eb03d40ca42899b360a246cc446d804600841c440f58212043407a426b8032006c1c4426989ee17c40c8409b813619420e0c26904d60702232c11d02a5114e69f845288233d0c26284bd09860f5a1f8c5c1089d0f3e57d82c30b8d050e4578a751442050c107403b86ea00ea1d6cd8d03a9047e57d83ff023e053a1cac4e909f50ae60c5849080672bec2cb81b905720c240bb8032852b178414a41919c7e0642018ca7500610dbe01f8464814302840a9427f8306164c0e0427d834212720c8c4b3032107566d7827c826f09fc202412d826e0752050cafb0142) (ReplayFast.packedGroup 6 0x2c1c177857302ca17fc0b4845b05660412041c259044604a43448d2308aa08dc7498d79075a0c5a011caff160600740148b010e22023c5838b0508b205942ff8b09159a273c2b9816900462bfc581801d00522c04388808f160e2c1422c81650ae617fc0b482ef08b60acc0824023865604b45838b050bfe05a41958b0308b205942b982ef08b6008c293808301720e9c238847d087a027c0cc812a825b0c9c12c81530a46088c0948177038a1a240d78339022209d2095c0db05e100865818b0700460084293852d017211c423e8b12820b2c142ff82ef028e07cc30481bf0a5e05dc294822d081e0fb42ab8610811f2c040478b0881b32c0c1e384f7096e3a2418b845908ce016c11d401d96122c0c1e380291e5e393478d8b07193606046b8808d01962bf469082371af208340828d850a320bd46c6823d06f604ac4e7812d1d3e2c046d780890e22217c2338f57016a34dc06c85e1062e12c430284b71d920e2c08d8e891d2a0074200412d96122c0c0148afd0256273c64d81811ae2032c6908237041a02346bc81050a3208f41bd8d851b1a0bd41e38f2f1c9a3c6c56689290786124c5808daf01121c4442f82bf0836119c7ab80b50282036425282610bba178418b8b15027e181425b8ec9133a129c2e486391d2504ae581810515fa2c240148aff160e2c1417785ff16021c4423b8077139e04a433e857f03e6099c02784c9025a0b4429b411b9e360a542868b071d4e089c154865b04dd041657e8b0900520f4c58040f98006094204ec711139e26845668929058e0afc1be809f0282124c277880d101e0a9435e86990af2027206dc281048d034e2f6869081a32c141cc85ff05d213440a9407b960e17fc0b482e70342157c581858f06f207340e3832b01e601ec31f40c1960611dc2c786c5020a0ff41fd81e50b2102d6350885f0b7a0c6407c409d8bba1d0c1ad81ca811f201c43b81ae80ef2c142ff808f082a0e641ec402980522c22037c85f083100ce6b88cb1021635e46c6828908cd00a657f8b0315f6015c6588e4d160e326c0c08d71011a032c0378d850a720bd405a8f57139e11fc0148b0315f611fc4e78aff00de0b0c02b8b07159a00cc582892909de027c03b8169070e027400d8375076a0c242cb805280ef2c0457e885f139e2c1c5668033160a24a42778b0315f611fc57f82c300ae01dc0f1812f070e062c0e5816101e20c6434b85ab07fd01de581806f15fe2bec02b847f159a273c03b801b06ea0ed4184859700a501de0378b0315fe2bec02b847f058604da014c02f092e02ac6d780d30a7608f41bd80c11606125c0c58afb08fe015c13d8147005e0b0c0948029003201dc251840902fa046a014cafb058615fc581847f00ae09ec0558497139e04dc1da826706ca00a409882ff099216542c1819307fe14dc25f80d106890306691810b1af2363423385e10436036c111836305ca0a7c17f8017052e085c192837501823a2c18b814b1d26115206dcafd0ae605a45818afb08fe015c13d82c30642051c4e7857f00720064327812b070e0c6c25186190bf60614081833e80732bf40a38b03076a10c401c40d18c16198a04ecb070ae605a4581847f0586015c05c81f9050605dc19684410886036c12381b905660a4451081db013a0a5c2ca85ee8183273c1f140b9960e054c05c861e813f088c1be405383b60fec2d04033959a2c0c57d847f139e2bfc03782c3160e0bbc2ff845901a200cc04f81690ae60fdc0cb84210a420d2422d805b0e020dcc0608223043a0d8c344838d015e0f7c02983b502ee09d2060cb0702d217fc22d8afb08fe0b0c02b8247070e09640a982b3036614bc32a85950181027e22c8acd16062bec23f89cf15fa027c11181290d120bca04fc45916062bec23f8aff0586015c58381ad03c6027c1a0808f01a604640b0807702c506b65838aff16062bec02b89cf08fe00cc096806f058604da0b1c26d03a104b65818375090e19ba094c223062900ce57d806f08b22c1c2ff82ef159a2c0c23f80b51602273c7ab8c9b030235c406585391b0a2bfc6588e4d1e36023469b84531af2363428c823d06f604a40b482010ae6065c2e0803302ca116c69184b11b5e075412d85e104360b6472081631d9204b41b180af042e0f8a096c20102d234dc2ff8afb05860bd4581805719623cbc7268d71070e0da405c81f509c60d5c294852f1d2a0acc0964129939e2bf4149885f0d4229742de80610cc20c4c46988c7054e04a434440b99606099c0a980b9075504de219857f02a502d657f8b0315f6015c583858f02aa02d423f85c10ade047a05acaff160e0554581858f0aba2bec161805715fa11fc58080b505a2001c1ba8b0505de17fc22c80d100a6054c0b381370181014e582805307420f5a0d3c24b0775030618f8b0681072c140608b068067273c52e85bd148e0c4c4638083006504de57d847f0586015c58385510a860dc40d382871609020e152818b062901be57d8b03159e2c0440389cf00de1c5c38a818b026e1a2424183ee80df2bfc57d83eb1602273c583857316060f1c403820102d22b3c02b8e4d193606046b880cb088e1a245828e8b032e120c04181a116ba36bc18a8f5706ba071469b8d23035a00f42588d79041a070c2d9806f09ea14042f0821b02960ea418b8e9308a9020e57f8afb0586)) (q (ReplayFast.packedGroup 6 0xec4042843b00f9002e58183c71c9a326c0c08d71019636bc57f8029161202e40e18501041a14ec00e89cf1602005420282f51af236146c684670bc2181400184770e222c1c00580630bfe17d42fd8e89029601e47ab804d044604a427585251d920ecc01b838b06c60cbc1db83a2809b2c1c57f8b09003a000c00a8b03139e2c04202800b00c617d42fd80791eae0f1c7268c9b030235c40658daf0172070c280820d0a760bd46bc8d851b1a119c2f086050bfe3a240a5808115fe2c1c00580291612007400180151606273c580840500c617d42fd8079009a348c0a386d901263d5c1e38e4d193606046b880cb1b5e02e40e18501041a14ec17a8d791b0a363423385e10c0a3a7c2ff8e8902960a5438882011e3626842d48d3702e212c42db825b04720b647208ec906a90206764838a80f7217c1a381ca80f3051c58184770ae605a42c781a10112044c08381cf0a4a17bc291803705a20eac05181d303ae0bfc1f0406380162bfc001814716062c2400e89cf160200542028327078e393464d81811ae2032c6d780290172070c280820d0a760bd46bc8d851b1a119c2f0860508ee1c441008b0702d23c6c12b824f0446087c10e832500c62c1c0d08089008d018e7ab81291a46176c292803703d60d8c05880af07960eac3428e89065e1b0c71b831704b638fc0fe85670491011e20585da80172bfc001814716062c2400e89cf160200542028327078e393464d81811ae2032c6d780b903861404106853b05ea35e46c28d8d08ce17843028b0705660aac02385ff045e3a240a5800b1eae018c023822f15fe000c0a38b03161200744e78b01002a101419382b505660aac005804d1a463d5c1e38e4d193606046b880cb1b5e00a405c81c30a02083429d82f51af236146c684670bc2181474f8b070bfe3a240a582950e22080478d89a10c1a34dc0b884b10b6e096c11c82d91c823b241aa40639d920e2a005cb070bfe3a242fa8daf15fe2c0c584801d139e2c0400a840505ea35c401480b91af236146c68467000611dc74f8201078e17f47978e4d1e36326c2c780890226348c2f782d107560aec02c805505fe32bc36180f304b602a416c85911d26187419283e71d4e13bc4068eb30c063b2419486531a6e38dc0054047856a00a45808711008e088c2064047808e3d5c00e82b515fe000c0a38b031612273c5808015080a0c9c1e38e4d193606046b880cb1b5e00a405c81c30a02083429d82f51af236146c684670bc218143888b070ae605a4031871113421a4446a88df1481018e06c806306823a24764838a80c72c244e78b01080a054c2bf8111093501367ab8b03078e393464d81811ae2032c6d78aff00522c2405c81c30a02083429d801d139e2c0400a840505ea35e46c28d8d08ce17843028003028e1c44583857302d202d433e80d90afe054c76483411d120e2a023cb0100521c44103801d04562c0c57f858f1612273c5808015080a044c014808905560acc15a8147064e11dc3888b070ae605a41298093009a094c049858f0226068415582b3056a11dc16b86f90eee12bc0e482f903fe028c1c18046809b013405180810b2203cc30580550bde0b42026cf1b16060f1c7268c9b030235c40658daf15fe00a458480b903861404106853b003a273c5808015080a0bd46bc8d851b1a119c2f08605000638dc25a83171c7e130c11c8e9f00ca3a247498ea70112348c0d0858f028e1c4458381530a4604040bb836f03ee3b243b886c3051d011e2c8860b0b3d005657f8003028e2c0c23b83c71c9a326c0c08d71019636bc0148b090172070c280820d0a763a7c6bc8b010e222c1c00e8573040205a47978f1b160a3a2c17785ff032e116416f839905aa116c03b81bf0c12059400a80d108221414291841300f2103c11d8529004236146c68467029616dc11c85130046095c0948d2300f6073c0e28f570b8a061c05782411a6e0eac05684b1065e137412d83171e9e159c2f186d080470acc116855708d10086580880710ee06ba001cd7115fe00a458480b91af236bc5808b03003a273c583857302d20f1c7978e4d1e36326c0c0808d0196008c49483c3080a361429c82f50a7608f41bd802100063b240478f57013a38dc33784210792363435f8e89042611ac233860509ee107418b82db008d008600e8aff1612273c5808023160e05a4566892909de0e3411180db0ae600a40698b03078e39346d78c9b030235c40658aff161200744e78b010046101429c853b160e05a40148711159a0e3449484ef0ae6088c06d82b300420c9c02d8e370d7e0ef40418e8909ee3b24046823d06f6181415f804d01260bd46c28aab02820f0c1008105160611dc58381690b1e068404481550456044c060805501e607ac0408063088a0404226854f066504167ab810516021c4413084a50bba122c58a41059a4608dc6bc8d8d08ce0c5c749839304b634dc25840d384ae0c9c175802108b6117c04e87008173326c0c08d3706cd023e0448224810705a422c894f01a6148202dc2231342049c3484021960e0bac010845a80472c24566802916021c446d78b03003a273c583857302d20f1c7268c9b030235c404680cb160a3a2c0cb845902ca023c6c285390a7608f41bd82d5004638dc176805b0d7e3d5c27b808316062bfc014801d16021c440478b0508b2) (q (ReplayFast.packedGroup 6 0x12e201cca750072170425584ad0a9e113a01cca3f119623241528325097e07ac037402d95fe000c5808013002a008c4ea840480472bec2e089d5160a0e9453a8a3f1196232415284d3066d00560098aff16022bec0cb8b05002a017c223401595f6000c5808013002a11ec57f85c1160e15cc0b4805d05f607ac011802d15fe2bec0098b07032e2c1400a89cf00ba170417d80231b5e348c05582c31d12007471b8325044615fc0238ec90072392c14f811e805b00b42b0802b037609f2016cafb01560b0c1398177016e2c1c06b815306c601a417281dd03a6121411781cc80572bec05582c308f60954016818b01d5008e57f801300062c040cb8b05002a017457d85c105f607ac05582c314ea273c23d8b070ae605a4078806f044620342bf833d008e292c1df848501da151c3ea802315f60b0c23d818b0e2e00ac30181350bb1008e01880430226068442f8afb01560b0c4e7847b0442072c02585d90c3a106c301827900b207bc0ba811903f6008c171406f95f602ac1618325062a02dc139818b02ee00ac232405d80262c040cb8b05088d005657f8afb002a017c009819716022c142234045869e13f200ac013032e2c144948aff15f6000c58085c1160e15cc0b48acd139e093410784ef030a121413482e505d614d41b1815b07fe053c1618015139e101200ac0a70355004e5808aff15f6004c02f8afd00de062c22383371609004e6d78d2115fa2c0457d801d1c6e000c57f801313aa011476480f100622034269805d16022bf4022801313aa000c0788031093a232457d880d09a6232c00a83371609017619b8b051d12101402e4045960e004c57f8afb095a12ac1ff80110a9e1302009cdaf1a422bf45808afb003a38dc0018aff160e01c457f8b011b5e348457e801d1c6e004c0398b051d12001c72580451d9200e2038c9cf1d9203c424e85410062232c464880d09a601c45838acd002a063c1be8b0508b20862038c337160a3a24150805d8072125c72540399d3e326c57f80031b0a00cc71f8e5500723a4c7538f1b030235c40658237041a14ec04684f9092a0b5425a86bf098608e417a8f2f19622bec583865b0da204e428d824504ca0a3c366810900a703d40ca84cb01363c8c2e88f37018a0c34120869b015a109c0d34045939e201c567838c807332c4274834308da0174122807080272bfc5668b0115fa000c00e8039008a273c53a8929013e083c0c28b0702aa2bec161855d01560044029857f0ab607ac023823f05ba004a039cb070aba1164039404795f611ec17282eb07fe02641e04045959a201c1c689d713b203f201ccb070aba2c1422c807280470a44298852b0849007600e800316022bfc01c88c10932008c08a83f9160e230453a89cf04120a94160827d0e2226842b9816902aa0e3456280750e222684583857302d2057c371893106b20114240874b0b02011a03ac15100c615e4525886509fe23642ee89af09121adc4a5893b082d008e4608b070ae605a458285ff05de116c13e8b010e2208242b9816909ce2c1417785ff04fe18240f9840f08260a3429480210045016e58282ef06ed00e657e820900050076001801d1182126200ecaff15f601ec2e08b01074a0074223805e803b2bfc57d807b0b820e940d08b070ae605a4580800307f201f4273801d13aa12ac25683e9080a0ffc0af8363014a00e457f8afb00f6170400e89d5074a2c04583807d07d2057c0d0857302d2139c00183f912522b3400a84ef071a1c5c02d8285064e0bac0f680b2807311ec0f583cf08c60164192880d054a177c33d401d95fe01ec0d08b070ae605a403e84e700062bec2e083a5160229d44e7807508f60b0c04082fb015607ac04185490c6a007457d85c105f607ac055847b07f2088c152857f08c60ca402c811703de0ffc11982e50d5e028200ec325007209cc0c5801c80732bec0558169064a124407580b704e609ac29f803902a5020e26782e5066a1142040c3a5080901d64e78b0712522b340a1824d042213bc0c285bf045614cc0f6839d0a6a0d8c161816f02ae06ac07b807480fb0824001407b8006082457e4079901e24dc21540719ae2361417a80e90d99018e4068490809f3a9c188403d82d207e4169401d823a007201cc1d300d100a6139801d82ee143a00ac2a506d9000e5848aff1606000c5838029002a2c0c23b8b0715fe000c0148b03160200e400d87110ae605a401e8223043e018c00e8b03160e0d440278acd031d018e581859306d60a64180866a807b2bfc0018029160e00e401e8179027a060c0264015860600541b1817f060d013e5818593160e0d8426d80550b4a1212026c61b0ad500f600c8b0080730cc457d402995fe2c0c001859315fa2c04198847715f611bc38884290252044430d818c803b0a6c12e401b833a03ea00cc87706bd0056581859300aa06c2005cb070aba02f2001ce4d16062bfc78d8b07193606046b880cb1e5e00a41e38b09003a15cc4e78b011b5e1c4405c8d79000608340e1853b0a0211dc00a84051b0a0bd46c684670bc2181400580190036013c1ba803d00e2023c264877700f6149401c82ab043e2c0c20f85830b2a3d5c01e837500e21ddc584804f0992006c00c89cf08ee3a7c3888573056a0acc0e5814d069a0d1c2828e370cde0f2418b830b007238fc744846b046a) (ReplayFast.packedGroup 6 0x2e42b081071a4635e46c684671c7e001401e8e4b0dc213a41dc825b0d861704011403d804a0bd46d78d851ae22bfc05c8d791b1a119c01582011936127c12d8d370961001601282f5004236bc6c28d7115fe003405c8d791b1a119c64d8181019614e429d801d1c6e38fc2598f1b0006004c764800500560194744808d09f2125416a84b50a1a2c045838573002a348c74f81690aa6041c31a80271e5e17f4261865b0da2146c01e800315fe00940158b01001a004c764801d1c6e0bd40108daf1b0a35c405c8d791b1a119c71f80051936060406585390a7612cc261865b1e360194744808d09f2125416a84b50a1a2c1c2b980150aa6158474f8e931d4e0c440848d2302d2041c2a4854f0c6a009c0aa82010b82008c725804304b634dc258403d995e166404d84cb1e46174479b80c5061a09041cd80ad029a069a011c1eb08f60b0c02b83a306c602642bf810304c5008657f802500562c040068b070ae608040b4800300263b2400e8e37193606046b8808d019614e427c82f51b0a3cbc78d8daf017214ec6bc84951b1a119c71f84b3041600cc691802115fe000c0068013005600945808b070066348c00e8e37193606046b8808d019614e427c8daf0a76125417a8d85017235e46c684671c7e12cc10582011d923c6c0aa81a1044a019474480051d3e12d4286803d07e21b0c12d802307720d0c08484c31d26011a011cb0715fe00940158b011b5e08046b88003001a004c0198d231936055400e81a1007a0fc4361825b1e363b240c080cb0a7214ec71b808d09f2125417a8d85017235e46c684671c7e12cc1058005096a14340328e89044a013c78d8003001a004c7648c9b030235c406580250a722c1c57f802b160236bc29d801d1c6e023427c849505ea361405c8d791b1a119c71f84b30416001425a850d1d3e0194744803302d215cc0d08107044a009c0aa8d230402273c797858f08ee123425581a30d86096c1dc834309863a4c32d8ea70622014c1118363043e0c9401b830f00aa102c25781010cb207fc0e082b308460e4420184390045014e3b8810f021a32bc583848d0066348c6d782c10ae63b246c285fd1c6e326c2cc8f1b0da2146c3888b070136069479181110ba23cdc09d830d135e3d0c7a285b9073613142988a3109fe08540e5404f9c96127c02140219eae34dc258825b07720d0c03580451d3e12d4043844b02363a247a28e950cda0084025ce4b01f101164e78acd125201e402240478cb6013a021ce9f1e5e3c6c58384c31d26196c75386d10622146c029403d8ae60b9425580430aa9008e1a9856c800b326c0c08d710196009429c8daf0a760bd46c28aff001a02e46bc8d8d08ce007471b802b00ca3a240c881a1004e000c0098b010066348c04684f9092a38fc259820b0e22080458381691d9229d44e78f2f0bfa3c6c4d988af159a24a41e18211028609340ae837d00f213bc04f8507030a0014406833d0a1a008c1598121195e1b0c23b806d04b60ee41a18e9307e6196c36884491e6e3c8c3298599099900ce3888a75139e0c7442f8319062a00b40788429054a001c19e88ab14961bdc3ea81ca805b273c18c80f10061005642f82c10e220c7453a89cf000e0052015c00d00062bf418e8a75139e2c04388802b139e2bf4580885f160e000c2a0800d05821c4418e8a750026007457f8007002900ae51f88c9054a0c5200ac319062a03c425284290c060054152833d028222ac09986f705c224840da40278b1a044a012c46f0019008658385ff05de116422d85350bfe144414840158c06031c0a84013803a38dc64d81811ae2023406580210a7213e417a8d850006004c7458f2f15fe00946d780b90a7635e424a8d8d05aa119c0c88015160e2c141778077139e3d5c2ff8f1b0cde0a2c0f9816708b607b47648400802b2c145838399139e150400a4021801a2c043888020804b2c1c4e78540802b2c1422c8b0705de17fc1384013960a2c1c02d801d15fe157433780c300260fa40138025160e016c1f481a90aba2c1422c82ef0bfe07cc0b3817708b6025c0f885450539004e0398b04801b2bfc57d800d00be003400a801316020bf458289d50809008e583803d058608940d582eb0a6602ca006c02315fe004c57d85c1002a2c1c2b981691602000c006802d00562bec2e084ab095a153c1ff84c0805700cc01c842f005500e605582c308f6275401c89d502d612fc192880f09f900e60f58039064a203440784fc807301fc1658684806727544948acd00f20112016c9d5080900365838aff15f6005400985c1003a38dc64d81811ae2023406580231a4608dc10684f91e5e27540018f1b160a3a2c1d285ff05de3d5c13f80771b5e14ec24a82d500663a2c00e8e37193606046b8808d0196008c6918237041a13e457f8b07002605a458285ff1b5e14ec24a82d500062bec2e083a514ea15cc177845b002a3d5c16f8b011e5e27541008cb11e362b3c1ee839d1a6e0ebc00683851c7e06441dc83430a0e3a4c1f98239005a3a7c75385e50da20e047918ec90d6500ce6c282c3015600cc0c88047159a083c1f68038808f3b24145840080730614139402d959e076403c84fc804700b457f8afb00062c040098015004617044ea8b0708f600e457d8b0713aa24a44578acd08f229d42d083f500f2011425584ad0a9e)))) (q (q (ReplayFast.packedGroup 5 0xc9c01585a3004e00e407780e3000500ae001803b064e0f1c71b8e9f05ea35c4015814f060e005c01f8f2f014634840ef810b02ce189c2d68207004e119c1278aab01220b2401b40398222035c57f40379d120042019c003168a062c002842d088e273c21584ef0446203c406862709fa0f44581803b005a077c03383270146217c15b82ad0676039432381110ada1864081402d960600941e281e8800b000c57d80c915f6111c4e78003005a28fc01988cb11920a941c6861d159a2bfc16184bf000900ce581849715fd00b60018a751606079c57f40299612273c0db838c8033056435880ff00320622002cafb000a03240558125005100ae10e8322804f088c1cb40258bae297409140239c6e0f1c05d8500801f0f1c0074021876618aa00fc42702da0bda00cc0410ce9005674484368023052c2e58011086a3a9c15485e50031000e0018b01161200543fe89cf159a066c5828459160e1a1c34482ef07be217415c83e508990056580809515fd004e00982cf1e5e136415780148033194c12f80138ae2146c0098241015a191400c401580260054118401d803e05dc101401b95fe12a422940199ea2081200acf4f0409004e7ab818680230b5414a400f8c0a1412006c1411611002e0318b00800b003c0084003961200340058aff000a2c1c0018afd1d92326c0c08d71011a007471b8daf0b9e032c05c820d0a76125417e8e8905aa15cc1008d231af22c0438885fd1e360c0c17a81830c36004c00c8b008027361402f8d8d0d86119c12d801504460d8c10f819f006e004c07080a30ac609ca00acafd05fa3a2471b8e3f07720d0c749805f195e361430d8183030235c40468daf0b9e125416a8b071e36013400980a904ee00547ab8afd05fa3a2471b8191160e0bd40c08d71011a36bc2e7849505aa348c1578f1b0b320b3200acb0715fa15cc2508225017d004e57e8179071238dc71f83b906863a4c0c8801b060615cc15785c5029e158401b81530202090c7258f57032a0b32001c01d15fe0034583800300162c043888315101e05242a0802d0029002e5828b0700060074006800505fa2bf4177807700162c04388802c80172c1c177855d0cde002a002caff004a00ac580800d160e080400180131d92007471b8c9b030235c404680cb0a7213e417a8d851e5e3c6c0028f57008a3a7c6d780b9006614ec6bc8d231a6e12546c684b108ce096c71f83b90966082c1a184b500d6143408d83551d2a3a240f08197080217047a280390562012a002c02115fe00940158b01160e15cc100816905ea3614009800d003a38dc0018d711936055401386350a9e15242a980151b5e) (ReplayFast.packedGroup 4 0x393471b803b078e17a41e6802308c200b41d98e89001e32bc25480cb0a7214ec57f8d37003616b423380130442044401c857f02f60fd400f8f2f1d3e0042009c2b50d2a1b641bf8173011617ec2fa84ef02a60c6c15e82c501ba155a007c02f15fd002e002885f080d00260c589cf001624c400483190061002600589310006033c5a2818b000a10b44e78b03005600ec0168327001e002443d8a73035e0cec077834b04460dfc04580df01aa17ec5ab85f503be15b457f84d70039003e5818003019e002c498802b078e36bc002842d088e35c40648caf0952032c29c853b1c9a38dc35f82f51b0a009c2d684670b960e5401d81bd047a0dec4948e9f179a3b240c584a5139e0984019800f0b6e004c005818b15120c52009c65b071a097c1118013002e0054329401380263c6a019ceb5071e0c1416489390d2a0f6a013cd370035005e2ff82ef0a7a1172005c0f1139e062c01b8033159a187400180cd019e062c002842d139e00ac013849d073e150446588c900620094151816b0016168c0a782e5002e0354051814502ce077a01bcb03063200c2015c9cf07a201840b581eb0451009e002842d088e35c400180c9195e12a406585391b0a0bd40de8daf0a7608f41bd8e4d139e00cc5668acb0c3a03340678ec903161294130803b005a)) (q (ReplayFast.packedGroup 3 0x217c203400b867a0062003c00715fd00261048061087d0006002800104122c0c0038afe80032bfc00280071606055400184610aba003418a8009001600140038b03001a0c54407880d067a000c2ae800908c2062400c80008017002c57d400d800a0554001800d0e222bea006c46100a2002e0f585848013056401a82a5018e039a002c9cf0006001421680090016273c0018ac5001a0e341d98931101a13f42f48b028017002c43d8acb058229cc014838d16060f8c5238221044600ec01282b508c20dfc01084ee80173b240048447000a10b417a8d71139e09846c28daf0006002c111880f036e203427e83d11606) (q (ReplayFast.packedGroup 1 0x1658383d5000500065848b070006001400083b3126224bc004804915f6001c5818aff00162034006400b88c219cc0058150801b0004001804915f6) (ReplayFast.packedGroup 0 0x5808aff000a000c0008601160d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000890040000000000440020000000000400000880240004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000890040000000000440020000000000400000880240004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000890040000000000440020000000000400000880240004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 87, 91, 114, 157, 170, 174, 218, 228, 231, 235, 250] 0x4000890040000000000440020000000000400000880240004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j10.mp hpred)
