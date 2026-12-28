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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe021cec85f0e221cf21cbcb81088d0e564e78a48870706b43ec4381926a07a20fac1f515fd0dfe488891316290a3e6cc828f1b350df61cc844c86f7228455689fa86f32c0c1b48b7706c90da61b48b0286c7201c584435f845618ba1aec2cf16110d6657e885f15fa1a8452e87d886af2bfc0c1858904e10d560bb827c86a71054208820e86a307bc57f434f920a2f04484433f959a2c22093c125024e083a19ec90716050cee1d283a103c90ce61b78375041d0cd67e08fd084ff09fc6fe433384fe37ea198c27f1bf10cbe13f8df6865309fc6fa4235846a344a193c2351a210c8611a8d0e863b08d4686431b846a342a11ec23d1a090c6611e8d02862f08f46804315847a33fa189c23d19f9090e1218ce68623090c672430f8486338a186c24319c10c2e1218cde8613002c66b430584c23202179c26118fd0b6e1308c7c85b3098463d42d7831a317a125c24b189d0b561258c4c849b09346204267849a30fa11fcc3104ce08fc61142d184ce307a167cacd059b22bc50b42cb95f602ac2418116858f24cc23d84448583116422342bf8762079215dcb030b0e0aa61838360853f1df43bf8b148237046c57d42979c1e3844149c8b106122c0a13fcdf1000237ca138c1eb15fd09be57d8117005a0472132ca7515fe015c581425b93b627740f4405f8686017c1a542498736104417b8408848f315c62c80938dde024c582424399b6086c66e423d99f233ec0c2c18515fd08ee6748b5519d508d668382251a1108c638c8b008217331c6628b4d1935041665781051961002e0058cc1195e32c40c7800b048a0984660810b18e23204649800b04c20634660810b1986329c6548c9b191e31fc1378c6e831f32145a58c86821732c46578c67167e31a2005c27102160984641824518ea096c632824b18aa063c11a823b047a090c118800b1f9e3f345f2400b80162fca118c2311801090e1238c0a847b090c60c423b847a30a211ac2351871063e1248c4682170984122818d0496093464b8c99190a321c6408c7118e6319c6348c61189e3104085823f047630846118c1d1822063c607410b986230ac616810b04c909c61308245031a32ac6568c9b04d6324c6408c7304df317c62b8b3718b109ae64d8c85168e321a133c267181a084c607426784763042132c75515f5098663b822118f109160c6825b18c506361308265048a08fc11d8c33186a30b46108c23183a30440c68c0e84cb093462142618496314212dc25b049a0924622425b8496314a126cc3b000630f2125cc49042a312a124c235048a30da11ac23d046a309a11ec243047a305a121c24704863022123c24704923f347e58be28493002c5f8424784622ffa122c235047e309211ac23d046a305211ec243047a301a121c243048a3f2c7e48be0848b002c5f7424384622ff211fc2350476304a11ac23d046a301211ec23d047e3f247e38bde847f002c5f6423d84622fea11dc235180608ec11e8fc51f862f6a11ec00b17d108ee1188bf6846b08d411d8fc71f8a2f7211dc00b17d508d65fc823195ee2fd2005caf317cd00260048b9b001508be0048b99001508ae0048b97001508a60048b950015089e0048b890015001e0048b6d001500160028b25000d08960028b23000d08860028b21000d000e0028b1f000d00060008b1d0005086e0008b1b000508560008b190005084e0008b170005084657c8af51621083e57b8af3161d07a657a8af9161907965798af71615076e0058af10011074e0058aef001107060058aed001106f64598006836f1f1400341b58f86001a0d9c7c1000d06be3df8006835b1e4400141ab8e12001a0ccc707000d065e3808006832b1b6c00141938d1e000a0c8c68d0005063e3458002831b1a24001418b800e1a1c0024189800e1a140024187800e1a0c002417f800e1a040024175800e19fc0024171800e19f4002416f800619ec000416d800619e4000415f800619dc0004157800619cc0004153800619c40004151801219b4005414f8012199c005414d80121994005414b8cc200220a4c65f0011051e32e8008828b196c00441438cb200220a0c655001104e6325800882671924004412d8c5a0022095c62b001104a631380088243188400441158b4a0022088c5a30011043e2498008821b123c0044107863a001207dc31b000903de18c800481eb0c5400240f186260012077c311000903b6187800481d70c3400240d98616001206bc2db0001035616b8000818b0b5400040c1859a002205fc199000902f60cb80048177065400240b9831e001205bc18d000902d60c580048167062400240b1830e0012057c1530001029e0a78000813b053400040978296000204ac0c10009023605f8004810702f4002407b8176001203cc0b9000901de05b800480eb02d4002407381660012037c0b1000901b6057800480d701e4000406980ee0002033c07500010196037800480c701b4002406180d6001202fc069000901760338004808f018c002404580c20012016c05f000900ae02e8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf6458243db87b62c121efc3df1609127e113849e87bb0f7458245d3842a01f22e8c213005d07c60f88afe8b5308940cd4229845216a20f6c1ed15fd073e0e78afc8b9f072457e4071800601c20e2c1c515f917360e58afc839b073457e45cb84361e5a169c00705a517263ec8afc8b8f08bc572436b86d62c0a1b0c3611605171654d8b088b872a7c58445c180122baa2dfca97161116f64278b008b772a8458445b9953a2c222dbca991611046608c8afa822f045c57d45b58ece2bea2d9c76b15f5166e3b28afa861f212c58042db908e2c02126c0090cc5063e53384c513f5032e18780cb199e042c6628cc719a21ddc6588cb5193e09346428231190d032e2cd82db196232bc0c782db195e166c065824d1942322416c8503048e0b54133852b05a2306c5958c1c831f326c64f818f0499032e64280cb190d10f6759843d1d6916c64248b0088cb2c0442f8464838f071c57e45af96122b3c40384d48b5b034c06881e48b57217437687408b4f2bfc0d3817d04e10ede35083b68b4b2bfc0bb81f903e9168e57d82c300a2045a1f0c39906a60f822d0c4ad03c9047608e8afa86cb2c0c1b0836505f2018c107459f948e2f1c51f452b8a5630ba16dc2db197114362868f948b3b14347c9459b85b632ea123c24718b5140e2818c6a8b3329c452344a3850a0a0c10782eb09460d2a2c8c0ab058609ca2c0c25516ae09622b8cf6f14ee3dc22b5ce6106ee398a2adcd991066366a2a8ceb312fe3ad22a2c26f041d150e1a180f1068914e66eb82431ba914de6d38da91b32366c6c68b6b1b0914d673089171cc514ce4c88b148a6311145a2844e86cf0d2c59483468613186c051827280b3016435a8afa85e7295c23142d7960a0d4c164cb05073211641ef41f383e62bfa026cb0308fe0132135c97b12ee2c52130c28104f509162c781a10aa9090e580824305922bfa121c87d15f508f60b58484847710bc4bf8b04846b0d9c581418d84261a4a0b5c16b0f5a2bf207fc413081e2c4a005c23b0a6208d411e824b19ee090c17982d700160634122826119ae331466c8c8504d603fc6438cc70e3e316207fcc5f18e60c246438c85198e33146338c6901fe1d2457d4309990231bc63f8c95194e041465e42d785ae323c184810b19450bce184810b05e6329c65f800b19b114c668a8d1e847734cc69885311a4208ec6914531849633cc18c83270623345468e424b862214c416d8cbf04960bcc654453199aa0b6c65c8caf1962334c6638b4f19890b6e1258ca5194609ac126c23f1915092e11f82d7192108fe16d85310a66092c126852b047d14ce1238c5c8a63140c636452b8a6214ac57d8c2b0d6a30b2298cb0315fe30b402d8c2a8a5730ac02c8c2c8a4f378c0038de48a4338740028e1e8a27144c57d8eef09123bb2289ceed07763bba288c5111eca29ac7b3451195fa3d942bc8f668a1b3e442628f8e8a173ec41178fb2860b3ee40048fba85e70b5c64a83050a06091463842d785e6142c12382d68a17140c637450595fe07f402583508a07319c0568c688a033314663878b0f0a08420f7ce5b1cde39c47308e631caa2dec72541eb960a0e6c17183de81672bfc0f580b303dd13ee1088221041d13d625582e709dd13c617f82dc89db000427644eb9606240448586af09d6084448d8b1489d7246427544ed85ca0b72231ca471792290220bc46308b2105c3a044eb923e0842274c70f0d2e1a4a273c9ff177a2802272c3930712083a271c57900bd137630d84dd09c302d426fc0a3041d13760bd849289b73acc75a83e3132e2c1226acb09152e2f3454f42bf875a0afa1bcc06d00e6094a026cb030672083c026837889a72c2456689cf152d133620080ed080d132e4e389c903d1131e3ed8afc898b2ac4584419795f61d940cb84c38ee20842251c28105060a1c107838509462c4a260c21d043e079225fcaad137e2a8225ec863056a2bf225dc0eb041d12e62ab8561162512ce59c825689632bf40d08afd02c607e40e644af8506058c12c44a98bee0a1c12a44a38aae0e1c1a5449d843e01f224dc283043a056412c44999192232c0f4405980b22bfa24bc51d0a3e083a0cbcafb0eca065c3b0449592aa2c12249c28304f502d61398279016a1246142820e891f1e1c3c48b14891b28ac5138a25145208443c087831629122e7a18a2d1e89121e4c98999042112161298b3504ad0a666cc82991b3512063c6878f162911d6371873c88db2bfc58183bf0b1e0eac1b081eb01d6119e059820e88cb2c04406884888a73e5c30e8f9888a32c0443b88071099112e42f8848887b262c4c28210887323144ed8a40886f17fc1eb443596b207c21caca75072910ce4e989d103d1105e3748b0487ff0d9458143fd9a9e35921fccd990512366a1fbc7730eea0ee208fc11f15f50fbe50d8bc1143d0fb63d0879687cb3de41148f7a87c73acc20b8eb487a73d0c7a28a33146a08421e6c44916fe11121e5ce851d350f0677d82271df90ef67cd83bc877f2c0c2c78364845708ac7d243bd84563e8a1d7c3af16090eee4dc848516050ee65658ac516290ede42f87110e7d0ed6565887b15d506ce57e87db03661f620dbcafd036e06d43eb43af87b62dcc1ee43ab95fe163c1a843a99e8614847a2422b9f3e08ac7d0439594ba23041ca43a3901e20340f44381926e) (ReplayFast.packedGroup 6 0xbb420883de8d9b2bf42a186750b9d1b2e34d83a28d8b2bf42b281690d8a06940e346c595fa15940b482e50d8a071a34cc69903191b2625e85e28d8f0a0c0bb86928d8b068c0f246c3891a1ab434e856083571f243e689fa833306640d585ec8d371a6c0c646c1894e12940f246bf83ca130435e40858762033404246bd82b606742ea46bb868a2dc41a446b9850a028c13b46b78dd21dbc3a04209840608241a946b583ca13040aa46ad945228ac10846ab8342112c57e46a98486178a353cafd03fa1a9601e81c88d2b2ce41ee469384f62d0413e443595fe10d41a84691898a16da347ca5714951a3606786688b4312ac2d0468b857a0b14589468990e6215c2f7468785c61772019c033019e067c2e8468582ca0732341c0370ce11a0617385dc8cff090c16d467d83f207f41a9467b82fa175233ccafd0ae605a433bc1c516ba071a33ac1f903fa083a339c09107ad19c61778573068502160548085097d19be57e803d03fa1732336cafd0562056c0e3466b96122ab44e285b68cd300d40d485d08ccf272c4e681e88ccb272c45485e88c673b0476183e31d4e3a24749462f9e3e3ce2197cf0f1dc60cba315ceb91d99189e7478ea88c4b3a3c75146239cce39f2310c2971ca1187e71d8e508a4338ec72b42d585aa1482293c5270a41185e6cf8db48c2b367c6dd461387263622308cd751b11183e6ba8d8e86370c6c6b2405380a63502306cd271a8118260298d3a8c0f349c69d45138a26181c3138f108a27144c79046078c0e0cbc3128ee48c0f14e43118ece8a7314ac3108eba8a57144430f8ea48a23144430b8e908a230ca430a8e7e86530c543098e68862b0a5c29c8e52852f0a5c16a83150652381a14bc2971c790b5628582d50c223732285c5030c1e36da281c4fb0c1a368227dc3930c12362a1c9c3930c0e35da1c9c31b0a56359a18dc30b0a223542185c053063634f2029c313061634a2017c21300a600ba1c4c393123a24941c484fa87db086c4e6880d07d908fe11f863284cf08fc65a82670a163332189c23f0626140c65b450d8c5614321f2c3e50c5d198e315862e8cc33cfc7aa465f9e823d4a32ecf3f1ea5196e78b8f2c8cb33c5c79546579db20cca32aceb11d8d194e7578ec68ca33ac4762464f9d5e3b12326ce851d39192e72e8e728c93397c73946479cbe39d2322c3211c8d09fe6e0827e8c87370c13f46419b2e36aa31fcd951b5518f66cb8dac8c7335b46c0400b8016357231bc00b1ab518ce65a8312847f18cc11f8c8c8c67322465043059f520c12193cfa706090c667d48fac86233e9c7d640cb81963512168c0cb1a85002e065800b1a8d092e1688d2a819718cc18883270632032c1258cf48c670b44697463185a234b2182cfab060908ae7ce822a8a1b3e34286462f9f1614322cecf890b3918b67c3859c87cb3d8c1f2462b9ec20f9225dcf5f097518a67ae84ba89133d6424445138c4e3c32199ceeb06650cc6774833087833b9c1e085131de90f061e08f028c4f18943138ee10a263bc2313c3c11dfd189676586239d6e1886750861f9d1a185e73d86159cca184e7278539852e38e2190ce0d06410c76705831c862f382418b45219c0a0c5214bc3290a72148470182971c2514862908e208a7338ac716427f9ba609fa186cdd106190b666e782d88a4f372c16a43298c220ca42938dc90a723762293c5271bcd18466d9860f9b3a18366c386099ae6181e6b1852b9a9a144669c831b86163492189cccb04cd0c2e285851106360c4c6768cc90615144668a8d168a1732cc281cc891939091e60e8246866b306c1234305866a0c142858fb6860b0c147df4335866a140c2858fb48a070c147de43e587ca3ddc2888f6c87cb0f947c044bb89763dd42888f6a89770f947bf448989123dcc2888f6889130f947be43338666144c77c433387823c1a198c3310a263bda198c3c11e090cbe19785131de50cbe1e08f0086430c8419782971c350cbe2908e28864338ac71a431d863a0c8414b8e1886431484713431d9c5638ca18bc317063a0a5c70b431d8a42389218bce2b1c610c5618a8317052e385218bc5211c450c567158e2e84ff09fc18a85391bc10c562938dee861b0ccc18685391bbd0c362938dec85b30cc416c85391bb90b662938dea85ab0cbc16a85391bb50b562938de885a30b4419080cb19e20c5a168cd151a35099e133831d062a0c3467742679a2a3462123c2d90a06091c16a826705a214aa1ddc3bb09122bea16ec0010696017c25d82dc89d312640f486b109d1127610a80a50939055610d81a702fa0552299ceb31d6a136c299422f845e2b92278c00109e112ce1418163096612ba302c21309d1180e10d83ec80fb0854054807c897f085424e4493897e2c22247c177092512365128a27091e123223ac71508e9180642f8b00876b00241da45f98b16002423e863b0cc5101603d806d080917c62058b3d0809158639f8ba50e89072e22f822f0ac218d4329419b844a147c0bc81f902ca066a0e4cafd03922d440e5438387062bf22f7c84b1601030e11080c28bdb001c44445eb8fc22bf21ebc3d7160917a600088928bcf240458145e5845e194a2f1c84d160117864248b008bbf255c58245dd80020b722edc22713750d3e1a78b028bb3242c58145d792062c0a2eac21b02a90f561ea8b0487b3))) (q (ReplayFast.packedGroup 6 0x247427289250e6913b6255839b05ce13c2181c4a5075a0c0c276460d8c6218322b7cacd0b7515a62b78569162520be25a84b703c920b65568b08905712d439048299daa0cc2413c4991605209635086a3068520864948b08859f273c584411f939e29d4167411d95f60474597811e903f195c32c481d871a0e44589405980b22bfa039c06d00e6095240dc9bd14ea1a3a3cccebd07831e6476883c09033008400c8491013e1b52097c12f0eee2bea041c07b012a095203bc0770106095240bc741173a1d0a402c805100607a240accc7198a04bc3b28afa902721dc57d4811957e171a25ecb01097a202e1878bb90bc10e4673083911cc5202626588990bd10e36731838d1cc120067308b7b1cc518ae315832e8fff2c0418785e104862ee413c47078c6234dc69f870715fd1fee57e81cf165a07323fcc45916091fde58082db175a16f2166ca7505991d1e07b820e853336346d141ef83de1d1a147c299051e2c4a248c28309211fd64df86ad143d08d6581823516ea0ffa340c2ff07361a023f9cacd09251fbe171834c84330d1c5b78344842f085c10c8b128fdb1e5c79347eb95fa068c3e647e78b1e09c23f2cb6f07b51f8608b8b4302311f7e0b589f88fbb201c5688aa288cf073402e84668fb7112c58047d980ae0efa3ebc0ab080d11b657f846d0fa72c0c57f804f0b1e0ffc03283aa8fa32ab44df87ca8f9b2bf42b287c68f9727f45d88a028f93201c5678aa28007000c210820e8f8f00fc0e347c5915a17a20f8caff03e22cbc0f947c382b60ac4128446d80ae11b23e0ca5d14950ae615c82508f7f0b0c13847bd937e2b3455147bb8156046228fc1650a3e13ba3dccb0507b60f7c04482e303c91ede04783da8f5f046c03781168f5b392c5818e6b1cda14d471b861e8d2b2b3c2df41eb87360b8c34a81ea89871dbc26147ab85de15741a147a5838e02e42e747a385d20d2a02dc39b06061a1a02cc05b00b22c0a39cc71d0d621a6a39ac225042115c64cf89a71629092e19a8d3715fe2bf46918201049634fc6a9450d8ae2143232bc7350cad0cbe39c8735065d12262b884888a270cd439c8735048e1bc42898f3887831cd41e04631866a18c2293c6f10a4d0a5e19a86f1048e0a5c72b43178de20c5a281c335048e140c6dd431d8de20c72322c6f10c890b4619a82d08f3f0cd41254053848e0cd402940cb866a032a288c2470de20cd42888ea2862b0cd4378824706290b5612386f1066a0b52310c247066a1bc43104613866a091c30944fb866a091c27d452b848e1bc419a852a8653091c19a86f1065239f2304c247066a1822285c335048e142a3cdc247066a140c6da431b866a091c18d430b866a091c1854313866a091c189410b866a091c0854393866a091c1c98d8e8c73002c31c46638ae2198a1f2c57107c912ee2b884ba8c5315c4314465b8e72196a32cc7390cb10cc639a833086671cd476d83328f331ce478947978e723c523cac7150e2e07a23c9c9a70b8d096e38a871704b51e460c085d48f1f079415f8303080101760e3805d03991e3658282ef08b20e641eb478987f2369a3c3ca4d14a62c523c1c47708891e0610886ad114a28723bfc753093e2c4a3bec9a30b8d146645585188e1724bc49881e88bd72b3c556870a898f2bf42f58bb1098d1dee57e803f056219e23bcce610712398a3b6cd99054e366a211c41b08462c4a3b5c37500760d221eacb05012217fc1ea47699612201c56885be8ecf2c1422e83ae8ecb331c3bb8cc48e2732143898c8684cf2c1474583e304cd1d8e30d818304e91d860b587ab04b11d7e5808807160221dc423475b937e1ab45004759913e08423abc247066a34dc18d4755868a1d4e1b8837316251d3e19c82fb06d51d2e045828504b11d26580830f0b7a1c741d14747960615ac737437d88ba0df2399c22b0c5a0ef4399463788c20e5e1cb84488b0f2954524400b866a18dc3a38d350e76161c005474785a2002a39dc2011a411ce678489d51e150cd6674816b19d5091e39c82470d460cd239ccafd066a010c12347359dbe11ac76e47339f5e0c122c3c24b019501262c385548063012401885d08d0b07e434245f1882217c20dec1bd143d1cc6183847708151cb63b9877516291cae57d82110d5e065a394cafb0ede1bcc2da47278b121552392c8af14451c8e173872186021772235c46b134a2c1238fc0370ba106f60de8a168e331dec3bc8b148e1b11dc298470b937e171203fc09b00fd0ea67a78f5107523cbc79b420d9a9208346a547099a6e181a2f9c5f306bd1c1e6a98d550402348430342679d2608fe7538ebc821708fc08582668e0b38fc72a47039a921f946a542019a9208046a544279d66109c75a470186220c9a37ecd711af1121e75984871d691bee09f820e8df329745204519912a17a21ddc51b0a310d3e58183bb08f60d3c3578afa8def172c0f446f59d563b0203fc07f0ba51bc66ff82f11c0100ce02a80328ddf16a410746eb94a2296c58a423b8476083a28cc51916251b9e6bc8d8c836b27ec0da8a028b3716cc5d4859a8dcb2bec3b786f50b691b862bd85548dbf061450b46dd8c36060c2c846db9246248458a441788c21dbc20b46d9819a033c0f242f191460bc458246d78aca00fc1a146d584ee2d6413c46d38d1607ca368cafd0b9e2d4c0e746cf960a) (q (ReplayFast.packedGroup 6 0x9ea1bcc5470a76165c277825704a2072c02f812b02ba024c1e7846b0b16209c4b040c1961220c4406880f0182238413140c181822bfa131c597138a295452540ef898a16da05fc285092202fc07d80ef068e100c205803704c6175415f405f8696017c07d849082bb0a04423805f094503061bc809304462c244038965101e203424c895302d2151c29d854b0a92165c4e7858d02ba030426285fb0bea16ec30e8acb158a259c52587d514b629442b0872d09022bec23d859101560b0c0f3811892cf25a44238b13068611bc01b82bf089d03062c685470a76152c2cb84ef04a60944060868f02560acc423866f09450de629d82231612201c4b2880f101a12640b485470a9615242cb89c5155a1a3c2dd861d15fe241c2c6815d0cde25a44b684ef01f6124436a825706f20acc107852f12cd052e29d854b0b2e052c0a3890509c2273c02f803d00ca292c23581c90faa1cf24b6c5fb0bea259a4b4c2ab03f607324b3cb13108e11bc1a18037057e113a4b2c5490a8e14ec581824515fd258e2fd85f512ca17d42fd837112c61d4a4b2c34b08aa211c4b1c287055616022c2c585092e211c02f4961938a2ab452589f10929257e406880f0932292a483c34b08d6254c483834692bb2c0c4d986b10bcd256e4578a2092b3111c5a4844e92af11ac39e4745813e0462376c6ed10ba1c4426187450b562424235834292ab00dc069802e8e5700dc45946e595f61c444d986e50e55254e23086d6862b249c44488e5062a188c49583288e67114c1f2873281772bf40b187fb0176095a3efc16b13fa2f4c3ef495194ae29023e3c57914ae1f1c57e494f955a0244582494d924e239430483fd0e760c6a30ac61505b1252e4e785ae929320344ee8842927729544e28a40820f16e45ea8842817f041c05f820e926702340318746925b060c34943418ae60d02495ce4b1002393229bcd930a6d1f663ec8b02854f090c2f1420b9612273c2e142098412082c07f42a3854e0a8c107415d82ba19ea493cd5f044635823c4cd851b221e2248fc03d0689246e2488580923311844784917807a0dd410c491588f62bea489c7ed1e7524465148a02920311a4480490f896623f2485c6170a4d2426351804315f9241e021873c8af71d4c589857b06d5241605b80bf0d25240e177834a920300ec1a648ff8c4a18aa47ec491041e023c12c48fb94521f2a204c4091682102a47cc2ff06c123de6b883f91af20a62479c1690b9b0ac43a541d182c607420b2c67502ca1732478c47f11df032422647f9876624a43fc844c91db05840aa48eb8b06211a474cb030b1e0d82185c8e515f632bc3b2830a91cf124413e419591c206542dd4313862623966428231190d22766bd8d8d1139238e41b8e5891c3231446381e891bf0794054840091bb2954501429d86720a743a943138626042c3b28cb091b705ac0b489fa908f115442347358842264c39a48d99cc2139473148d785b2368c6dc44f19cc213c473148d18736079245fc03703c901ee1eb807b07bd0b6644582d88a4f222c293430d91160c32321c88b0c8509fe445827e862b222c18a462191161882194c88b065122f6552872c91772c14107835305d20f7239ac735041d22e617b85dc916f11a458248b5939e29d452448b381a601442e8406980d201ac13948b18306145a456c40b00ea1002454c9a10d421cf22e2cb09156624a42e241ef9cb607ba453c5511d3d1bf66d385370ab61bf23f4cd490fd2352a451ce61124a398a44ec3f91b45226e50b8bd1143122567a5848a8f7b2ab43de489382d626fc1bd485790ae218458a48918aca2bf2143c28705022c4a447cb030b26015c1b0488d8f6a172a421c3b30b7d15e62bc8a5715f91ade4218b9d0d6d222e6e382b51b89032e0658d371a7d222673c83b31ced165e2cb8a751605221e38b86988def199c37b4885898a2ab41ed40c184a203041294883898a170a440c21d096e1e4243fc0910562094443ecb63049d00ae01581ce90eb1574172834290df1c6c38e81e890d72c0c02b847f06c121a60ff81fb1625219e03b808300e6030a137cafb08f609ba431c45905de017a422c39908ee2112370ca151e5d15662ac86e090a721dc388885290ab21dc388885290a33af475f85511d3e1892427c0430319213613282709097024412846b38d661ac41b048498d661ac41ff484788be2c4a422c459089d2026385880890871ba43b787428eb32ab4356875b0fa21e9c3ac420b840a082c1a948419b320a8c6cd483f960a0f7459c83de8c832ab43cb463d8c8218f46cc8d9b1b222dac6c2483d8022005c15f82ff08ee100241dc2ff16051e5e58485b7177616ea389c2310bc11b4e57d8caf0e26042a32dc4b90ea9196657f8413081e19f4369454595f60afc23d84cd0a89195e32b865a86670ccc32d43178666196216cc2d9062d0b461688d568197032c6ac465b8f2e196a190c7971e510c7618e86f10642392241cc31d1c8920de18e8e4286633b5c19845978b2e2bfa15ac2b510de2bf2404c16d101120d60b789db09320bc42f4468183ca1684340472387421c8a339cb050bfe19ca342c68515f9146645f8518906711dc22645eb8bd62c221a7c477069d15d62ae857508c5199649a86648d131a24580483196122ab44df8a98897f0e7c0548089097d016e25a805a89e3) (ReplayFast.packedGroup 6 0x88c02e853b0a9615f42c6832f03b22bec055847b0b220b0c0f381168a5b151c29d85491606091457f433d955a0cf4376440588d6111a0eac4bb0e65017602e81d5076619aa1e7c3b30cd50756580805d16122ab41058aff0b1a15f4118805d16120f3c29d854b0a922b3c30e840516920b0c0558407099a25643ed805f09621a9c22f8491041e09d404681d4880b34dc57f820105a22c245678d8507f21f542c78e4b160608c402e8043079e10147978e9f091626f478c853b0a9615242cb8afb195e1b4c3b28707094635fc3c48f831d92017c2248e3712a6326c4a6889d1b7e0c3441b87db1b5e178469184b10d4e36e442e82d91ae238fc0f78e5500f9075621181d505a501f6201807d09ef109c10784219d66108475a444994aa230452544058b122bfa1e7c9290f790f364da85c086f305fc0c48194869f0a0413e40039d663ad42138003090d017602e8b00867b05d40c387a90eb50cd644f8910865322ac2f4405d80ba2bfa17bc61d092501765848807101e203419489c5044608c42a3853b0a96165c2be858d0b1e2c0c24c881b065e084c0ec8afb01a20b0c35382f70d7a1afc34982bf00b90bde16186c7030a05f415f85ad0bba0a4c17b8a170c3a13820ecc12b0d62213c0e4834303b2075422f8455050e1a4a197c80d101e12641d188ab10110ca62c48afe8547056c44040bb856a217c05d4263924a0d3a12dc10b08a6392c2458f191a6e0b443ea8d7d0c7a364413f8da71b7a0c3418e8707129a128c6bd860f0c22368c30b8db90a4e0b64720883903de396c72a84030c8e1eb43268e97104e193c7558e930c663a9c18b8ebd0cba0cc43f68f3b1e9e0f941158701077a18b425d8f4b1e6e3c8c76483c0847306240c384c30b662e8439441cb9b320a8c6cd41c7975216ca0cac6ad14420fbc45287b304210646110821082f705ec2d4415d87320b020a5c3b30f05051e31086228087010c580413796060cf45d085d882571ac434c4121923a084208ac62b048e03061f18e8880fb114c31f827f0c8a0c4c31880cb0faa35f46c88da71b7a0c3441b8e4b1cb2191c326894d0c22185c29387ad104e3a6475586550c6620a419983291d2a3a9c75e83c10cba0c8403e40bf9e5e3cdc44a407d9e763c8c7a78f3707ca3d2c11584bb0e0201b631683bc80871524584804304621c4412d8afb058e2ab42db806d1612010c38a880d11c2098a036cb09155a010c11885490e222bec163825b00da1ff42db406d96122ab402182310a921c4457d82c704b616dc29d8547161205a45568043046215243888afb0e2a1c5c2a58223101a0e8c03e82b3017e024c23d844908aa04542ac858b00da030208acb03093222ac40440fb89321992060c28704a502fe5848aad00861c5c1d182310a921c4457d82c708f611241e6846b092a226203ec043046215243888afb161205a438b8715058e088c40683a308f6112423583cd0a8e14ec2a58899092a024c128806d16061264455880880db15642c589628087010c42e8b090ffa178202ec8b90921010e021805f02d2017429d854b022a073442f85b080bf0ad42f0405d808603041d981690a76152c2a487db00ba17ec2fa805f15fd017658481690a8e14ec2778b93138a030449483b30a9615242cb8aff039a02f402e81cb0e4e07640ea805f024204ac296824f041e1014036829304ea2b3c510405f8b1a25a41e7404380862c240608a89151e20345e68597032a292c52a4043808615f457f40439612030449783a3101a088c4948931076605a42a3853b0a96152402182b510be071c02e80bf0bea017c2a3853b0a921264581824515fd017e427805f0a8e14ec2a4824515fd017e58186b115f62bfc4ac858d12d2211a021cb09100e030449783a315122a3c406822312620ecc0b4854900be17ec2fa80430bea254c109853b0a921a5c2b0837916061264274818d15f6016457f847b01560b0c4ac858d026e0462021c04305560f3c2c68afe808717d42fd853b0a9615240e381cd00860de45818499109e1ac457d8aff058616340ea815d0d25017e10985470a76152c2cb84ef1726017c15582b30bde090c03e851b09ee0c242c2407d943e28840c282930baa1a4c2ee812b047207940ae807d028e01a202fc53b0a8e13bc4a981cb04ae0944095805f0126057423589070e7a03ec0c8814a817f13bc0e58257025605740a48147017d091e44488e5124e222c19786f1048e0cd429c8ecc8eaf249c47287568a27222449388e51116144a311c8890c450a5e49388e511160a5a281c8e5124e140a326c8890c990f2e44483ca80a72394029451191122394493888b0a210b5649388e505a9188647289270c41184e47289270c2513ee472892709f514ae444892711ca222c295432991ca222449383288c132394304450b91ca249c285463991ca249c3cd431b91ca249c18d410b91ca042a1fec92707f90e4e49388e50725114e49386388017249c0058d6d1b0508ae229822a877b114c1de482791123a023eac9271ad5128e4938d688807222474143cf908e2c4c237844e826f04dc423437992a6162c4b184770126255c22740c1818215f457f40c1818220c4584880f101a238413140c1906203042a5853b16120ad40b4885f039a088c403880d101e0de426285fb0bea2bfc4e7858d03b207542dd815d0c3a)))) (q (q (ReplayFast.packedGroup 6 0x214a4a5c47b06f9026604c81e4929311ec064844c8c5b38fc31648df8abe05a42ff84ee860b199c3cb422b84560c12099c56502650b6630a88df05b104ce01f813286633af419848c382b605523a0c8590e8120d641c8e588f4b00e40e444819d7e0cc2151ccc7090233120d1c1a305451e763d2820e864f1e742e54311959a256a0bfc311064d017602e817e892b1b8c24a48098216181a3d4ce6f0fa91ca622c89588e1f35c46bc860f101119367568ec08c8711ec055811c8b4716b42d1438b9ae213ec1fc890a870b1ea439488cb09950a76143838b07090a6e14e829b0ea508e611c8afa8293217c0a4412b91861c3c095431d8c860c7213fc27f063919163218644863309fc322422b84560c62188c22b0621100e201864c9007100c74c47d588063a5a168c2d10fa9032e06587d4861b36fc18644a39aaa128a2bdc57b16051c5622e87148f93252c58447398f922c02391c7fd1601079e53a81e68c27252458445dd92d22bf2083c1071611103620a861b073211dc0518307081907ae0b68834818f07ac582402f818e00ba153c231054d129625287228b63230c39c42679006270c3da86028183030413345278c26149a17ac3c10c4e3af20ecc16b03b1046e17a85dc822f049c08d40a5814a045a24ec0890939026604c85b09023268c4084927833e06740f246398c72149a395c19f0e551d1604780c2825f2bec0978744913b368c30a4503924e22721c2c385092109460b5825085b3140c16c41d994aa22844fd41c7960622bc0ec419795f6130c0e381968c2f0ff430746138c260fe430b494b955616ea11fc23f0661092e12584a2904f39b4413492791be368a099c461069904a6099812916251c8630d84770e41249657f8d3704020c52490c399123b1164226457d860e15f2483ccc7026a33122f1c8730bc523be0fe807091cb10cc2cf47338e662bea46fc55b1b0922264448526839f1b440e7816b13f50f3e1e78afa91bb19d40e24341807a0d02452ca29114a28823ebc47b11dd1e0623d87d682ff062c0bf81890f011ca63948a4691470c8479d489584621c4448a84448e7b0d0c484873c911739844908e6291131a3c30b48819c6e2c0c726856b067904867308e6311460482400caff1a6e080427d47179a462bf457f8d3704021c5a3d6c82710021eb2429ce550e69204e42380c91025213e460870d1605211e11882da90130fe46d1441d9d663ad420e842516251fc6112820e84c30af413046a59b7a0c3210bcafd042e1a9427b47e1811e0f823e4c7f110ba178a3e0c03f06691ef62658a4680cb01943a347b39aa6128a3d4ca4317a628fa3cdc579138a291a3c1c2bf11bd1d6e1b787a28c832c244e286408e430c1c15f872111bd1cd673588268e670b0c16547298af20cd21c2c385050d1c5e30383fc8e2b02441f042179d663ad427b8425083a085a2a5c8c10a951c1e5b182748e0308740be85908df711ec2d684448de7201c3fb46f184a62d4412a46ed87fa35ea369c0a30da91a7636a84cd09211a3e1fe86108cd70e64332c35309bd16767598eb5084e1992244c94b161108e63798238877b12242ce83bc8c47187c27886228cd3390472a466593321cd2316ce5508033a9c12fce6b104e3a4a12ec25d04be1002310c8a111b915de2bb8b128bb32c0c17c836f06d11756753879889bf102c20382f909bd17066dc82d88b6302042e945ab96060a14248833905f20da22c5cb0907ee1cb455385ba8b0f0bfc2ee4585937a161a2bec8ad067115661a58b2d0691142e28585268a9726f453a85868a8f3d0c5168f448a77271434740c19d2a3a9c42880c11d7914e6050811c80a3014406386688a5b21bc0f486b10319079e4e781e6880b04ec37d402f806a00ba1e7c0ab0fc10de6310856b0c450cf630f8622866b11841a140e181c2037c1a141d989322572021cb0916022bfc02182310a921c4457d871708f611140ec83ce85ab091c2958e9f0aa218aa163c6c709c1027e04f820e82232b142dd404380862bf4088885f16010a3e73086db1cc5096e34e87710ac1044657f811083cf23043e04149900e214a088cb0900862bf452b858f1606273c2cb8b0112be1782086c4c30ac101f64de868e80bb2ed41bc404380ba2c24021807d021a2c042a482c715f621dc3fb410d9612010c5808aad138a1f2203ec8071601010e5808b0900ba152402187170e222bec163866b03b22bfa021caff00ba010c58481110cd60ecc2a48597138a052c581844905823a244a98c9b088e117c1638afb0eca11140868149195e24a474f840509aa3e0c6c285470a76152c393857d04023cbc1478acb03ce2c2402e85490086044433582c70da618c406587d515f61d946578597138a052c58189310892254c64d80530402354c2518d7f0f1214ec2a3854b0e4e122c1d984450292111c22f810d0afa0a3c7978e3712523a7c7648f831b0a2ab478c8a3909320cd419e8d7111ee017c6df8daf08ca0c346dc8d371a461a9c258883705b20b5471f852103de01f20f3ca4b14a629341fb85ab1ae236bc16d825b10e614ca0ecc58f065e2c0a088cb09138a017429d854b0a92165c111880d101e14b424c868f03ce11241d982c70e16111457d81490d62213c1a3811103b22bfa0f3cb09138a2ab42dd8aff161218742968597138a203c40684990d1e) (q (ReplayFast.packedGroup 6 0xae617d836f06d90a860bb820e85372c243af871b0e3a0c1212ec58711261ad20d9c1a10cea07da0d5c6d9088d06663d38a2b09cd052e150829a82470be41b541178b62261a086c2c30b4d03e615a82b881b3061444d40d582d61ad2057c293115e21aa053c943127e0e72052c71110be06cc03040818ea612e41a5406190be0432003c58f000e2bec241805701b2045c06a896715f6120c02b858f01560b0c3998119014a16b405380af04fa07dc030849080632bec02b84ad0b5a1cca003c1170a9e2c240188323000e269442f896904461b1c388830f10f6203c232811701f2077417584d1099e12b423b80d513aa0bc4040847707620afc02a825c8103113c18f808114ea12645258a5b14a2162c2b0869706520e8a040c58f12f608d4248820f00aa094c04085a081f32c2400382eb00621c4442f811709a2133c4ea858f08ca1f6c4ba830f0e16088c10986970b4215843a6818d0a9e28e4377814b12f6019c248825281e711dc02b80ab058616b40914031822e001c26884cf095a11dc06a8b090b1e021436c85a10b96015401885d101b2124407c81dd01e612b406a86d90a9e0e5a07cc3b3089a25d4079c0f901e5001e08b89d516120bc455687cb000e045c2a78323022e0fec58480d513722ab405389d505e21f2c2498a0708ee163c38686370462217c58482f7155a25b411186b9101e20342f782430d8e09cc19c83f300fa0daa003c85f0e22096c47d8a2b145a289435684c30dd21adc20b85611152268c4ce86a30d2e06ac00384650e15001e24982f70772001c43985ed03320a242ef83d1079221141af853d0c6a18ec3aa441b80321c2203ec49900f90fee08b854f12e5075e0eb85a88647045c4ea85ae85bf259c41882f704461b520eecb090ffa2acc4b641b78922219c107411788ee045c1e78afb00ae1ccc16180ab0232217c1188b0908ca163c06c89670bc2088c36381350ac21a5c1d1870b00020bdc38085ac826b2bec0978134822f26d44e68223022e0bac4d286c7036e077402784e105ed07760db8b09022e273447682e513722694175880f101a26d423b82f1139e097400683b103ba126419484e883bb2c2411186c70e22217c178858f12f60d8415d85ab09c21a4c1fd818505be07743bb898d074509764e7822305e2163c0f285cb1356084c13883a3030a07740f5c8ab03d50776363858f12f60d8427082930c3a17a451e8a16836f045c4da8b09139a1ff447682e51372163c5b88223134a1b1c388885f102e0bac407880d08ee24a449783b30e162a3c54482130d2e07942b080a90eee1d34302825d009e25fc107849109ba186430580810d261604061818503ba0f9c20d855509d228f451c86350af6287c0de82ab036e130a12ec213044611dc363858f09d228f44bd8361057616ac149825c85bf02a4363897b06c216ac4bf820f07ce0204061425d8dbe1a4a08bcb09139a203417887d1145628a451282df05e22c243e88a2d0fe62ab44e68223136a021412e82f70646045c0b5899a822f055408b432385e22c243e8825d0926281c34689cd010a2ab423b858f101e2034178899b00fa05ac24c89970d690b7e42f87110986096c2b086ad0d2e1adc38589a3133a124c34483b884bb2c244e682f10fa228b43f98aad136a2034497870b12e618ec31a880d10de1a3423087fd010a26fc407822308ee0bc42c7899b14ae154c0b5867b0d6a031416f825d0dde25ec1b0836b0922045c1b9832306e22d04305865b0d160d54156874a92bf186c4e3474b8e961c22377ca7512bd0976470897c822f11dc0278055057e07944bf869d022e03145ac825d03ae028c37749cd90be25a2476c21d11d9271e18388b081e703cc12749bb83ca130447649b9810a1a340f249b59612273c2d7471b8e361d7a182cb09155a0c124d4c85f135126c63ca87da9357172c0f2805506ad26a63ca85e0934f081c10749a58486205a4cfc04f07fd266e52b89c513f50d3e15e834e90fb16b422645198b6214641d142b990fa0ae24bcc6d908991fce58489290fe5205e42f87110bdd0a2e14587528e13083c19c804f06d9172e0d48978854b1ed42e542a1854a0a8410742298a5208a2361c7090e761eca1e7cafb00ae0b0c1e7448d8d8612343748816932f03141b0499580aa08d24c7c7a7145627fa4c6c6970ac1219e04588668407080c2d4498b81ea12424c3c69b00b208d24bec32510921a6a120c2410d250a666bc82990b8109162b282448e13183438484a2822f008c4be40f195f602cc08b40d981b203c41b64977850625da1e7cafb09060f3a4bfc48f12fd260e4bd84e092ff13844bec0f509bd25ee02783750469069e41e85ac814b2bec0d481a703ca16b40524979834e07924bbc16709091a3602a868c8fbb27143ee49758ffa216c4b4497387661c324b8c8c112df29544de8a4a8a33275c28c496d8b722f642db49698bc22ebc2de4967961226fc2d749659b460c32472c8c711c91c5e30883130e2d258e2bc89bd14911cf65108bb514391ce64a3894108b21cf202ec9bd00b91a7e34f87710e7d04d609a820e88df1c4439c445788ae11bc226420b9612201c567820a92c339bc201455b9216156c1c545118af227ea08ac511022914d629a8e3692bb07e43fd495b95fa0ac43e6495982e2121a4abc4611065214e5818e4d0ad6) (ReplayFast.packedGroup 6 0x1f941ec43a9960a02543f283a887e718c457f8d371a7e1b0a1f4cd790f12364c37e43d3803e00640508353080d0ea604a807907b10e5e15a82230bc10e4e24b817b841e12440bd437b893214b21afc477060e22b21a7c3130c6234fc3d98d7b0726140c05f40c18766032423080c0839f2844797403995fa07f401c81ce865f021414d42d989f60b62092cafb024a14e2191cd850c710c7e45981e485bf268423a429b8b4226ea117c2230b0108361798afc83df35246a58aff041a269a0d3c1e50982060413d40b99612201c34a40b1816202e40f8419988b21eaa08cc61d0156133208bc8070b7d039e0fe804f0869036e58188af1366179a060c47b089902fe18986311a7e1ecc30383fd0e1e35c427d83f90c29013600c801b003a0132052c2310bdd001e58480070ffa216c2f08b09000e1ff442d823112ea16f457d824300ae0b2a030cb09155a039a018c0a30ec5001e0528afb00ae0184003803101b61ccc47685ac806312ac01840a588ee2c240d3880f101a088c05f89d50b5e066408b800700c2046442f8b8d0b1e269436380a50c3a2b2c56285f905f603042b087730eea0c7a052c0a5092506f62fa835e814b066442f81191612069c406870b0d2e15843bb80bf13aa16bc03082130b4202a4544892f0766088c4d286c708ee203c250858f0a9e13a4222844f024625ec17d806708aa117c248820f0c1618642f785810d26030c3a6818507ce06342bd8a3d14720aac0de80a483af23d451041a790be25a208bc1a7017e066442f81190d4215842c788a908ee2c2440686e31342153c11788e105360ecc385844f0656045a0d3c85f12d102fe0cc811910be2c2403080070b1e26d423b81a70446203440781d70aba1a244d2830f0d8e21ec05f861d17b22b142fc80c10ac21dd418f82fa817f001c03081190332217c0eb89b507f235c464d83130c62032c6be8d851b22369c71b8daf0d4a20dc5848d371a7e1b0c47b85c11c7e07bc0d389a5101e20344768f830926326c1898631019635f46c88da708a618f471b86450ad6163c2ae8daf0d4a20dc32484031a6e0c3c06d825b0eca1ce4494870b1d923a2474f82df0d2e1f5479785611d561dbc3a687510caa0f4c0c68caf129a184448585210e6a18cc41483330cba126405f431f8dd6126453a8a4a85f71b1c091898281831a8c412834708be0ce417d86d2817f25ec440859d0182189431583c11e4a02fc1908f3d075207520ebcb09034e066408c885f0d4226842b0822f034e04640cc885f0d4215840eb829a85bf1c8400689aa845f2a0c5ec880f101a217c52e822f11c2292c53883f685372c24407880d139e29743e488e10b76292c5538a7114e61cb20ebcb09101a217c497870b061e1d3446386ca834f217c4b4419980c2066425584ad13710666030800711da036c4dc412f92ee06da08cc2310e222bec02b873281cf199c2db40a782c21212040c8810c49018608c808113aa1c4442f839d16122ab4003858f014e16dc2dd879704461874073825b134a1b1c09782f909c225ec1ba851901d20182097cb09155a02044ea80a70f2e16dc111885f073a16ec07389a50d8e11dc003858f03ae0b7c42f871104b600141b7806082332bec02b885f1612163c23f87f312ce1ccc055823108ca066457d8057058602ac08c83cf0e16035434b86c70ac204bc09a83390645066617b8701034d03a644f88fa80c301843518349068e105c0cc40618e22217c2b080e900c106662b3875881d30fdc530819881cf26945848aad0102275405387970b7618742db82230b1e1b1c07382f905fe13844dc804f0b4d039e0408b09155a2754053879708c211dc003858f03ae0b7c1b78367069214f40738396814f0204388885f1612001c1d9892f01aa03a412d829b07461a5c2b0876f0d5a029c3e8429b8e221f6a074c9d508c21c3441986350c7614f407380e901c60cd41a68a6706f6052c3b0425d88c21b6441940818e22217c1ce8b090b1e020412d829b12ce124c4188223134a0c7c36382f904ba25ec19786970ac21dbc1fb8a610eb10c7e14d885f0e2220c411184930c3a259c3f9800701b611dc040839d1612163c4d286c705be00141b7812306da01543c188c3065e1a5c2b08061098e1f8c1fb42df8836097214dc85f01022c24497829b151225a214dcb09137e217c388825b09aa0e8c34b85610ede295c3ac40d584461f6a040c85f1612001c230868d0102036c1fd829b010a26e417b80d50d6a230c0be86b902d6056419c83670692159c35185c884c30e8c2db425d8922083c05182de83af2c2455685b7044611dc2c788a114ce14641bd87d112f623a4091816b145a124416f80a30e121b1c0bb81d681b70eb42c340d5937e299c12e837b075a0352040c29b0fe60214346846108ee0fec5848007076625cc2c388330c6a18ec4dc86b5043605f40ac870b04ba1dac130831f0c162d041a7875301020f9c06d834884c31a7435c826109be083c1f4841f0101036e06d877e84bb299c12e40818ea6163c204836b0b620c7c040842308321c2214dc46116120a6c3af83b307e50fee003868d043a130415f858687e708c4419412386de048a1e8ca57137a06621e4c3cb0c9d0e7653288108653061450d432385f20db218fc55706e60d9a182c7a1138627ea0a5c36f06ea052a17dc3730539))) (q (ReplayFast.packedGroup 6 0x1efa3f8c815120e1fc428049519a7e1eca481c4610355174e2ff8976810f021c2e941bd96060084011890282a3054414381bc929b286c5eb8a18928736446d3493f94aa1dd248ac6e91d11041e1d981068fd3238449d41918fd20642374c3990dd1243623b8122920711dc35b48fb9ae20fe4285417382e607d247bc82f004e0d5a3c9c8650f25227e69b8aff15fa348c44f48f5900e170a476c4c5129e0f5a474c6ad0e79237e52b8a468c432ab431048c38b2e163c523464187320ecc3208b04917b0bfc34348ad8c3a170a42dc17703f2216a455c2850d2522963ef87cb140615e433b430196060c0444741ad939206b44fe47b1937e22922e4c16b02b6172235ec33b0c091ace0be86bc864f1ec419341d996060ce42c9899f0e9d030e12a8259098a0762041c80d101e0e8c470896f0ba2165c3594079960a020c0478079018521f61b7887c91531e1c2cc47758af214f41a145b595f61dd44d685b480eb2bfc42d80750ce9166e2cd8afa909b0ba42ac43cd95a621ec53983cc904b209458443558b2e2132141c28306a912e625c8eb4913f080405f4883893218da335c4770cd51ade35b8b028da31874441468595fa15cc3428afc87f72c141a983fa8d0b1a1433e8353007a1b42024c55d0091225e2ae8726854315e42ae8a46841311a401f8670817b082415040b7817a02dc42d435195fe07f41a8479185de0b22170cb0507321b3a021c55d0086155208dc2e10235113e23b844e8adf2c244e7856e82c305843c842358b2e29d411a444b88962c02449c6ad137e27f2443cafd0aca07e40e4487d85d20d22436c42b10d121ae01b86808f1f186c3c7458785ca161a336c66d15f906960d2871e90cf033c36c84c102fa1a4a236c46d1605216e57f81f3166607d20c8c703032207ba412c9c51049215623d892090972bf40d0895a904b2abc3b648178156239a2f5c3b3073217ac582481194163cba3a7c74f041d1c1e53a83108c6f273c53a8a3e8bcf2c141cc858a84e71c1c13943778bce24340c683770c6d202e4e78a75147d1fd61e087e587c63af23a2c0a30e8909ae13584b907f51f8e33b8afe8f07186c3c147d1856a17ba1daca7b07691bde0b7815f02d61bda126c63b04990ed64db83b48f930a4c45784088f8b08c4388891508991ede38889150b41093623c824c804b072401284348f5f14a407f438196120e0426947ab83421c9a129c5ff04a51dde15f86fa878f1c3458142d185a23524065879f1a4634845b08d4a85f70bec58143a990ba0ea2015c02b15f9025e04b8b0484a30f1c12842a185422bfa16cc2d9017d04d63bb81348f4f26ac57f434f900e215218dc31b069d0c7e2e5831e8177217405d46ef939e1bba3d2c9a91601071e42f8b0082a7054c0e3458b8b162c1208ccacd023102d601080b48833106457f44859382121220bca75082d1e8e2c9895e8247048c581479b92ea2c023cbc81716011dfe2b289628ee725ec581476f8aca1e6a3b6cb090b862f3c2db45ab8b562c023b0caa1161112b625688ec8eb3202c580439d90da0e723aac969160108ee11d8eb28e9b1164341474b811e0fea2b7c56f16111d2600e801903dd1d06011801f03dd1ce626088e68cdb00fc3364721960a0ba4208883e8e3b1dcc3a0426f95f60b0c137471b94ea1122387c4c5155e253c3e146fd94ea25c2379c6190c1621a2374c3530811011e1b5804706c109be57d80ab04dd1b8e033806b0de11b4e01e86d28cef19dc57e46058c0a2c1208bc11716111b7e5808465074626a2369c3750d7510f6112843c8d972aa445e46c38b2e291a35bc3390d6d09861308b088d6f2c0c1b48b3306d50f164b68b0884a30bc41e2825113f51a8e58282ef086d07567a58f8303a91a76582809107ae1a6e4e284d084eb07a4470886f0d3501d604a807504e91a5612182c30e922bea2d4c28303f216a20cdc2830335177e14285de85db1284107849705da237a346c2f111b508ee75a84270475199e31d847d089d196e0c287f48cab068457e43a990be02ec1d4463995fa217c41285c88c6f24241a24633960a0ba43d180f781ee20fa30acb0505de19ca302c2e307ad17b62f68b0286a3013c1a845f98de62c022f6c58f10d517a657d847f00ae1eba2f2c6350bc9094e04782528bbf023c127402b8cea083c015835088632c142fb84310f6d17464638886838f2c0c53a81c68b83159410c446f88de2c022dec47f10f90a8621a81f3009e0a822d8c209086901160f9804504e116ae1878bb705b5101e2038a428b4f2d740f645a1846211322c5c08f082a0f6a04bc08f00f60f6c0628095010616b404b824e8af71174478455784461ff4257453d94ae00fc57e45398ec214b62ff818e87bf27144a8406580f601941ef4519852623d41b045038aba240a15dcb0308ee0aea0a5c339029613a604786f089a313142e144cf94aa290225cc98113122c521a0c3750681121644b87c488eb03ac3d1445f8aa23a2a22ac76d03dd111e75f83c0871f0ba41a64387915e2c0a05ac01900ea02d214ec283050a0a741c3838f041d107e3d2820e88370ac442543a98d4e083a03cc079075106ce0bb81b2883307e40bb81f2855705dc1a940e795fe06842c780e684af0aac12b410d95fe163c02b810c882f165c1328360880f2f5c52043fd811a01bc20343fb960a) (q (ReplayFast.packedGroup 6 0x9ae00083a281ff03fc305826a85230dbc1b342798ea60d1a13ac0a30c160a5413c4271960a24c424a426b852214bc2f9424192121582117c36f05d60d1a106c08503c9077e16d87d10b5608ba0c7cb0306e211cc1b5413584d6176a08ec15f02da203c3d240f181561b745b18762805f00bc580409d893228fa017c02f15fa0e6458283b309120ec41d6872b03ca1c0417b402f813a0e6458282c301e2088c58484890d8e203440783ad00ae120c0038883005e0e6458282c309121b1c380817d07e21a4c14286b6805f0afc2d680f311660b2c2418909005e176409a87110c02158204ec399160a0b0c078822316121224363880d101e0ec41d680570906172c441809d0d8e220c08e83f106c20da40ef80630bb2205a08ec5911032077c1b2409d81e60274380869307e20a1435b40f187322c141d9883081d708342518d370c0d02f61388afe81070ce401dc03b0d75019e57d847f0bd1005e4c38b05072a153c2a985490c6a18ec4c68017072a18ec31a85490aa6153c4c3898d04862bfc58283991602079c581847714ba273c048845d01d60f3c04280bd07ba0f6c1d782f1098a063c182816b00ce088c407808302fa090433d408381e21ad4000896900b209d2033cb0508ba0e6404881e71606263412180bd075e2bfc0428477139e019c06781e716061f94582406787ba0f6c44282f1031e1b443b6816b08160bfc35a401788b22c0442f86a103ce2c0c23b82430fa62bfc582839914ba273c3e2875908961194111880f017a1b1c470883f1152292c5398155002e17fc367858b041d005e1788aff03ce2c0c23b8067160611dc000801705fe020c08e406780ce015419283be80cf273c52e898f0732079c08e81e510e612fc03388851222280c2618a270ae117a657d8b0315fe17a423641558b9205522b8c571076d03c60088978817b02f457f40eb84862bfc5818b010aa615245dc887701e203ac57d87ac81e3204c57d805701e126360f38aff16061e5c57d810d0239261e1ca8b0103ce2c0c0038afe92c7242c0f7868e9243185c1fc88d68ce71174339490d95f632bc3b2860891db1ecc39d810a803b11dc00e82f90dd102f620a841101791b7e23b892088731a3c39d860c85570aac139439594ba273c52088c708722bfc1ca8b0311da1ccc58087110dbd23b64e78a5d1482231c21c8b01074608c422547bb95f60b0c3dd48df921a2c0a075c0eb15fd225e0fe81f90cd509a613484de9073181c34748379b0a0fe46c689648217042c2518d3710111d1618986ed0e8a34821f9c45307e51e2600586110c7a1e244b140539302014a3eace710fa9200e7388802880739c420146479072191a3abc8391cb51d2e41b86468c6320dc72d430d9b4a0c32168c2d11af9032e0658d7c8c23032c6bf400b8196002a307c7570c1d18363ab861086271d5c6bd420d862618320a8c3130c61042e085860c805700ac57f4029835200a40cf820d06c102662d68098829b05340a845818e962c12061c58101851d3e3a78b028def128444b431b82ae1bda16cc31b05b11f9e3f38afe87570eac57f477594aa1dd245ecaad11d9058610e81608e37271446f45b3937a1c6a1aac8bd1611044e0688354815b090c05681130b650c9e4e183268d67087435947d184621f420a9c15702a50fce31e83f292c71a9413f43f392c609fa18cc3191a6e0b4218cc00b07e635f431e8daf06312606085863088df2c1419d861485e7271417943f39ae22c046d783191302261c1f9810b196221dc23749899b0a0fe44a1436785d60d9a4c3cd8500160fe431f4983819626060058d7f0c7922f64e780b887370e6c45e497f824e03f24bec4c50ec1195600386548f1f068c3c745cf937e22b22c2c8690b9d07d60ce817d03e913ee53a8584893b08c43ed432389f60c8a1aac3a509390996132859715fe07b45ae835492b7256c581472593c61c924a7c94f0e1e1b6c0f2455b91c21be2191c55b064515ee460857b1605166652885988f8702443e148518c4e2142399cafb00ae1cca45bc24305b5214e58283990e41169e57f85930306179416180570b4d209e17888a112a51f9623b837c8f3b2bf417485650f391efe7458b050c4e1f923d6cb0916021c443af474584022bfa2f6c8530f5a1cd21fec285082a1d1208ecafb160617b402b873305fe16b204cc2bf0131028657d80a107fa04720f8caff10d206840f8461f8e6a209c495861e8c2b2c1423486148db722dc30245e595fe015c2c987be886f2c040038afe885b2c140448436885310b4214886888b717f4159845b0bc90dfe36d837f04310eae02b83aa92f70ac425744a9812212a24baccc7198a20543c284f0915329c45278a4a8c932164454864892e33acc4c88eb484e3169c138496f9c9a2c0c2b5864a85532c0c23b82a892db27142314301960611fc18040eb960617b423f805701d60efa2a1c03f0aca11842a1496996060bfc1b0496387d21a92242c8c50909257e581847705f51f9e0d087e690b7131410540d986a6199430e80d88e970d4c3a5820e8efb19243be42df85be238226fc85b15fd036626f840916820a4c17c80d911cd035e17f80d70811192642c8865162910f621e823a898f2bf434b84c6897312e475941ab88ba06aa323c6470c9224ac72c495b80ae163c1b046078626181a3dfcaff0306) (ReplayFast.packedGroup 6 0xc4c57f85890342039c29141bb872606ec48742ed82d2066c3ae82ec8cb32c2456689bf155a24a43b04523873211dc57f83070306102437486590a4616322dccbd50b711fd61d0882a8e8f32c457d87490e8d121649a848488bf1e6422f866e835f273c0d7478d9392290211fce9f07c608fa27dc8c109f51ae646088b48d0b231c520466f8c4e1fd22d4c3e30c9916360b185a887af1bc41ed898b07ad14a600c8528832f01640cb437791960dda294c0210d722d6416342eb8e560262002c90b07e200141754413993632bc3dd8438849b1634126425b8e22217c12d404385ca12ac021440f830a09ca16bc08907f50ace2b981690cde2c1417785ff094e1e3416b840f08261a142948819056510b658282ef0859140640789370b7d0fc66b88d8507f20fc2175cd2119360bac28043f187e2242a11cc71110ee08e2426c80d0bc1151613981770a8920de30d86b8904b0cec48e4161833a058204dc09b041d17e643b85f885532c0c2c9805505510ace159822d0d16241240ccb01100e21dc16d48159936054469b85828d4335c4690845b0d411be63f0820e8d430fe446b42578502095a170cb05073217fc2c582e1041d0b7e350885f0df2119416f4813900e21dc16d43d9960a17fc047841507320f620fec375007a07f23acc85f0eb112f601e84bd0cf11fbe111844a8fdb11fc48e470388ee0c0c38147d5901a203c24c400b8196002a0e6c2b510be07323dfc3750f7d10b622c842c8c933c8c317864903a91f4e0f783148eef25543bb4111954e04423e2c78b10790c5664d83148f7f00f41a6431595f632bc18a47bb99362432144cd71084e108414489628f67392c58186a511c61b9414488d68f230fe44b245ed8bda3a4a3c5c61d09a91da60c2809e8ec73acc75a8999040f3a7c7258b030c56081c08a475d850a094a3a3c907064507567a781d4817326fc05c43158eca0c521ddcf250c9101de1c6881d077601da0a3ce4b1606051c18a470b891618fa280c5010c19188e3cc8447084e188c312442d960a0e94216428b9e9e3c8c79b81d58c7e0752101c7530516080a314c375120115a6109870a824b2bec23d8124853f01b411542058ea615a41024207884e13c20f9c179040e07ca108c29f0421160e3a380ea84533d5c31442058b060814114468f9e9e12ea1f8c68f07e210e23a3c73b12a1198e753817104bd014e085873b00a5197e036817e8c7b3c8c31e46539c962c0c32585350e950c86190865e8c930c8479e463f8fda197a31ec7ed1e79183e7568ec28b473aac32945639d563b0a229c4530c7d002e005863c8867114c31e43e59f06198a1d8cf8307c901b67c1806c82ab26f4324414f843a05520a6c4c5155a253a03cc433076101de0a7814c80e701cc03b8078849b186412640118022168a253c791160907d60fa8afe803b008c00e411d823a2c02024c4a1009106f60de8b0289470e843434325864a2c0222dc28d0c1d0c4e2b1845a82c3129c0b042af89461332146c0eb062504ee0fd82af057a04ec146472981421b72029c0530f650e3e1e58650869b15cc1a6422f86de0e3a04dc09b11cd059657e8573045e059228ec45910990d966588289075905960b2820e849b0b1412642fd8942186c17e851d06c9012e02587ba83230644485435780b20d5a034c06911ed03c616180f08d47023c3514665873211dc07384df0cc90a2e14583388e2705c42ce4703860e1e0a375ccc70f1633120b9c19d02e5168e57d80ab08f6168a050c0a11611171e23087d6899b392c58188350dc909be37585c683bb00fc2b982e5066906f617c81bc81431ff442e87550bc22bec118826f10aa2c143fe89cf156622b4244885d15f60b0c055847b03ba0ecc26687130142083c0bb8272835b283c0d646ed88ee0df22f6ce411caa17b20a3c535028d0a266cd82891b31062e011802111b105c60b88175024106260c4818b0241006e00c801b11b11b963d4853505291b7658487fd10491b3e5828e8b07c623fa33dc2e30ee919ce36c807e8c0318046c642eb95fa348438182ea8b8b2c2456685c4851b0a3416946318c3e3a4a305cd3f11d912563888732859b361424a41af915e29d451081af05991806189873b0dd900ee1ba803a8be70b0c37241b38366083a2f4c6ed106d178e39a880289c31384447406780ce2c0a2ecc2310bc1132e52a84cb148116b643187470ab116ae4a6818504c9128e41a84a2852b38fc14a409d94ea027224ac6ed0929164637686168ae332c43ae8cae8ac3068431b407d94ea01f214ac757052905ce0fc81728a430e64394450f8b5a2152274c9c30c05138628785150179123e30e848f09c1130e2b284590fdd12fe6c283f91111128e2b587a885330fe414c44959b1a11ce1fc88d6878335c4490436986d20f021a6c2ef0699102e2a88e9f1d4d0fc640a81ee83fb07f40278070877f38fc31843b1911a07a213ac33904ea1d4a1d7c67316090eb6303868f1216392c581833d12ea0c521cfce410a410da642887be86cf0e7c46843658b1222c215cc59300ae11fc15c409f813e239a1b0cafd034215943534121824215ac5814347961224d43b443258e2221642f14305841e0ce401d42f78462203c406888316062bfc38887328077118401d42eb90121a3a165c28509d106460c8868e852b1ea43ea892b1ca9))))) (q (q (q (ReplayFast.packedGroup 6 0x7d408286fb0a4e161c27b84c90a450ca6726870504be3a9c2b1882906661fa43cc84471d661894440890b0652348c38d87ef05aa0f9c20b43299b0a06546b88c9b0e790bee57e885f0e36295c1ce82f307be230c3f78a73037a1dcc28c848f102e1234194417f9b5e06545848b0305e6348c57e8c9b02a235c40658989001619141fc8d85094a1b9c4b2874b15fe2c1432c80f11e5e3a7c74488d7052a0f2c0bf819507f235c46c284a50dce235c1798afd1a463a2464d87570e7a242a0bfcea70ac620a419987e90c461cf44854003832a2c145848ec9193605446b880cb1312002c71b86451d122bfc1fc8d85137a2bec657876500a61b9c4b2874b160219643888e9f000615ac23b86710872227417d8e89032a2c1432c8e9f1c6e326c0a88d7101962624005864507f236146578afb0eca014c37389650e9619c421c889d052a0f2c00184770ad63b2457f82011b5e05fc25f842708421d5c3168e89032a2c1432c8e9f193605446b880cb1312002c32283f91b0a32bc57d876500a61b9c4b2874b15fe36bc46b829507962c241798d231a6e0a5c49287570c4e18942b1844709020ccc2f886310fd118b675380810ac620a4199865e82ff3a240ca8b050cb23a7c64d81511ae2032c4c4800b0c8a0fe46c2876500a61b9c4b2874b15fe36bc46b8295079615ac37a8829066618b4744819507f2326c0a88d71019626246c2876500a61b9c4b288d7052a2c1432c8e9f0dea002c322874b079620a41998b0909160bcc6918297124a1d5c0bf462d9c9a1c1412f8ea70f3218b217dcafd14ae1d3c17988c30fde1b1c17d87730c3613dc797865d1b5e242a338cd370f75197e3168afe8c633cbc2c9819b060e1c22316c6b90fd23cbc0b0818785521c0a0bfc6270c4a1e64315865e8007065458286591d3e2c2471b8c9b02a235c40658989001619141fc8d85195e2bec3b280530dce25943a58ec91d122bfc2458b031c960bcc4718afd1a4634dc44f8201052a1c1447d84030eae3a9c2b1862310520ccc35c83210fd20f947978daf02fe066c129806d0c4a08a41dd862b040e061c00146239d12188a252cc9b1a6e160a16acaff137a295c3a788c312bd094e71b892511020bcc69141bb832a124422c87e9053e3cbc0dd84a50e9a13020ddc1690ce2094c0dd40819c9a3a7c71b83f91b0a235c316808085133a245828c9b15f632bc3b282d481033a7c3cc8447051202022f8ce9f032a0fe46c28d71073e18c4753856310521d6414f41959602065436e452786ea00f447742939b0a2bf469182010a4d065658080a115fd01766638cc50f0a1bac53a89bd00ba23a40ca87f1052618742f841218316006c09082250b0114d67258b030ca2193c29a87048e17392c58186690e890c8e36783bb1e32122c38583228fc3006c3f088d88c7f185c753429f9e32122c31f863d053d0c8e114862f0645200e797882b1d4e08fc3fac79906661fa6451866107ca08ac036822909151d5e1cf86308a6f14dc45384028d733c6424587568cbb122c58486bf0f520f2c37a8829066619741f2822b00da08a445187991d4e097c1cf86691c6e393452a86b88fa73c6424587ab922618fc14f47598f32111c21384210fa6189232fc3bb0642197a311c759030e188a2f6ce4b0bd90a7e1f28229053d1d667448b050f322564311ce4b0c462c0a3abc63f0c7a197e1f282290cbd15fe581857f06e60daa3a2c5e30a6a187a300c6170a6a190a2edc3e30a6d149629285228a1b124414e891e877b014c30043238a1a3d2c1de822a85b30f8c1c7429795fe34dc100838a84070b641918e41052d074e00f8177040507060e981c10bb5182e58088131611160e0a8858315fd144e57f89810c15091e1238f250a250ec67a883b089773d4425d473b9e9e0ec2114cf4f04511cd67928f368c5f3c8c31746bf9c821d5a1decf5707790f967ab83e48a1b3d5c28645a392c2168a201c4030b450f2e1e585a28c9f258432746518806193a29bc4030ca10a3614685368c3f187c40146438c3e3a5230bc7351d290de61bc81468113022458244bd897a2bf203cc80500f118263218afa8bf31d6458045018a022c22283c5f9160104460888b08887310e457f423984722bea008c84d1601003e007801082e705cc57f42b980a634dc304874505722bfa1acc31d0ca50c0635283f30ca50ae630b873b08b5069e2b68b12809b2c0c23f81830e560c04447804d0a0e1afa026c04d16061cac15c83010922069a0e1c3590fd1001664d8d210c0e36146b88004837f070c0df890e8e9f0b0c4d28afa87af214c2c040898112087c1eb472d961224d44e58760896b159425a87aa878335c457f8c9b02a234dc2c18d79195e1eec1e0451f8d82147a253cb03060e11dc20680470e9d0f6617187f480a7014c57f41ed860e11dc3c1417995fe19d423d83070b26015c384817903da090c3fb430386c2083a159cafd02d215cc58285ff05de0c0c2168459094e0f6449388530cfa0acc353817a8bb71cb44d785da8e7b2bfc69b873c90573a7c1f186f48c1b326c57d8caf0eca1832209cd3715fe2bec3b2841287830f0410086a08e7b080441c46cf9d3e1b3a2dccb090b7216fa2d5c5ab0e791e4e00e84dc86b32bf43d08358817302e45844449938a1122324caa914c61e4a2c6cf190c91148e0bb858c8727) (q (ReplayFast.packedGroup 6 0x3ac37389651c6e392c4718aff026203c4797800307c63a7c53a8afd16120b0c005831d0e96116476486c7013e193c0e0800315fa2c040828cb11b5e06541fc8c9b02a235c406589891b0a348c07586e712ca002c18e8e370e963a7c72588e300060f8c57f8131161229d407882c30d8e027c3278f2f15fa080476488d70e0a178c415882906661fa43cc8ea70c2e34dc1d641c19d161ea4415882906661f4c2b9886305c106ee4058b0881b31b1c06c417180061dbc48b409f8586062c00d817111b2123c04f82210cb505fe0018459053e0bbc2b983410eb606ea098c003032a35c46c28c9b1a4603ac37383f90c1a227471b8151019626244b281311d160a5457f8afd04022bec3b28caf161234dc28587570b52002c18e874b05b23b24414833302fe19bc6d7825282ff2bfc5808b090e220a7c3f482b31e5d04c671b819507f2326c0a88d71019626246c28d2301d61b9c4b2860d113a0efc57d800b063a1d2c57f8afd16023b2400186591d3e0f8c0828b031c9a06f42b584770e0a193c2f18daf1056242c41488810666190c7538799037600640b0410596120ed453a8aad0e2226f431b876f08c6232c4648a53149a0e8c13084d5127a25044a38ac507ee1c743c38743038224241bf402985960bbc2b9816906820d2c2778257041e14bc3a94003960a000c4d08b0911422ab4138802903862c02014caff00520b0c00189bd0a962c0c241802f00ae01c420b8265046a0bfc0be832b0b7901c652a8a4680532c1400189a11612228455682710052070c580402995f62c240018b05137a2c04388802905be2c02014ce89032a2c1457f86591d3e326c0a88d710196262400583f91b0a32bc57d876500a61b9c4b2831d0006152c4b78e4d0826227415783cb160615ac69b82011d92348c285866904be3a9c3078829066600a422386251b5e0de2014cb0515fe196474f8e890006152c581856b1c9a19a412f8ea708ee06f476480290cbd000e64d8151032a35c40658989001638dc3228e89160a2bfc1fc8d851d922c2455687f3094a3a7c37389650e96041416180ab01e23cbc0fa856b04b60a0c0ca8aff16122c1455687f3020a0b0c055825b1c6e3b240fa856b01e23cbc64d81511ae2032c4c4800b0c8a0fe46c284a50dce25943a58e9f1d1201c46d7819516122c041798d2315fe2c1455680030fe6041416180ab04b638dc76481f501e23cbc64d81511ae2032c4c4800b0c8a0fe46c284a50dce25943a58e9f1d12235c0bf829509ee0f2c39e890b0eae3a9c2b1882906661f4c2b981690da6081c21d849480e3393447187a9079601c4753825f0e0a36bc46b4071837a015c2b1882906661fa43e987991d663ad421384f7084a19d419c803d0ee601c409886d30b2a23aa141cafd1a421c6c17985971c9a34dc3b988e30c0e13dc3d4838f0dea20a419987e91b5e020212dc177050609cc11185ce840f0bcc01e86a70cee15843ea805e83eb36bc0ca8b0916060bcc6918afd1c962bfc58287f301e23cbc64d81511ae2032c4c4800b0c8a0fe46c284a50dce25943a58e9f1d12235c14a8705079605fc7598eb5084e2664278825f1d4e158c41483330fd2188c39e890a82ff3a240ca8b050fe63a7c64d81511ae2032c4c4800b0c8a0fe46c284a50dce25943a588d7052a0f2c58482f31a462bf437a882906661fa43cc8ea70eae1cf448541059c6e326c0a881951ae2032c4c4800b0c8a0fe46c284a50dce25943a58b050fe63a7c5848ec91d122bfc4de8afb195e19c43b28439113a0a541e58b010e2204142b581f51b5e065458280030fe63a7c7448e3707f2326c0a88d71019626246c284a50dce25943388afb0eca32bc21c889d052a3b24082856b02fe3934382825f1d4e158c00586450e960f2c414833315fe06f423b890b010200a20facafd14ae0bcc46187ef04b60b5472687730b3a186c38286f51e5e097c4148ea70fe900a6014842702c105fe6d7819516120bcc6918afb160a1fcc6578d711936361433887650872041423b8e891d3e05440658989001619141fc84a50dce25943a5889d052a0f2c48587571d4e158c41483330052109c2108161088e2494312416195fe1fa4318829e805311dc2b5819507f2326c0a88d71019626246c284a50dce259474f8aff137a1e6432e829f1e5e164c0cd81610c361c0c183805500520db438f84430af904165848b0305e636bc57f8afd0402348c7448195160a1fcc74f8c9b02a235c40658989001619141fc8d85094a1b9c4b2874b113a0a541e587650916242c3ab8ea70ac6188c414833306420f94115806d04520eec0828d2315fa1d940ca83f91b0a35c464d8924820b18943158eb31d6a266469b820680072c247648e37160a2bfc4de800305862c0423d80f102fe015c017844f112a11ac17d8e89032a2c1471b80031602196474f8c9b02a235c40658989001619141fc8d851612129437389650e962bfc764817f1b5e235c14a83cb08f600bc44a856b01e23cbc1948e89032a2c1432c8e9f193605446b880cb1312002c32283f91b0a2c2425286e712ca1d2c57f8ec902fe36bc46b8295079611ec017844500ae15ac0788f2f05860bcc6918105032a0bcc6918daf07f236146b88c9b0e7a242a082c7570cba3a9c7598eb5084e10842b189930cea1fc441483330fd21f4c2238625124a) (ReplayFast.packedGroup 6 0x6c03880030126000c2448b0081272c1442a82310bf1006e0018acf00e226f457e801b01262c1422c8b01100e216c57f8843022e082c28082c3017e201c4de896d110627ac15240bf9606015c23f84e107ae25ac3b985ab13be1b0a04bc7b50e49024e0018929155a1f74580401b993605440ca8d710196348c07583e915fa3b24038800300163a7c0498b051d16215422c83e3073208c46d7885316021a9413f880710b62bfc69b85810bce080400d8907097a3c6404b85070005025e6588747017e1afc323865d00961ea4797881f105605e404b409380061224580407180e2024c580407195f6000c0388b0902922c02038c0711e5e000c06c830708ee2bfc2c98b010416122432084c5160a1164429858b0e1103667648b0919362bec3b28caf032a35c4691845b15fa01c479781510196014c1f4800300162c0c7258aff0f220d645808daf0e22082c24486410472227c14b84c5160a3a2c1598835009613340908f191056207c04bc829012d035e0c5801b0395025e58283e31d163a7c5818e4b0bda13ec7538e370f320cf4191407180e22c04049cb0915f6000c37f88770e220f3410585b5154a05541a7407180062c2457d807102922c02038c097012601c457d8765195e065464d889f1a462bf47458e9f193605440ca8d71019632bc57d876500a60fa4005845b10020c3418e86470ad60f8c764865d1b5e0a5a04bcb0300e2035c0498afd09f6025c78c8b03032a13ec71b839908b23a2c74f83e3193605446b8800b019632bc57d876500a60fa4691845b0f220d641e48e4b00061334382882b062e1f4c11f825f1602006c42d83d681af326c57d8765195e065444f409788b215cc43182e08127000c2448b0080e3000c5828489160101364f387d280973a7c1f185350ad6193a001caff009a0b0c584804b14ae000c4de839908f60bcc58181bd0fda08c43f78a471186105c3b982ff102e05f4287404d8096295c0018aff137a2bec026807116061fcc58087110e9e230c3f780930bfe11641cc86c70ee60f5a049c1950096024c57d8b0900060fe464d81511ae2032c4c48d85195e1d9402986e712ca01c472680171c6e238c581856b009a1fcc74587a908262274382825f0b52002c18e896f05b23b244148333053e19bc4408daf1215024e0388b03108a000a038cb0905e6012a026cc9b02a206546b880cb1312002c1fc8d85195e2bec3b280530dce259418e8b090096295c00184591d922bfc4de8e9f07c60e640268b0905e6012a026cb031c9a25bc0de856b089e1b7c00b8b011b5e08c43388e370e9e230c46b87ef07e20efc382833d0d8e129c32885e30c2e200a025c00308b22bfc0ca89bd15fa2c040258a550a962c0c5848685009a0b0c02b847f012619645668485074601c4269884309a2165c13284170ff216841ff817700be025c19c409395fe065457e804b0a962c0c584804d0b4e3cbc1618e4d07f2326c0a88d71019626246c28d2301d61b9c4b2873d113a20d42b5800b063a25bc00184591d923a7c00e83e30156193c6d7890b0cd219742f18e8b10562ab4414825b06661f4c17785ff0f7e1be2026cb01009629544de8b090d0a192457d8711009a2b3424283cd0a020e8c03884cb0eda210c2688a7111aa23344698aa50d961cfc0aa874310b226b40498134809b2bfc0ca8afd0096152c72683f9193605446b880cb1312361469180eb0dce259439e889d106a2c0c2b58afb0eca34dc1008caf11f619a42f1800b063a25bc76480031d3e007441583e308ee100c4148daf06660de430b8ea70f321fa40b0840d1e5d012e64d8151032a35c4065898900160fe46c28d2301d61b9c4b2831d15fe2bf400184591d9226f471b874b02620b0c089872b1612012c5818e4d009a15ac4718f2f01ae19645668e8b0f52036411184c10eda210c2688daf05c6235c2ac807b0e0a0ce412f82d902ee16a41328829148e0ccc4f687d281b306541fc8c9b02a235c406589891b0a348c07586e712ca38dc0258e4d11c62c0c2b58aff15fa035c32c8e8b0f52000c098811305860134797800b063a1d2c22c8ec907c61b1c1c78daf11ae1c1412f85a910520ccc3e982ef06820b8206bc003032a2bf402583f9193605446b880cb1312361469180eb0dce259471b8e4d11c62c0c2b5800b063a1d2c7648e9f07c6193c6d788d70e0a178c4158829066605fc3cc8ea70c2e220439e890a80972bfc0ca8afd16022c24098872b0006044c1618459137a29d40258659159a14040dd88cb119212643de83a30436184c2bc876d09a2079431989df0c0a0b8c38384e301ae01ec119867502f613cc27f868681af12440c182cb041e09ec27e8522809729d457f8afd161204c439582c3000611644de839901e202ac23d804b00ae05c406c84c1107a0b8c1cd82ff01ae187413685590dd219f41ad852303ee28b40eb85608097065457f813101e23cbc23d80ab00060e641f18e9f15fa1cac16183f9193605446b880cb1312361469180eb0dce2594005831d1c6e1d2c22c8ec91c96238c0e08223098236bc171824911ae156429a81c308f602ac001839915fe2c0458482c3137a2ab4082878b04b60f4c3c0820f1266012a0e1ce8b018e0a5420a882b10520ccc3e985730b5a05dc291827309920f9c34341c1832a0fe464d81511ae2032c4c48d851a46))) (q (ReplayFast.packedGroup 6 0xf8c1268e9f0bda3a9c3cc809311460bbc2ff816900e21774315862500860cf2026cb09020a326c0a88b0115fe02846b880cb1312002c6d786a5063a0fe46c28afb102a1b9c46b86470036392c41a804b0eca32bc00183e3049a122c7648e9f15fa348c1b0856503420804189830b097e1c2c4158829066601dc764801b1b5e0fe46c28b0115fe02846b888150dce235c64d8151019626243528e4b106a2bf41008d23061612fc385882b1052002c18e864700960ccc02640779d1617b4753879900ea3c6431e81d50c5e1b3c69b814680eb2bf422c82ef0bfe05a417082c90bba1ebc291404d96022bfc0508b09155a36bc1fc8d851ae22bec40a86e711ae2bf41008c9b1a460c2c25f86690036000c18983610eca32bc1f1848b1d923a7c2d98e37009a2c0405085b31c6e36bc6b88afd1936348c57d8765195e0fe46c28924809b1804753879900ea3cbc02d8d370092013417681150b1901d65808aff014216cc71b801b00062bf41898201034215946918afb0eca32bc22c824d07f236146b88ec91b5e3a7c64d809311460bbc2ff816900e2177469b8043022901360c188370c360e341c8818b058e2364292868a80932c2411184c10ad20f12021c391103a03fc3f0401b96122c0457f89bf00062c1455680430436203400d82c308f602ac0248655000e015c0178afd06c2169426a85cf02321e0441e820f011a03ca024c01b01562bfc1618b011612010c4068b05155a01342e7840f07d9006e02485b3003501265808afb0e22010c584846500ed010e7648aff00062c045828075000e0d8402482c30caa2bf402b85a509ee3a7c6d78c9b02a202846b880cb13121a941fc8d851a6e160c37388d71d12348c39e890b0d7e1b9437a882900160c7432383c906661cac1d581fb021a00bc0788f2f0b6638dc3ab8ea70f32024c02181690c6a153c0988587043e1ad203ac04916120414026caff1602028416180ab16122c14556825b1d3e326c0a88d71019626240058daf0d4a0c741fc8d851a6e160c37388d70c8e3a2426683cb1c9603c479789bf1d92000c57e8d2306c2080439e84f712161bd42f688291d4e0ccc3cc88a314ea16cc0388e370c56189419e83651cc2398c445809f076a248c11184d5064a2b141dc87870ef9012602485b300350126584810500ed006e2b58e891a6e361464d8b0115fe02846b883f91b5e2bec3b28b050006001c57e8201195e348c101825f02a2032c4c486a50b061b9c46b841312161afc3728e9f1d4e183c005831d0c8e0f2c7648829066615941b08655049a38dc18a8625088e006c25681690bba0124001800715fa159432a8711084e10842ce867502ca1dc402640498c560eec0388f2f0092128438186350f4600dc26c851b04f1006e0018b0115fe2c140038afd0aca0d8432a871109163b2478c80930c7a3cbc0ea81830c3618bc3158eb3084e108427b801b0cea01d40b18223039a1aa2082ca75020901de03b85b31c6d01de57f800315fa06842b2813502d2177458080a109163b246d783f91b0a35c464d8d370b061b9c46b841312163a242f681510196262435286bf0dca3a7c753860f1052002c18e864707960ccc57d8765040232bc69181470c4a111c19083611c96093403b8b050c561c4c144407787761cec038822b1e5e01b417e86f70c36066c347820f0c6a13dc7a582470722108c03b41359d923a7c6d783f91b0a2c0457f80a11ae2326c69b85830dce235c209890b1d1217b47538afb0eca2bf41008caf1a46051c312844702a2032c4c486a50d7e1b94307800b063a191c1e5882906662c142458f190c7a075431785b30c5638dc3b1413180ae000c2c7847b0586093413a836d05f20bfc17581b28087010c3bb4121893214ea082c53b023a126206bc25f0316062406b819082070d9c16b40438086000a038c7350cc20ec4038822a81d71e6406ccf2f0125034623b8003048a0c1c25a84b70f0502fe74485ed1d4e188a049c8a31e32122c145407180da12ec7a5848a80bb00dc443404d839a0902011cafd042e10740b185dc803710842ce82c709221abc3b880ad0da9000e0018b09159e006c3a08195137a326c0a88d7101963b2405f80d900462bfc5808daf09120d54105880701260d1c2808d371d160e9c5548aa5094a32c403883e907e61fdc1618b031c9a1a9443888790ad611fc02b87ed12de12742ec8afd1a460554270860703b63cbc03c84b905460abc14b838f0cd2097c2d4896b10520ccc02685aa8047036405f8ec91612006c3a08023003e000c0ca89bd193605446b880cb1d3e21541f1839915fe08c46d78b010bf212944b38807012634dc57e8d2307d20fcc7458cb10c0e1a9403c864701a215ac0bc8f2f0cba0e2c662805d020639340bb809704ca03aa068ce9f01b202fc42a8b0100062c240ca89671d160f8c6d78c9b02a235c406584a507e60fa4352801b0e8234dc11885f91a46181c03c86470792024c6588afd10b603440698ec9137a2c0c72584cd0a9620ac71b882906661c140828b03193617b412f89750715041675387990fd20a7c79782ef0aea147a075c59f1c6d036657d8b0901262c0205fc003160a12245804097855e1c141e5825f1d4e183c19887f481271c4440c800280f31644239401b80362c22038ca7515b226f45238a3f1196126404b80788037) (q (ReplayFast.packedGroup 6 0x176334856b04bd014e1d98832809b089419c8559068a0bc42bc81b4809701b4114848a80931c641084043884e020c27b4041808221d2018ce89160a1bd42b18663090d00a67448400804f3a7c1f185d480471934205860e803b000c0c1850900d1006e584800b139e1c8c2e2400b9612002c581801d00462c044038027003600745848b0100462b3c40381070006002c5818aff0b1e1dcc241812312ce26fc268858112b60bfc02b8565034207e40b181cd0dbe143c1538172804f2bf442f86df04621782011c01b01562bfc161800b1606000c24187d906e60dc44ad82ff003a211436f850f049a18d4069817d050e130413e401d960a2c042448003160a002c5818aff1602001c57e801b0906015c2c7896902461dcc16181b301560b0c39584c10e7205f4175401b80462bfc580800b1606006c0018007003a002c5818003108a18d4021401d8046002c7268b011606006c0018aff000e3a2c57d8765195e326c0a880530c220074690828d1b5e1a9405086a1055e20ac584885f0e2211443c4896f106a012c2b58d3707f20014334825f047e0ccc74f8ea70b1e1dcc1f18ec90f321d3c3f780930f263cba011c01b00162c0c00184371609007600d8afb0006002c5818aff0b1e1dcc0d08b010e2202840038b05004605a4276874f0fde10643ae801d06722652011c00b1606006c0018007160a39347458c9b02a232bc57d876500a618440508d7107d236bc3528b0907820abc415856b07e6192c41a804b10be1c4422882011a6e1eec25f866904be08fc1998e9f1d4e0f8c0058b0300063b241c980ea803b000c25685ff02060a6a00dcb0900362b3c011800b16062bfc4e78afb0dbe0e645808231100e21dc2d7801c8037008c001800b16062bfc2c7877315fa1b7c0de8b01049a1244050801b0bfe1b8c01384ad10d5006e011800b160615ac7268afb0eca32bc64d815100a61844691828d06162bf457f82010bd236bc1668835037a2c0405083f10cd2178c4158983063a25bc0258ec910520ccc6b886df00363cbc1fc8d8507c63a7c0498d370f320de431f402785de17fc22c8afd00060c4c0d0800b1606163c3b98887069a19e41f0822d0295008e582802309122c02011cafd004605a457f8003095a2c145808e9f001639347448afb0eca32bc64d815100a61844691828d061608042f483f91b0a0ef46d788d7055e2c0c2b580a11ae212fc334825f1d4e158c41a8983063a25bc2d187110342163c3b985651d9206f441483331a6e0de43128447004e061c58140279e5e228c03882890c5638dc213859d134219d40e6869e80473a7c0058e4d15f61d946578c9b02a2014c3088d23051a0c2c57e8aff040217a41fc8d85077a36bc46b883513060c744b78b030ad63a2415785a3160202846b884bf0cd2097c75385631e320c5c2458003034215947648477049a20a469b83790c4a111c049863d1e5e075415483070afe18bc068862b0c6a008a00dc00b1606000c02d82bb0346009c0f6400b80162c0400d8267020a2c2200dcaff00362bf4395800306c202ac23d800b16022c2440385eb159e26fc4b385c3160a131422c811307ae1edc3c78523003a28b441183ee8037002c5808b0915f6052400d800b16022bec43b8b090e222bfc40385eb159e26fc00ec00315fa15941b08b0508b2134436484b107ad006e0058b010911002e5808b0900360e6422c87b700161194082400b95fe000c57e83610036002c29080ab0586116400e8aff0036000c57e856506c2002c0788b09015611ec1618459073226fc556825b06a61ba43c087c90c3a1e2c1118a750b66226c23a8768803b153c359850f0946031c1f382aa8017006c1cc8b0108b21edc584800b08ca0412005c00315fe00c42c7801b003a11dc57e81a100163cbc183805b081a068c0f6805d0e11002e57f800315fa06842b283611602006c5848031073211643db89bf009a002c406878b0cca19ac12186c90961002e5808aff01422c245568c9b02a235c40658989001636bc352831d07f2361457d88150dce235c323801b15fa0804691830b097e1afc02580030062211431a801d0ad61d94657845907c609347648e9f0a9e16cc1cd8e3700920e7c2f1882b10520ccc01480930f323a9c4928600809b326c0a88b0115fe02846b880cb1312002c6d786a5063a0fe46c28afb102a1b9c46b864700362bf41008d23061612fc35f804b000606842b283610062211431a856b0eca32bc1f1824d1d923a7c74580750dca3c64415881f1052024c3cc8ea704be34dc10140438006163c126842d05de17fc27684ad0b961a0416480550b6100a62ff80288063326c0a88b0115fe02846b880cb1312002c6d786a5063a0fe46c28b0915f6205437388d70c8e006c725883500961d946578003073211643db83e31d923a7c026880d08ca34dc57e8d2306c20a4c2b2820104061c2c0a3882b0c0220a41998ea70f32004437e80310006006c1cc8b0108b21edc57d8b09101a2bfc050815702be01844a089470e3a26fc26a8ac50f16119457e82010aca348c69b821b076a1d9465783f91b0a35c47648daf1d3e326c00885b3056a219471b867f051e04541dd80711e5e1b8402d8183063609cc33b80a9117d00c615a867f1c6e3a2c42984b10086124410780311e5d010e0018afd062606842b28e4b08b2) (ReplayFast.packedGroup 6 0x2c2204ec7f9161101b64428b0880a7119458440518ebe2c22024c4651611010e4078b08808324bc584403b937e2c2201ac9c5161100be5548b0880532034584400f9612203c49883c48013295c00786ef160610dc007800914ae00a424986ef1c9a05ec58189cf12e6005c71b8daf0ffa12246b886590766171c65789810196262435288e312ae08c457d86890ad6034c23b8ec907f2088c74f8aad1e3236142cc871b0d8603e45398aff11be1dcc37381670922235c0368705103e178c37a88290fa63cbc408861b060e13742bf873109ce063c15e82c5025208f2014c00f044600244e78aad01d2295c1e8848902f618745448acb158a00a40078a570dde2c0c0038afe80531664179871b07be1b0c17b8b03140e2bfc3e583cf037a257c3b988990d2a2d64248826110c209dc0c980490159003e41883b302f611843eb8afb10be1d52004c17b0012003c1d98931125e00a40608afb005e2c0c57f8035101a00ea01ac46110de00d40f4403b801e05ec0608afb10be1d5201ac499008100be0038afe8053079c00b83c6801f002400781e71606001c57f400f95fe00240038b03095a05ec230855d005e112c00780290012001c581802f0896203c406849902f615740078461065e0104135402980522bea017c009095a05ec017871115f500be230805100530afc3eb400f842600d41d181eb066900264e7817b001e1e6c0048029139e05ec562811109aa0ecc498880d1106255c5814029805221ec56583b514e605e426a8b030b3e291c18782230076045415a8461025e014c4be40299d920024244800f0f360fe46b889cf0b3236146d7817b0052088c40782f7101a220c2ad8b031c9a38dc01d856b12ae1b7c069846102fe0ecc744802f195e260406589890d4a2bfc69b85130dce235c04e830f0486062436384dd07ea010c7978e9f012d027615a8857123604bc113808b0bf617d44be820f091e0af416282050d1500be0178afe8053003c42f8754801308c44e780e312620024232809c8013038c498817b019e2d14118800f0f36273c5818187007605fc2488029001221ec53982db0fa2077c1508223025e022c06f80e10bf62d5c2fa83050d762bfc26b81d280532c0c0bd80cf01c624c40c3856b1b5e003c3cd84891ae203246578981019626243528e4d1c6e238c1fc8d8501f21b9c46b87050bc600ec229831d12de24a474f8bcd0766033476482310d12273c2cc816700da1bd401480e304622a2422540299052135419982230302039401487988303012c79787030d82186c183835f092e1c6c0c085970a2d059e75a84db12e214cc49c885704dd03e669b851281cb17fc17785d30e29038e08e89cf0462062c0728acd0c3a05ec06680cf0462003c3cd89cf030e038c31b84630aea232c464809d022a098410d8011098a0794172883d01c2028c07c81670609062e58184650139061e4e7855b002e086c15f870c81c7003c3cd84891ae205ec0648caf1302032c4c48d8507f2114c6d786a5063a25bc72689cf01ca2b34565861d019a033c76482310d12166401d817f0922061c262815f0312077c071817a830f05ec01d84910ad638dc74f83f91ae2029c0f28703107a077479780a31a420c14085816712ee1b9c1cb815f11ae093c55580910a66061a0c4c243058e2bfa0c3ce89012d03960bd8b450462003c3cd8489139e16fc4be8223101e20344bb88830ab62c0c01d817f060a06dc24880a310be0adc15687d101ca1ffc12186bb0c3209d20bfcb03022a1b0c46f400f82f62bec0648afb0912273c0bd817f147e061c46588c90746135430e8acd15fe0b0c380800e830f2c0c3998afe82ff05ec53a8b03079e2bfa0bdc00b0cb105e658489cf05ee13520bbc67303c905ce178851081032c0c2b58e4d1c6e0fe446b870504be35c425f80811102154417a41578ed62c0a092c15715f9010610986b1031a0104197400f95f6003c06480ab024a1512093cafb0192049c304417187462c22053c21d014d059615881630aae1a4443f416182d605a4449415f84460f12062c259095e056c1a986e903ca031441f413185620684258841e815f04c40574157856206840ab81630f99055e2a1830280ff033403f83a50cb22c12010c019003e00840db41558f4214b20a4c3fb028f2c0c2c787728143295c0504135814225b2098c58f070d04b63768b0282472c142fb8255025a0f6a08ccaa5161104565358a5d0521043658284590e821d241cc83d6820f2c242dd85b70446040e30e8acf0a5102e605c8b0881ff0fa418040b9959e23d2059cafd0aca19b2058cb0115fe03fc57d847f016208c405980b104621f92059c00b0ff202e2058c0ff15f611fc0588003019224741d98354816303fc57d810301fe2bec23f858f00ae201c35580b90ff21f6c05880b315fa0a9c0fc85650399040e00583990b8d03fe388881881e726fc26840f19e5e025a075c3990e19034e71b856b0632192a068c0cb07d2250c22a89508097228c33083e5009608aa054cb0505ce0eba050cafd056215e429e8676813f2bf458988690ada0722041c091056e17f412a40778e522c0200dc077160a006a03bc077010608c442a408380ee2bec3888b0080ef2c0442e8b090ffa178203acafd056200fc3624071855e24ac3d4406d8ad6193a034c45f004d0186580872915fd)))) (q (q (ReplayFast.packedGroup 6 0x15bc013404b802a011c14f804b0ba61854177846f07aa3cbc21f80a7012a0762023ce8b160a19bc440810d097d00b60098b030dbe2c1200ac21d028d004e006818715f900360068a55160200d43428003160a0244009845d002a1d9c03683db107e0bc44fd802d02e21db4368878115f6011c0068a55006a000c58280910026005422e883f05e201b446d82b1007e0cdc3f140478f9e1d52016c00d118a068a00ac00d002a23140d14015801a295401a8685000600fc582845d05620244009841508220054001857b0345005657d8047042a2c14580800d14aa00d434281710006004c30a801501222bfc33a802d02b6079436d84c511b6233c520402d80ee000c01f803514aa0ac443f84c500d61fec0e289270346077419684630d8600b4220883b06d5011e0f4821b0f1a118c36188cf005a213c58186d908820bfc36d804706d62bfc0aa8063065a2372035c03514aa063c46787550f9e27ea031cb0502c60d4c036868d107d00b600188c10259005601a8003160a004c006845d019e133c460844d08ee2c0a009c39916090036582839916022bfc6d78e37001a392c0308d711606000c30a81871a461e7c065824b07d21a9447180ff1a6e080400a8b051d920ac423480910026048c031803f1d1601fc65788090b2211cc3d987050bb600b426281110de201cc36c897903560a0436680fd021e050c035402d806a2c0c7458b05017212fc2f685a9105200b43b68029008612640dd402d9d1617b478c881f160a009c14f4015801a2c0c0018b05006a11a4171877508c5004e001800d16062c14234801305c61dd40c64013960a000c234821d01ee00345818187018e018c048803f09821b64481897900261c7c0878143080a00b41078aff011a10c41ed85fd013d004e00182b1007e033c07e400d88ee000c0068b01160a00d4009803f012211a4158808301fa033c00a814d017214c40378003160a00fc030809108d20ac404180fd019e018c063800d002621f41048035088605040a2814d010e2c140b5815b02e6079419c82e3016a0f72043c0b1121d01be0098003001a2c141048b01007e018404884690562020c07e80cf002a053406380e900c600d4052816b02b605cc0f2833906e20dd400082e3050a01bc1a1877503720b4c1218087018902960018469007e21f41048061056202443e3841b04b2243c2fe8281053a1dac0378251093d021e11880030eda05c45208193014a1cbc2cd401588d200fc43e80610562005419d4083960a1b7c06e800280df11a401f887d00c20ac4254806b122e086424880830ea500563e1815b07861dac4874013800600340638015002601841588b05012211a401f83a5019a21f4043812312f203f4037810f08fa0ce41078219027e01ae2b68576801b2c14068800d002601ac23b882481a3031c00180e502b603440f2803315fd03a60488469019221f44bf40e584462c14001803500c203941d9869110fd039606380d10006087412e40d180062c14048846905c60e841ee876b06a5031e031800300c20ac4582809102c6031c580803510fe12cc24d80e502ca131436883b30eda0974134883c818f018c581816300060ac401a87c708c502c657f8595028a0d42031c06315fd01fe064885480c701fc582800308d20184031885307c63a7c0ce819f06763b246d782011ae238dc745884102c602840c68b031c9a09742b589190162034c1cd8caf1b0a26042918d3712a2034437386a509e6235c078407f800602140018b0508d2249c0ed80c705c606340ab835280c701840018b0105622c14048806302c600d407281df0ed9018e0ce819f00c2000c582833b05620244234803f067e03dc0318b05033a067c19d800308d20b8c0d8822301d1018e26081e50db206ac4bc812300fe03f40a1820f00c6043c09f82190272069a0efc4c510fd03de58282e901ee14720d8c19d033e01840018b0506760ac4234801505c6076c41f87c10ab206340d88933160607f448741dd833a067c1b380030e1a2c0c231808503b7000c234867b124d06be6d788d6828f1af4260404f86ea013c1a282350efd04f61a9820f00da041a06fcb0508d20ecc03b809102461c8430a81470292083c1a988fd0bfa14a41fe81af02d6186409e80df02d9075e57e81630269074e57e82b102b61faa0b7c285049d05b657e82b1034200fc2b2858482cb02440b28b0881f705b40b780fb16110206030808083970e140014005803600120e1c449161104c60988afc820b0414584401d803a2bfa0dbc07707e103ce0798b08835f0e9c0db40b181622c2208bc1af022d017602e85ec80eb2bf403a895283831c443f74173843205cc1a441b785e2251441f40c3937a030a0dacd3715fe01dc6b882d082a3006c6b88c9b02a2032a004c0091611040e0818b08826b04d4584416182c22c220d9c69b161106be5678b08834724ec584411f823e2c220cdc1af161106562428b088023004458441918a0e2c220c7c3df161106364b68b08802f005c584418b872a2c2208ec11d161106264058b08830f0bcc584414d829a2c220c0c883161105fe3108b0882f322f458441678f622c22097c31b161104a63838b08822b0ed458441118e1e2c2207cc695161103a634e8b0881cb155c58440e392762c22070c6ef1611037e4cd8b0881830c4458440ad8ede) (q (ReplayFast.packedGroup 6 0x2c0428087110fe62c1422c85ff05de15742a4802b000600442a78b0100161fcc5828459003617fc177855d15fe014c00b81c114ae1d3c43181990a061d6c0df863902d613bc3ae80b70671014e00180110a92153c0058b010fe610b4582845915fe12b42ff82ef0aba2bf41b0816900a62bf400180110a92002c3f98b0508b217fc177855d15fe01540128037034a07e41a6844300c9014e14d833b0002046c03d820f0cea10640e680f880572c0c0a986fd010206644f689f513ee242407d837b02e2184c02986390cfe017c03d863302d210640154087806e08bc33a40818076002c19f872d02e21db2008c00b0fe62c14422801080ff000c57f81a100163acc75a8427087a08ec4c2842f0cea05d420c84350486065a024ce8b003601041fc803111ae35c464d8d370c0e12fc02e8d850eca0de4764836880232c0458186fd00361c44008803b001604a4516833f033635c40a884330082262401883f912ca0c743298e4b1e5e1fcc7458daf11ae1334031807f15fa0124082407f803601041fc803111ae38dc3828ec900161fcc7458b0515fe36146b885230ef2097c00c88290cae01fc0018565160a116457f85ff02d213d4341842d053501fe0498369067a242c2908412803b2bfc00582430be5004600587f3160a2bfc020833f000601fc581845900220074580874f15fa0d842b287270a1213cc291885307320f5c10781b3044614a200ec003001601fc581801114ea054c1ab80db11922c040018aff0b12002c3f98b05008200ec19f871102e2210c160801d0fb622442aa401195fe000c0d08afd1602071c0828711002101fe00587f3108a2c12039cd7101ae0172037c1211611013e12d8b08809b271458440418c1600e63888b00806300c400d8d71007232c43d68d8480731b9c40a8afe806300c457d801b1ae2326c69b82b90b061b9c6c28aff0586000c58083630dd6331c66287850d5a002c057803b067e16e41a38039160200ec005834706c61ed4411879505b500e650d8589030600e400581010212027201cc0bd15fa180c3d24031803635c464d8765057100b652b85c8804735c46c283f90059007e57e86750261006601185a91609003e0378aff001a000c167848900122bf4691824b0ef6080401f882d0cb2006400f804f001a2bfc001806f00121dec416800f15fa00fc1678a75093200a409a81cb09aa04bc17881ac803f2c0c00f815f08c2013457f80771ae2361437381b513120fe44b28e371c9a238c764856b00060c643a58f191a6e00341d985c71b5e32bc02588090e0a12fc2f1807f0062220440f88290c860a7c0138e890101007e00c800d15fe000c0378009105a2bf401f8489059e118400f8a7503ae0ce40568344803f11dc0018461010a2bf401f82b1037a007c19c86b7041e0d141a482ff0af20bc44938038803f2bf403586c7124e07840f188f88033003457f8077000601bc004877b0cb23a7c71b83191ae2092c2448d850dce06d44c483f912ca1d2c416800f15fa00fc15882011a460b3c69b8019003e109c08383b30082171c7648caf010a20240d783bf00e600344168aff059e041c76483b3084e3a7c78c8e3700ee35c411184d5115a36bc25f839f0c3e194437a881f10521f4c14f8f2f039e0d7c4528945017d01ce08185290b9a135430d815b005205c4797818104262c0c72681e50ad611dc046404f801a2bfc00180090ef620b457e803f05620b3c2308a3f080e24fc178804f00e62292027c00d0012092c2448aff00ee35c40c48b03000601bc32c8087037a118457e803f009e083c6d7804b09ee15ac23b8ec91c9a3a7c71b83191b0a1b9c0da898907f225943a585290b9a186c0ad8f2f0106023617f8915012d021e57f800315fa058c050840680df01bc46280e2810700cc106406f80de0034007c82d001d01fe2f1853680f3022c0b7406f80de101c52a4073940e088c26a40319d3e20ac018406f91ca28ec4638aff001a000c004817109aa281c3bd817e80d72bf40b1895c80c73a2c58283e3071d012e6c28298805b1b9c0d74013960a0e84054400d802600340c58afc8027004c7268b0300062c1457f8077012235c40da8d37006a00346908afd1d1638dc06984690ad62c046d78ec9005a0ecc30a88f11e3232bc085880907d21a9447187a90096131405c8d8507f21b9c46b87050bb6097c40f85a910520a7c013866f0eda220411184bf0e921d042a387ab1e5e1d3c0c183091175012e7458013160615ac71b8e4d1b5e06d457f80771ae200346908003160a11a401683b311e232bc08583e90d4a238c3d486151e323b24069804b160a000c2348aff00ee00b41d98d37001a34840098b0311e232bc404810b1b5e35c4086807880971c142ed825f0b52012c582800308d22bfc03b802d076634dc0068d2100262c0c4788caf10122bec7648daf1ae20644023404b9052207c14f402d801a2bfc0018b0500ee0244009846916023b246d78b030ad639340698e371ae206d469b80351a423a2c08b8d8513120fe435288e30f5200b406780c9195e042c40486e711ae1c142ed825f0b5220a4199804b1d16004c581856b1c6e39346d78aff00ee06d401a8b01022e262435288e30f522c141fc8d851ae200346908003005a0324657810b0dce235c382825f0b52034c2ed8ec910520ccc26285ff053e) (ReplayFast.packedGroup 6 0x12ac08d4023801e2c0200ac00308ba00cc158803f002a088c10e84c106760b8c0bc80230342159402686290eda170c30e889703a219aa011c00f16010056001807701222c044bd8015001e000c03b82b109520c4c22e803306720dc41b980210b9a2c4c0ad833b0ccd0056001803f00660ac40118b01001e000c03b809112f600fc2e0800308ba00fc2b2822f00ee0134158813305e20054073820e8047008c0d084c30266074c1b0879d067605da011c00f1601008609d80028037088c3e284c0802f000c22e839912922bec376823100a100560018091050a14e40104011800605a415888f300f2088c077400b9c9636bc0398d371011001645b80448007000c0088afb15fe2c0401d800b067e0094280817b160a11642a0802d15fa217c52b8113000a29d40378023043613a43d083830c722424171831e800b000c0088afb00362bfc0bd8d7102a2326c69b8583004a36bc1f983e90d4a00b400a86471d162bf400b8e37052a018c0158cb107f2001401780191d9220a419982c30aa62c1422c8b0300ce220423f85e50886189c034846d0d460362017c17b1d1601743ab8e4d0b6638da016caff00222bec3958003004a154c2a785490c7618d40bd8b0508b2002c08982c30d66106428281e506760b8c251883f01da083c218842b03e221a40c2851507562c0c08f402b960200ec005834706c6099c4d8402580222bec0bd85211609008e58080290086007653a806e802b00c41fc88d68023004400a8b028023004400ac01515fa2c0401280290209004600587f300220e64582401180160cfc0018011160200b439684c5003a005457e8daf0fe62c1422c801b1ae205442198041131200c41fc8965063a326c69b85831a42181c01186471d163934157806315fe163c2b5802b1e3215042a981950e9e18cc7648e37103e1c1412f8019008e20a406c8183008a1372016c00300220094580801d002a2bf442f800b1b5e1fcc5828459003635c40a884330082262401883f912ca0c7464d8d370b06348430380230c8e3a2c72682af00c615ac0158f1915fe05c41098697005e006418b85410aa6153c00b8a570c663b240a78829005a03641b48881000a12fc65781ef07360262016caff00062c0400a8afd00822694012817110be131c00e858f030600b401b81f315fd00de022809a805f005457e8b0100161e5c01281710e2236bc00d8041193634dc2c180230fe63a2c57f83f904be017438280051c6e32bc2b886990ea2234c1db402d802a2bf40018b01004a05c434b82130016217c57f87f3160a0f6441781e5005a1ad2012cb010e2200543ed8afc803b1c4400a80d515f900560158f1900161fcc7458b0515fe006c6b88151086601044c4803107f2259418e8d850006326c7648201003a088c10e821f1b5e00e446b87db0c8e348c38b890b0d7e01c4031881f006e000c008800b067e0074111863b0fe62c1422c86350076210c01c87db0eda2bfc0d08565005e163c00a8025010e023c218886d00d9005600580110fe60074111833f160a00ec42180390fb62bfc22c800301e606842b284c1002a0b8c047822d0a9e1bf403582dc806f2c0c726803700ba32bc00c8049105219fc06c83d90f4d00de001801100160cfc00e82230c761fcc58284590c6a00ec42180390fb603cc10e8aff034215944aa82c300ae0eac00a87b90fce023c11682330852119a017c6fd00063b2400d81510082262401883f912ca002c3f98e8b003a36bc46b8d7119363614111833f160a00ec42180390fb61c5c48586bf00e217b400c88291c962c0408a89b3115e00ac78c8433063a191c031881f15fe0d8422c876d005e046407981a11c6e03dc0a98a7507020c9402f8327051e01ac19e820f06d208842ef807b01b213ac0b5812f05e228e450989fe803b2bfc100800303421594764802b1e32002c00887f31d162c1469b801b1ae205442198041131200c41fc8965063a36143b2803b067e122c64d8b011b5e1c4446b8647003a13142fb85fd0ec202041d984590c7600f4580801d098a02040958b01003a131404086b1001626cc45787f3160a116400187110aca00da01ecb031c9a15ac2c780e7055e018c40f803d15fe016421a81fb10d21d4c2388848807b00f42e88080807b38dc07b87050a1a097c00c8829007a015c65787bb00fe06dc440836901b218f40ea862f0c5614ac691874f125900f65818aff086a07ec434875308e20ffa01bca7506ed007600580030aca00443f98b0515fe006c00e805308b2153c37e86b30ab20864171803d006e079458283a50111014e00587f3160a006c16580031606039c22c805315fe000c5818b010e22068405d84df04860c3a029c853041d007600587f3160a000c189800b00221fcc582801b05962c0400180530c760a7400e8b0100062bfc0d0803b0016148c05d8a2d00aa165c27c80c080ab000c57f81a116021c4420c8243061d00760a5805500162bfc020803b067e000c2cb858902ce0d74060818514560074349405594ea1394001800b0fe62c1422c89b3115e2bfc0d085d700b210d4429867480a7002c3f98b0500360b2c580871100062bfc0d085651606163c1b7833907521064121830e80572bfc00184ad001600443f98b050bfe1164216802b035215342e5833b0f720fac343402b802200ec005833f0006))) (q (q (ReplayFast.packedGroup 4 0x20a43ba809301c21db4013401b960a005c02d800c802f004400186d90436003400b8499023a074a003c003019e033400680070535000658080110006032457d8847008600a400d86d9000208c42f7873706f5006e0088b01108e00a4021800d0932005e00880031036074a00ac0611ae1004e0028e4a80232c0c002c00515fd001e0098002800b00140078b00800b000c0088afd1602001c582801701d61f9406780850a9e00141cd86b50fa208dc1218866800b000c0088afd1602001c582845d10a603ac3f280cf0462005c01d858f010a153c2a9839b0982079435a821b02fa05640028043003a000c582845d10a60e6404881490ee6131409e80de800b001445b88ab041d00460018011004600fc2308565068a0dc40d0804d160200545828007039202cc092882d0146041c041865912e620f431a86f28023000c03b8015160a00cc1588011050a022c05186590076006c0614011800600440118015160a209c41680e70cb200ec00f8567140628b4291820f0a7e009200fc003002a2c140118b01000e007c0e980030066008c00a8b050cb2009415f854f0e19009600182f908ee00cc35982bf0106102407a88b88023000c0118077160200545828007006612b42af804d0022009400f40118006004447988210146006a012c32f057e) (ReplayFast.packedGroup 3 0xe2413181370a621f2431a84228027004453a81c28017000c042800a801b000c0038afb024e0b0c055804e801700040018b010022002453a81c300e9001e4168001800600340038635160a000422e839908ae0df423c800b15fa0ac44298aff034201ac0b683610bee1602005cb0100062c14000894b00162bec014885f0ea9002e08e807d0021001e000815d1609000600a801300c20014001801116023b240648caf1302032c57d8daf160a11740068e8b000221dc57f8d371b0a262428986a501fe012c1578063000e3c6440f80170742006c797803b001616cc008400b9c6e0b8c38281790dae2bf4690800b0032)) (q (ReplayFast.packedGroup 1 0xc00880350172002c15888270342002453a80130a8604941268461109601ac01f8565001a0884010810711b61f7c0e4834502c20ecc51c8a2b03fe) (ReplayFast.packedGroup 0 0x800f1601000657f8b010002000c0048afc800700045808007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0040000000000440020000000000400000880240004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0040000000000440020000000000400000880240004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0040000000000440020000000000400000880240004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 87, 91, 114, 157, 170, 174, 218, 229, 231, 235, 250] 0x40008a0040000000000440020000000000400000880240004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
