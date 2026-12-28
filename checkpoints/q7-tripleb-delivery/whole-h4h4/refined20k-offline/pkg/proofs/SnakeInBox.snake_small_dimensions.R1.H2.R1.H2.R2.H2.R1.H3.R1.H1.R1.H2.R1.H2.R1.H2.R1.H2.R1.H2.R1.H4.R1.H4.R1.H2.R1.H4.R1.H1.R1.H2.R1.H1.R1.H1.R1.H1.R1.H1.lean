import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1822844f821)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43d875) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3446784f)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153876)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623445883) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1e22c456891)) (.fork (leaf 0x1aa15429815) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x87)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee15c29817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xe615c29843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2344580d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x1d22e454889)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0x1021842e859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca592)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x154878)) (leaf 0x17a2b44682d)) (.fork (leaf 0xb615c29843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1111c7)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x110197) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f871) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x185703604)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439863) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10f18d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19226444809) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b435865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1c629c51883)) (.fork (leaf 0x19e1bc2780f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17def42a6)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615429843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1622a453889)) (.fork (leaf 0xc214427811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x184f022aa)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de344678c7)) (.fork (leaf 0xea1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101df)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e31c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f19b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x1722a452889)) (.fork (leaf 0x1a214427811) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11718f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e871) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1568fc)) (leaf 0x1822c456891)) (.fork (leaf 0xba15429845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da374688cd)) (.fork (leaf 0xea1b432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2444788b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10817b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1c22844f821)) (.fork (leaf 0x19e17c2780f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x10d1bf)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c23817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1538f6)) (leaf 0x1622b45588d)) (.fork (leaf 0xb615429813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x15229c52889)) (.fork (leaf 0x1a214427849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a31461845)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1622b448831)) (.fork (leaf 0xba1642a845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf616c2581b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1181df)) (.fork (leaf 0xf21d432855) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1558fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xe615c29813) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x104151) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x10f1c5)) (.fork (leaf 0x1021842c851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3345686d)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be344678c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xbe15c29847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1548f8)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe616c2b853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ef)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1622a452889)) (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1622b454831)) (.fork (leaf 0x109153) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(bitC h 40 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xae15429813) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0xd219422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x104a07) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x168eca29a)) (leaf 0x1662ac51883)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f8bd)) (.fork (leaf 0x10915d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e62ec59893)) (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e6f52a6)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10d1ef)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1722a453889)) (.fork (leaf 0x1a21842884f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x10a16d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1857032aa)) (leaf 0x1822c4568a9)) (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xae15429843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1121df)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x1722c454889)) (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842f851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1bd)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xc214427849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1887092ac)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1742a853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3446688d)) (.fork (leaf 0xda19431845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615429843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1a432825) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10a17b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a117c22f17d10db64d289a717f90da64cb8bec86cf16dc63585b886cb29d452a436397d621fc5d3889e86c3103c5f6435f90fe2fc21aec1cd0dad0d461a9831c869f19e45f84349878a0efc0db434797da06f417d893913390d162c785970172170c0dd434197d2068431481fe86772fac5d4889e867306842d8433797e221dc19acb8516d90cce42b885d05b90cbe194826106310cb60e18811106e202a195c25506390c9e18e8c59062d0c8e25884ad03750c861148be8861b2dfc5988bc8861300245a08b9f17a50c1e5b88bf085ff2f8c04d832902250bf655c8abb03710bee4d489a303790be629e868085e729b453b8bfc85bb288c16e42eb94be29645fe42dd944e06f216dc147029206ea16cc45308a206da168c99b17d90ade221843f036d0ad62238445036d0ace20a841b03750ac6835907a841f083c76f42af841e3b72156c20f1db50aae1078ed88553083c76b412f825e37ca153c12f1be10a660978dee852f04bc6f64295825e37aa0f2c1e51bc90a4e0f28de2852307946f0428983ca377a141c1e51bb9079e0f38dc68503079c6e2427f83ce370a13ec1e71b8109c60f38dbe84df07ec6b1425383f63582128c1fb1abd093e0fd8d5c849b07b46a041f383e634c211ec1f31a5d07d60fa8d2283fb07d469041e99a2607f40f48d04847707f4680423997c21da211bcbdd0ead08d65f280b30467148409c423194ea292a111c44d036d08865f6862704370e942034083810606da10bc1c10f1a1e1a10ac13d17c9083e76980011da9080645688af116222cc0de89bf13862ff20ffc22517d107de5f28139006e04fa0f8cb3d17d207be02d8bec83d72af455f81b883cf36ec0e18dbc83cb37646ed81a383462fa20f1cdf51bee07860eb8be8825f379c0e38de88017002c6d08d90801707fc09781fb1aca07e46ab81f71a8e07cc69b81e503c6079c0f581ef03c2002c83c9077198d002e0058cd483c3078467141ef83de33b20f5c1eb19f5079e0f38d0a83c7078c68d41e583e234a2097c1fb03f207b40f981f51af235ec6b38d691ac6354c6aa8d491a8634c4691812f03d207946818d0519fe33cc0ba8cf0825f344c686812f17c907fe6bf8d8c83fb07f467781bf19e107f60f28cf283f735640e28d5a83f307b40fb8d4483db07e40fd81ed03d2079468a8d171a1e340c6828cff19e605cc67841fb83ea34920fcc1f31a6507de0fb81f503e2349a0fbc1f31a6907d668e80031a3d07ce69581c11a5907c60f181ed1a31078e0f381e31a11079e0f581e719f107ae0f781eb19d507be0f781f120ee41d466241f18016334a0f7c1e119c107b60f181e91a0d078e0f381e319ed079e0f581e719d107ae0f581ed20ea41cc66141ed801633420f5c1e119bd07a60f181e519e9078e0f381e319cd079e0f381e920e641c466041e98016333a0f3c1e119b907960f18ce503ca079c837906d1979079e0058cca83cb078466c41e383c60794838906f197d07960058ccc83c7336c0f0cbdf19ad002e5ed8cc880130024644800a83bf0024643800a839b0024642800a83970024641800a8393002463d800a800f002462f800a800b00146068006838f00146058006838b00146048006800700146038006800300046028002838700046018002838300046008002837f00045ff8002837b2f845ee8bf883772f7c5ed8bf683732f745f08bf4836f2f6c5ef8bf2836b002c5ea800883672f4400541b192a2001a0d7c94f000d06b64a680068357242400541a9920e002a0d3c82b000d06964138006833f201c0014193900a000a0c6c7b5000d06263d68006830f1e0c00141838ef6001a0c0c779000d05ee3a3800282f31d1400141778e86000a0bac73f000505ce39e800282e3001c39d800482df001c39c800482db001c39a800482d7001c399800482d3000c398800082cf000c397800082cb000c396800082af000c395800082ab000c394800082a7000c393800082a30024390800a826f002438f800a826b002438d800a8267002438b800a825b1c4c00441258e22002208fc70b00110466384800882171c0c00441098d9e0022080c6cd001103fe296800881fb0eec00240fb8772001207cc3b7000903de1da800481e70ecc00240e98762001206fc3af0009032e1d5800481930ddc00040c786ea0002062c3710001030e1b7800081830d8c00440bf836e001205ec1b5000902ee0d98004817306c400240b7835e0012051c1ad000902860d58004813f06a40024097834e0012045c1a5000902160bd8000810705e4000408182ee000203fc173000101f60b8800080f705bc000407982d6000203bc169000101d6065800480e7031c0024071818a0012037c0c3000901b6060800480d702fc0024069817a0012033c0bb0009019605c800480c70204000406180fe000202fc0770001014e0398004809701c4002404580de0012021c06d000901060358004807f01a4002403d80ce001201dc065000900de031800480630184002402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x70c0e7819d02f900260048bd28ba7094c480432b86520caa2e6c4a318d61292048c0e5038202bc21d825f0121085e3e38871042d050e5f280450076050a250c4a7184612822e4c315188e0c6207dc0e901f6164a2e3cbf10cfa31e433c45bd97e219fc62c8678827b04f40a040cd838a03322d7c67d17e116b633a8bf08b57229c5f545a991462faa2d3c8a517d516964508bea8b4721545f3446b88d62fba2d0c0011231167e4cb8bec8b3b077c383411382262f8a2cdc1c50f6d16665048bee8b1b28145f7430994f60c221bcc00106f116265038bee8b0f000c3c04585933a2fb22c1c1c302f911a62348bee88db11b45f7446f88de2fba239c47317dd16060e388328afb0704043410d821a2f8a08bc11717c5043e0878be2822304445f14115822a2f8a2bdc1bf006508ae1158be8877b00141de4227844e2fa21b5c1c310150af615e8bea857f0afc5f542bb85762faa003c00706d50b061608bea881310245f64577909a2f9a2bac85317cd15b64278be68ad7077c5e4441188222fb2203c40717d915a65b88bf08acf00245e9456596d62fc22b1cb7317e114ce5b78bf089572db45f8413b82762f9209cc13917c909fe33b8bf084a307043c342478b9217345fd41f58eaa2f9a06bc27f01ae36bc6d38da517c6053c5f240d784a2363c2998be31afe360c0fa8d6701ae35a2121c4a3064612bc2558243048e2fea2b0c3d307b206da2afcbf1174e21fc161455d8d8606840f3455b81d6039c0db454997d207440cd81fe8a872f941ad8055027111d621a832308e914e62a481b68a6f00243768714827f04fc5f2440b97da101c2058399009606ea274c4e91a2109461288d98875f0ebc81f4535875e40f2299c2511b3513262648d3c845308a46a6453197d602cc1ad82b8854b0a8461d82a48a5f3d0c20e8f448a5b39f445a8e7e8a533e145148f868a4739f445d8e7e8a3f3ae41298eb68a3b3a2c7468e7d1cfe39c462d8e688a333d0c4d58f448a1f227c5f5450d97c6043c614810c8a170e942dd4507834216e203cc07900ee07fa282cbeb05820ae42dc806908c1017602e8be489fb2c8458544f989e6140c52644bb85f612ec0de44f181da1bd418f422d845a2fa21b9cbf106e62ff45bc8b6e89df28945108bfc89db0e1c2e1859288ff2f8c08b8c110225103636182b8877f1d3c4b34359906e20f40dc425386b22f92126c27704ea06da0fdc3bf17e107e62068bec83db20fc42081b883cf18dc23f41e5837e1d22042c085019206da097cbe5042a308c0a1411b895e12ac5fd40f59e8610b47a2400b89da13bc09781e503e6375c0f38253049a002c0f681f903f636dc6dc8d7f0236359c6d28d3901ea2f8a08dcd411aaa13c46b38da51a92046c5f244f19ac635446b08d771b1236446ce424d849a35c46bf8d8684a735fc1298d891b3e002c6dc44ef83c63802276ce131c050a060f18dfe83e70a0427682511b3e07cc1298d8a89db36d41288d991b2109460f98d7f1b0d07d60f48d6c83e707a41268d7283d3094427684ef03e607d427481e889df132469f44ed8452353a274cbe51a1a017468744e39d8a001c76344df9dfe001478044dd97ca3ed42938fb289a7403c5949010875f0ebc81d868f20710ebe1d78bf08997416c0ef905c84df418c004906484a709346bb826f045207e46a9424d84a6132c264824c899708a46a844c99a722f8c04e8d3a898f3bcc1d38ef085730ae45f542e99cfa0ba473f44c597e20dc45b542299a9202d46a540918122021a112cbf116e5025e5f48225012e08a2260c39f07a60de225dc92712dd12e65348a6717f912a600083c707020de2247c0ab03750b0e5f88b6a84471124111429f85862faa032c06500d20a7a242c67b17e112065f88ba515662daa23fc3a50b6111e65558aad037111de4288be688e3015c203425784ae09640db44678d2e0b34150446584b2021a02ec05d17d1118e29f859108c3170c2e281ba88bf036406e81b688bb26f44e381bc88b7280c5f744598d161514340444f859606ea222ca33146e06f2151c29f18360a8a221c39d0b8610fe2dd8c3f0b690ee621c83b8887b29bc53d8bfc8867050c0de800505b510c63e38a4a8857218442e8bfc884f217c4328bfc88372fa45f683df0c620ecc20382250196025c0dd43afa07240ec1d78b8717dd106655e8b0a882f248c34f846a881f30f4115440391822ff21b7cb3d06dd00d601a8be288032adc55a81b887ff102c5f643fd9c62391a1fdce7d059e39fa0a0c14117c90fe65058bee879314f41e4437397320dca1fbcbe9045e30fc19043f597ca0d4c0a141cba046072c81243f39f0a12cc7c343f197ca0d6c0a143ef82862f921f6c4390cf104f65f28c21027902d605a8be487d73d847b843e99f7e07247e043cba08a0f2a1f3c68d0cf10f965f2835302790f8e63a867c87c322a45f543df97da18c420543ab8756413a1e5c3ab20990ed61da8bee87931a2c33f43bf8cfe314c33a43bb862e314418941a797ce21440d3884e87731a2c33c43b78d2219ea1dac46f18ca11c21d9cbe90c620c821d8cff50b8e3fda1d7d0390d4240ea1d6ca2d17f90eae82481cd20950ea65f4822f187e0c821b7cb2706dd0dfe593883b16190dee443888503710dde17e8b6a86eb269c595896886e72e8c5fe4371910622040dc436f9566)) (q (ReplayFast.packedGroup 6 0x1cb648e85a08e573fa47fc47299c5609247164727832e17141b347259cfa22fc73f46938d260d72391cf791f1507a66bf81e8856307d408741fd856207d40fe47219e423cda38fce2b10b638b201fc113007e043a38ecbef012a12c41da44c39f0a130c7c3471b8b6a31a42dc471997ce205c42d85748e2f230c0de438f97de24b45ed838e8e2b2c9c5f34713811a0a92388c6c50d6a14ca387ce531cb51c3634686808e1726a4359470986a60c5a383cabd0e01169e73e88c31cfd11167c284451f0d06962d381a50a1d002659f80088e0b2c9c5854703874616c2380c91f0b411bfe31c8be88dfb0f5c1e881b684d709a413581b68df7097412f81b68df3029c06646eb8ea62ccc35846e7809a089a372cee1071a3b8a36dcfa70cb63ea22e0cee1125a3b8a2dfc5c10b7d1b4e45686d28db306f425d892702c7322c4b6415d9b4e36940ae816303751b5e1d1843e8dab2f941a981388da722cc5fe46d19efa3e3a044c0890af91b3e0ea8312830315b40c085748d9b2c6c5928bfc8d970d6458546c9a03218e480d45bf8b7e2fea363c93f12422aac2d046bf916206f235cce5b1ce115de43185768d671d4c59386b192d232944b546af8b7e18842dc46a991621e6c2d341839256259c0c1896e8d4f2fc413086a58d2209fa298cbeb0d860684298462b8c5618c42cf42bd857a30f415f46a18d6a1b142b24567967e159a33ac68b0ce91a765f78389095a11ca327c2fb117a193a34bcbeb0592065414f4417882e2fba34ac51701aa13aa347c34b063d1a2641c883503711a163a781e48ab3150429f81b688cb2b042ac8bf081b7113406d84648cff2fbc3c68b9317de24ac22d467d91c220ec46d467b8d421a2c299467984d205f233bcb8309550a7e5f582c1184e0a7a207cbe9081e0c8233ac6a1095519be41d8b21162914e62a385388cdb0e8c1bc43c987922fc2334c38306f115562ab8555036d199e04d846a8cc303b428b84ea8cbf20ec5938b0a88cb02c4046846489fb20ec27e465d97e22e0455484aa8cb7140c5358bee8cb30f6c1ee81b68cab2f8c0fa8a6514ba043c329c09b17dd19465578ab10371193e1b688b705f519367c78f9107e63de47b18f6888b72fbc52e845a861b170435585ba83bf298c0ef88eb0619192e5f18117183a0442304c095022518167b38f7a8c073d9c7bb46019e8e3d6a2fdcf1d1e65138e78e8f3889bf138c26f452b9d063a5a28fce831d390a5614a8e6c89d3395c73644d39cae39ca141c2831c8d131e7048e2281b3036470e42a99c123872144c23d0c123d2211ec23d0a3e3cd211ec4c7047a0a241548ee8898f131c78f423d89a608f43028eae89a7132c3018e98899713243008e8489930a542fd8e6e852b0a542748e58852b0a0c2698e488507078c14a8e3283c703641418e1e81b309c40f18e0a8067003c00681bf00ae0d24019408783820364047826b010d0ebe5e0876a87232efc47742298a560e420f4c1e91b2a08a42658dac84e307a413884c91b2d072e0e583ae8c17182c1d746499fe24002323cff31ffd19167f88ffe8c873f547f246419faa3f8a31fcfa3055918f67c08f948c773e0c7c946339f023e4a316cf611ee5188e79f8f528c3f3d047a9461b9e823d5230cc2991e51083e751820e8c273a9410746119cf63a3a153ce791d1d0a4e73d8e908503393c731400b801638fa0f4c28103d235ba140cd6b1b0909be829826e8477414c82b40d781ae389a005c0d7001638a20f9c23b1c19035e3088281054e0a4c06b81f31ba9184611d8e108c1f08ec707426fa0aa09ba1d5d04707550ebe81a83ae8a6b40c429a41cba01a072a305d00b03950abe80482ae89bb401c15742ad9f620ab2155cfaf05550fa67d683e909ba3ee21f4c3e91f891826798851f898e3c6a14cceef05310a5e776829685233bac14844df9dce0a22263c2a90a3e137c77284c71de9137e26f8f028a3f3c34787420f9d6a083a13eceb304f9093e758824e89c73ab411e42a98c0a0aa42718eab0a3e3aea271c4e31d91181674a86039d02180673585fb9caa13a672284d39c5e0a5670d828383c6381a138cdab0451078e26581e3052a0a0c6e68da904e1078e0f18df88997364c264cd6b1b0107f667f81fc856333f40fe426f856209bc265906084df09bc83442b185621324265905e899309bc83341cb8396408426990168397072c81542af855e407c2699014855f072c81442ad855a13747de42ad87d23f22155c2ab09ba3eea155c3e91f8d0a6614c82ab098e3bf2155c4df1e150a667868f16852f0a5c14c84c71df50a6626f8f08852f3c3478a429185220a5c2638ef8852f137c78342919e1a3c4a144c2890522131c77b429189be3c12144cf0d1e21083e10782890a3e3b0a144c4e31da109f6157827d0a3e3b0213ec4e31d9d093e156824f0a3e3afa127c4e31d9908f6155823d0a3e3af211ec4e31d9508ee11d829901ae3744148423b83c637f2114c229052e0a2413e8dce8453078c6fd41fd849e08a4264823d03fa08ec27445f59562205443b836a8a4f149c5f242d197da0bec0de896d035a0b42219cbe5016a1e6c219417d838607440cd817c8bdf07043c587868bdb070404680868bd32c9c586450b8d6a142a260c001098117960e080cf015a021a1dccbf108721a2c1dc8c590cfd11960e084648bc3) (ReplayFast.packedGroup 6 0x3f8214cc3e91f123e7214bc2970b820a647954835852e3c9a3d1c2971e490fa61f487a285573e84155483381de2f9219fc33f17c5106e0778be481c71f4c071831706a62f9209ec13d08351fe60b387f8889f008422747e597e2098c3d447898ac206dc29c87e48ccf1bdc19480e103aa1a3a2a3cbef0d3e199a098c131004a049c3254417923e105a283c6b70a0d05a65f184f305fd05560b481548983151c21b8383098116262c48bee8f0b1e145f4425190d61e243cb825080132a0400444a98a7e11241d184a8906318bc1aa85368edb1db471644c7831e131a304c60917c520be5f280a7027d203e435880e8a1f143c5f5482d974a158a415c60d0c0e2fea414cb850a65209e5d48532904b21cc255482397022fc2410cf9f05550cde5f88abf066d207602c857a903307ac2b2481597e22e14436874086d720541b5481395662fc22a6cb910ad504560f58114854309841504115970a0452150c3290541045643687cc821b0454615810c8a97152c2a681b6865b0cb45f2480f8f1a1fa2196c05507e903c6078857c82ab05940aa8869065920365f2813f182a0502307c60f0c81202e0fa811690132f9409f8c1707dd201e5f1809308fd20165508b3d0cdd200e7c588018f463e6c1f447ff9c56109c716424b9c56092c71647fd97ca016c1f24495892a3dd215ec2bd17d501c60388075054101b6036807305411fc65268a5d0fe11fee79789911e591fe623c87f7924a16823fac51917d91fce7a18c711e8912362468f748fe310e45f745af80b62fa213fcbf104fe31dc2d747db97d207543ed41618f3203bc39c415b8b7e056c0b0846081f303e40dd46f997d6399c2968e711d0d09c65f18d7f04e1113e16d86f885930b2422747ef97c6034c17f47ed8b62037c2dc47eb81c21df22e3cbf10d6e096c2e347e98f4209423f1ce7d1cfe148c4628bfc879f077400683cf00721f8a123c14b029a091c16d472f8bfa1cba28ece8d0a3a399c738445988721aec22c47e797da07e463383fe8fcb0e7c21b86688fc706dc22f857a8e4b1c942d381bc8ca703943f0404b97c6297432940438086012c08647e1815e15f23efc0cf01a206da3eec79f1fbd1f6e31881fe8fb3238c596856a8f9f297432987ce8faf18a42d847d58c5216e23e9c7c90f8e06e23e8cbef07121f2a22dc09b013a116a09dc139185204ea3e7ca6514ba11ba3e6cba916e91f2e5f78473183a11b23e2c38903750f7e02d83de8f872994526413d97da2fa4028863107fe014c1d9404f809e04f204ec09d17c51ebe3d78be88f8321fc5d38b748f7f000c25e81ba8f7b06742d847bb830a0a723dcc9430b411ede5f4822b182a08b23dacb2716291ece59389668f63299452e846a8f5f01343d6c35b03fd019e10a806702711eae5f685191e951ea65d385648f4f2f940a380a9027d0446087806d02211e9621a80e10a261d2205bc29d016e0a823c0c14b029a2fea07ec0fd03751d9e5f3881b164215b2372cfe70c8a182c1d58fed1ff6137429a83cb0ecd0dde5f88ba706ed140e279850314a909c60f482710e9a363a364cbef0d9211a236dcbef01361e0434f86c998e611aa31fc69108d513365328527099a295230cc1c70379183e36d863e87d31b6c1f4418f831e183a26fc5c109bd0a462e08290852f170414b423d8b8218620f9c18f03e5035e0c780d683fb063c2e081fd04790a560c781fd052913260c781fd09910a260fe818f0b820a247ad40d983fa063c06c44cb83fa063c2658e9683c7063c0fe81e284e3063c0fe827083d3063c0fe81e88503002c140460b8d92182a0e5c6c903950abe36482ae89bb1b2426e46438dca190a320c6e50c810aae36d82aa855b1b6c7d282ac8f471b947e8479f8dca3f4a1c6c92d071a2fba3cec34d0655178e2f18b2916191e660e781d3036d1e560dd8461070e16423c9c1a105811e4618d8c310639076e0ed81dd036d1e3e1fd8e8a8b1b250438045898b1a32942c4478b97ca035409f478781e606ea3c2c227189208ba3c1cbef086a0c8c1da44bf9cfa0b9c73f44b7896e12fc5fd43c7878e0f340db478197de026c34f84688eff2fc443f8ba90ac91df619485c88ef72fbc27983b485772fac36181a105751de60ea834b06351dde1a680d306310a0e0fe818f1c320a0a3baca7514ad1dce52e8a4c8ee30d2c18e476f8a5e3cdc78c8f208edb38ac42f8be68ed73d2c7a6852f1e3217ea287c5a5193a143a365cb270d951da619382c28ecb2c7c589400b831e380c3b2800a8dcb3f2c2328fcc831f37240c78dca8d931b245f445c18b821b945f746db8db62f8a3b3d05904dd1d960f980d683631d3c1df81b112d11d8e1d287618c4e16c231cc6390c522c323afc4fb0a022fea3aec1d503ae2c2a284c50909d51d6e38e869d03751d5e5d38ab316e91d5631c862916251d461ce84ad09411d366d3814f1b491d2e02a8be48e9313cc275474781c60384526432d83721004410832c8d531aa45f5474595522dd23a1cbe703720d6440881808e832fc45d485328e7f2ea436284a6809300d4024857a8e7b18a42fb473b83aa1ce61a983ba8e6f2fa402c8be90c6e06840e981fe8e6b11841b34089814a0222399c5b10b720e7405e81ba8db30bec36c416382c625ba375c9a90dd51cc621181ba8e5f17e45fd46cf86961b3a004cba10011))) (q (q (ReplayFast.packedGroup 6 0x7f247dcf4d11f5253658f88411299258e16d880c904b119429e882492c3149c52549439286129a4adc075093d1d96554876492b329645378a548e031c040f64235846a2f92295c52b09bd255e09d8be4921b24345f2495586b604e209dc0b306b604ea1f4c3e91fd908e602e82388a5724a429547f39fda0aac3ee47ab91f61fcc3d546818dea1a024a9cf37126d25463e98772929f015411147bf8f7e2f924a6c4791625252e52e8a4c92932fc429e88cd919a2fc2341cbf10d6a1a0a0afc15f02b5251e74f827c928701ac02980f8927f38d4457493d961a32d4584493b97e22aa441f43ed8d220fb249cc0ab058924de7a588fa926b024c14d423586b608d2499c8330ee51e5e5f88ba706e20b0a1f3c25b0d760f9a2f7c7970bdd24c652e87d3149911d604d847484cf099413381b689b7149c26d8a548f3b034c3ce492f882a0ef23f0c55b0fc124b61fe8e5c92530ff4274448f886a0c8c24746199f0a3e1c2618618924b3c8c79b4619946e1862491cf8b1e6e3de448ecf4b11f63da2372c6e511f51da63c882630ed1246e17180050e4924667bc8802891f129c2518399091d093e74d824e81fb129c03580fc922f0d445f249158166150a1f3c46515660f9a489c39f06f1039e07380af02711ce60768738922302a4406490f95661d622c6cab50b191d6641d87b4875f0ebc3ac4757970a1d5a019c03900652436059813a921729d452a490994ba295a483c52f1e3113de27b859c8c0317ec3004905923e1ee2480c0d317c923fe09d8be4904b2fc45c2882491fb0bac35247e584c209543f28bea8b0706142c148cb96ee14ca396c9370e591efe3c0812e897b3e1425e8f868ed72c7c58a46e59e5e2fb47918f370ed51a9621e8a568d0f3e147c384c30f7e1112171ce7d05c639fa341c44b03f514d65f884410d490d0e0e281bc808f21b45d38532806b00d4023431786860c5a1e5c53507951476341868717f50a0e28e86e481df232c07782828c033d64300462d9eb218b21f5cf5907d50a5607788cb0529132607788cb0991036607780d8899703bc46584ca83c703bc0f141e981de07a21fec8cb07f90a0646582808017232c0058e4f1cc90eae28e83aa879714741e548fb9eb23d7247bc8cb1c9922be4658e4a8d7f3d647af4047808e15ea144c8af0d7d07f64658f5901de07f430088cf05111cf6232873c91df0fec733477991de1de247ac4390ac923ce590883b161523be5c0809b17dd1f5e36187d691d71bfc3148b0891d3034c5f242df85be2fea28fc51f049d23965f88b831049238e0c2888a91bf2c7c5548b0a808b14cc65b8564806f00dc02283f691ab2fc441448cf9e5a1fcc797451da0821b1482143df9cee1472173c3df17d90b8e17382e3037523361308610919739041318e428f1f2fac7348e750f1d165e5f8844b0d7612165f884850b59164e2cb8c3b0b25232602281ba8e1b1aec38648c78fba3fb2461c32308d9230629584de810f02c421d8086916713fc45948bd8dee1b3a45dc0ef17ca36443a681e282fb06140be427184e203be6b38d6901de2f9245bc7a31e751c362a286f108961c32242cc7f090921c64378871037122d62a2861087f32fbc52e83f890971bd442548b397de0e2c36d44ed870e13b461d85968c3312f4519861891631b0c388837117d522b60dd838906891f163e28323115a06ea2e6c4b101521732456c461077919ce1278e871d350c56339866b062922ae21b81b6915302ec0dd48a7887221a2452c49d18e6127a451c07303752286450856490d30c8c3a884a3015206ea127c869049d137e43484de84fb21a413e461390d2184a107c869041d07f643481fc851321a414448a1993e158a30cc61903750e561ca8378913f2acc59e8b12913b03845f1431386960c4a075c0eb00aa15ea18dc26106520c6a035c4a700d6127244dc6b50d8a15a219acbf1066922665f2805b0da9225e1338453015e17b2449c18b0b8a1652448c5291ee91c3e745851d0a5a1c3a447cbe500b604ba446cbf110fe2e8c29944bb85f612ec3a986b08d031a3435a844b04c21a02445c69f05391de63518b8305391b3e3bc8c2b0d9d222671588631c59168e52e8a5481eb3d0c7a280f50e6115d62d18c8b0ae9221e46f88e717f922163e48230910700140de47618ec2189c05085ba8faf06843eb42cd859a0b1c5fd4809814e2022440cf4308ba3d1243ecbed0c6e016c203480797c60ca45f18147100d21ee3e381ec8eaf21b43ab48778c6e217243acbf1155220fa435c8b30b5121a6754833f1d4d035e06b8e191c41067e3518b8108dd061e0c3819f037121864d5842317d9195e35186570ad119564b5865512dd1f0e27987c2872f0e5c1bc485f97ce23843b3485d8d6e0ce242bcbed00b6146c20348559626326c58448538dee075418f485197ca145c0fb484f83ce18dc1d28c7d0b65152e126854b0b05168648f85a08d1f0954347484d9f163e342948f750c050eb651583ac90970ca40708314909303b439d48479cfa0b8c73f431b862a30b418d483f9702190a308cbf10d1a09fa149c611052639f473f8e751cd2316c7334837886a292a3cfca5d14ad1dc61948261063d190e5f884ab1946158a320c1d50ee117060c285e0855b0ab42e04291855a1902127c24f0521035e06b8e3a8b831e7c32143e98f3e) (ReplayFast.packedGroup 6 0x26604c8a0f896211ba506c1a303fd282e0478652903b2fb431b805b103a21f2504c5270a26292a503caa911e507be11881ef17c91dfe5f88827196e1dfa502cb81095509ce047827294072fb428982208e0b20ec38249fb967a2152490c5270a2e293a348c2610d2202da0a1c0970642050c0dd47b992421ee24fccbf110da2e9c18349f797ca0534288813e881b10340dd4761874a1d821a2c1bb070e0d124fac4bf048127260dd8461139127c62ee857a90033e344004195832a08b405d829e937300fc191499b97c613fc01c850c8fbf07d44b5441f97ca1f7c0db8055025d0b3620f82cc858b06841ad82c48afb01742cf444f97ca051c4cd42d7815e15f2169c44f05a60b5c5fd454997d218c402d8548903b31b4204473199722c2a100c731137208023c7c79910391c3e72d878f1cee1c3a236cbed14ea25142cf406f80ea01bc23644a1886e0e8c25049ef896202a40a380cc93db1bcc299495597da0e94289887d015e1bf244cc513074a01aa2a8c3a30aa21f5a076cbe50a3603b444c491181b605f245ccbe5028e2442056cbe5015a255229cc1b70cb203aa06ccbe51b221d3406c417d8a7205f2394c8b90c9d180678c8600848338ac7168be90e5209024f5c0b502711ea65f8887f0f5127a643f8564842b2f9402d83530a4208524f3c3230f95277612f877c9377098c3be47778ab210fa1e1c6e30dde2fea173c32904aa1dda0e1cd7f17c62f946c8874d0991058e17383c307aa2f8c52e8a4d13ba106c0e1891f02c625f45f2805b0a4e18c43fe81d50daa051c090809709be10b41cc8408838726ec5f2805b08361f4c36a81c30dbd26ee2908be48e631b4c4dd82008dbf02bc2b045d5828e0b6c216839b08111036230839b0b750b9e20682e70ee5157e0c585c50b210b9e5f2840d0f921f1c02d82e717e2148411085a3132210860f58758881b2f8c1738bf117ca0d4c28d89c504de03543d38beb111e1034559855e881b052402d86310a760e942308727061a16ec20982db0d7a10843c0433d97d60684206426f8bfa1b7c19e826e81972f9410a80cb05b510b62168730830b06140db42e785ce2f8a2e8c5d10baa1e02173c26517c9032e06582e693cb1c64190424d86a609321ffc3ff0197032c20349df88860b6a172c25305c90346068857a8f0b06543c247f39ef21fcc26e49138892244a20ac41513bd278e1f5863293c306540dd48e785921094166442b91ce10aa4efc399082115261ad854893bb297452a49db93e227cc0b142dd944a0b724ecc39b0375275e5f88873066927565f88873170a26da0bec1b704ae05f24e9c19d044527461ad8bea904f2fc443f8826905306843ea454b83aa1bdc2fb4241848206ea215ca690a950b7651082dd0ea610aa2b5cbf110e620a22a5cb7d0ad5064605c829a820f041c05b417f82fe06442a549cf80fe15824e6c0a30b29272e0dd82b300a2104a4e1c35b0681203e3e3880e8e573f9c1d8872a90b307644e140a1814202f43db42e5834607fa170c2e505c206ea277c85909dd27165f2805b06b627124e4c1970fa926f60cb878584821e12215c42b08ed20262d285a919422faa3c9c093022d0ae65f586b703420ae22c1cbeb0d6e1e4a26fcbe5012e137a132c6f301a626f20e8c1d104ca06742c1471b97ca051c40446f9832e171438d465190fe194437c49c785b611fa4e2cbe50a4224324e1c1d1036d26fe1d289be9383144c27549bf80b6146c42b89ab082526f60ea83530ee126de2998cbb095520be5f28147105d26d6743827c9367119458449958f462652073cbe506a6039a4d8c8f10b5513de7bc8f2309ed22ee5f18d7f117526be7a7862c935b3d8c301434f97e214f435a834e852b132414a852d1181267e495897092270f44489460197da3cb428c86008a5f2fb4797852f12a526766c881fc8d37034c5f244f79e6e2472001c72500060b8a137c69b09ed08ee11d826e933702a40a049999f160aaa491c9230555225641a8f3a8bcb3e34155427384e617921f0cc9307c11f36433828911291be65c087cc8a6b1be412743b78a6a32041db499783d20aa24cacf3b131b3d3c47b44f1889626321dbc441076d093612684f08fe73e2c3f98ffa931b1ad42d645679e32159a4c5caa30f8123be53a85a290973dfc7c747f9809a11822e3c0b31019150e2ad85428acf138c49b88fb0a323cbc2fd44cb8a7a1a342e344c99ca6132446088ef09950fe65d8856685d329741fc8c8f0b310b7e73e8e7f05d20b7a3a2cba90e89152e00b80130a951afe0ab87f88c27098442545c18a8209742e043cf8022003c1e742978c260a5a107c20f052d08f6309823c8757083c11e423b875608ea316c6bf0c59261e35f8f6e91ef1afc7b640d781ae23da13ecea104f922be71b88ae88eb13cc23a494d929a2fc2073c0e717c90fb61f68bf0921f2cf44874047808e2fc2022c04517e11c3612d870c8d0314f4340498382ae1fe241fc83f17e1113e00f844e8ccf095433348ed867e23b2019c0d10065225e0678896830f05ec0c349778baa175c16d497394ba1dd23c5cbe50f021e2a027cbe50292013a1c9c08d0bc90de61c9837889bf0b6c10a44cb8996137a160c2b900d20b0228fce870a3d09fe345827e87fb0ff4269496d94ba29524a6cb7d0ac51c8e39182aa927b253449e49659afe)) (q (ReplayFast.packedGroup 6 0xfe215fcba710da2acc5b542b98a4e23fa055cbeb0156128c15f4045808a22920cacbe9032a2faa07ec0fd0b75037e5f4850710ba037c15c40c3818e030c3d8461f8736170c0d6461b8c36187c4678f3a8c9f1ad4453440380b618c420342a984e20aa20dac9a7134a06d4201864e9433016c28d88fe8b7b16f45f74a1785b6091c1ce843e828b051c0548144879311041e447ad97d206843d64a0f804600744f38bee927f388449f411b97de046c3e54733816a1e845f2852111491996039869488e723e436940458d8a199402240f797de06ec191839d08e603dc21f403b80761ccc116482797da00840118826870b008c00e8384941b1f4c11843b997e21ad429e83b8940739d474549ef807a03f22decbf10d6a10e42de495397da3cb428c895293872fc413689c2894701a403a84a290fb23c446d434391120d0a20ac5130829209e2898656870b0c8c1c2892e8b072c7c58a42b997d6068401d8583057201a441345af97da0e8443e43ad8b5e0eb24f5cbe900b62fa40ce863703fd270e5f886b707c526e642d8be693431bfc01d497797da3cbc07a86229227017437f81fe86d728341b545ab8b562fc2454c8e917c5123e289848e8caf2fb41e088a88ad31b1432b429f8ad20a7a13fc27f17e11a76593889c8b9f1a2c17c44ef8706244a17ecbef086a1a720bdc2fd02f50de61be837886670ccc277439586fa0e522e5c6a30e21091e12385cb0b9e1e024afc89b10d125765f7868b0eb524365f78095141d241640d86888b5b2fbc351838b0d9107665f481d900aa16b220dc0d50836292a459c8b317dd240e22181ba85f31ad417c433997d20e8c19c48ed89e60ac2472c19d06cd235e5f88aa311c9232655a8904817b02f4464472981ba00e439448c397d208b460c822e913b20ec39843438e3e0d0c120484183c220ec5f4834b063920e64bb87808b3b0cc42ce45ab955216aa413c5690f37065c0dd476b97de13cc3c14735869a2432338ca7512d918ae05b88c28c3b026c34845d3887212aa2d5cb83095516a623c876a8b031a8c3458826891314ec314872717ca110c4e482db08ef0134097442b8cf60e7439f43918a4a14da19fc61d0c5e2fea19dc9b908dd0c865f68521074a21f2184c53b0e6905a644e816883cb058c5f341ab95662cf458441a997de10d404c418d84c612220bdcba50b2e327c2b2417986521bec18e4175967a29d40bc867110722f940f28be301a625145d281bf02f608c452a817702ea298c52d89a10b3e26ac4ae818d03aa2fa20c6cbe906a618ac02d812f075a06a4184809705b616ac0c680d30a4210aa0c6ca1f0b5214841cc818d08260bec1e986fb067d06a61a9805b075a2f8c19d8beb128a0d4c02d8ba505ca0c840d58be7134e0bec327885b072206a423b439197fa174c57989030b020e4440b88ed08ed0cfe18e833f034d16ae131832910a10eb60d187da86772fac0698ba506520d4413185ab06761e6c32741ab934e2fac53a83ad035606a423b43ad8f360eb450f417b94ea05e40bd8a4a8ce32acc5258b3d0ce120e60bc8a75167a20e45f181e505ce2f9241ccab3149619c60bd8b088c2710d43a4417994ea05e452b817b167a2acc3da8be682f3251453a817917d2079437b8be301c22e940ea89bb1566184c2b24179913e2acc59e895d161205e44d044898ce215920f2c7c912e62fbc44284350f922f8c4b9884117ca2fbc04d81e5110a1dec4428be906a6145c24488fe83cb1f2402e8775128a29d40f2895f167a2682342c8390d09233621882fc90a320cc46b831c85cf0b9c625879c905b2fc42a286f311991a265f386890ad91fde0f587048f7320ec5f3478f8d461a2c25541438286280a2d2c89318c6157a0c4c18d031216923c2c74d17c9169e1fd85a717d5185606b81f31c0517565948614846f07d411b42dd85ba2f9a207c5d517d9048e2078be8823b0474091472980221e3a29cc8590a71026604c8bee836b06d439445ad93862fa22abcaa50f71105620a8bec89e31e145f4417f801e05fa0e8c55703a10ede1db8bf0888f13c45f843e397e20f8c2d64273888e09ca35dc09513dd0f865f583e10b5510ae12989ea87272cc4215425984b20e4a265c4cb17e1165e4168bf089cf007400c824083db008c00f8240810707b43fb407397d21aec12a8be509ce214426c85c706b602cc09c859709ca01cc5f288510b8e0d6c059813900b62fb45f380b3142220ec38285e908ca1bfc361808280e7016c5f680b30626075c10e821917ce28445938b0b0d860b1423280730e69165e12a84e50b2d245648a8be486731bfc59e86c30671171e2e38be490a32f941ad885091471b0c22146bb87ba0f6c5f486bb002605f235dc65901b62f8a174c6c50d762352064c2e917dd020e22182c50e4e228a017c0c9005e020a01ec411007a101a428cbe50166214250acbf1174e13124f4caa911c926de5f8837106ed21364f48bf08557213415548a985660d822b4c22d007622a21b0cbed06c2306420841af936e2fc20d6c5bb188216da0afc86308ed056e4398b830ad105665f7838b0a8d050e1ea8bec8257056c0af815908c104a60d681af12d5048e0a381290256048c0a14609828e1822509cbef09e6023c23549e187061642207c40f045a01444f04a11956627ea01dc22d007607fa398c7311619) (q (ReplayFast.packedGroup 6 0x6dc15b839681eb03d43fa43d1935e0aec31642ef868624a2166c98d11ee0aee4678f3683f307e46378408809f2f9428d804e80830104018822684e33d8c4fe8f6484871ca40db41f797ca02cc0fb4235915208d45f441bd84da11620cdc5270a26295200bcbed002e005437e85ae832b2f940a48476831314ec2c94185930225ba0afcbeb016614c462782ba812f1bfc04b840a822309c44578e19055103a63cc83290d1d029604d88ec80a71d4c0af40078dee0dbc5598b2700a6078441e883b0dea30c40748b2715662c4c029883b156620f437a8007014a2fac5f48c3103c20d2c1958be281d32fbc074883b03c22fa41a5832b17c503a65f58ba70f2e247c383872d10aa0e9c56e86ff17c60ca43b4825314ba2fb428980e90ea607d427284d5082200f40878111033606ec04e81c7030a1662074cbed01d2259a0c2c189037903a64b883c1083902ae4608241125102965d38a1c80cb0ff4339824f00a30fec09a400789ca02ac003826306de2fb428986a30dfe2fa403288c900a20654351824317c5014602880e880cb0654055800704c61a8c032824317c501961b78bed0a261bfc5f480510156001c131843506de2fb428986a300021bfc0ca8b2717d20c8c074891f0e0e27f41d38411080e129402c819b03760194052818484d72fa402d8353012d090e1948a2a82d313cc2a3405180320144205816883371054430896e81d310d45f6851303360e6420880e9141e2f8a0cdc4350376135404c4007886a0dbc5f6851302ce1bfc02986e30dde1bd441e81e117d22acc240840506ee1f9400340ab8dea2acc2cb84ab06de098c02981e1156602aa091ce0303d102ae21a8bed0a261bfc37186ef0dea2fa42b186430d8a001e5f581230696001c34b80ab094d048e5f4834b0156048a0cacbe9059a30c41b78bed0469048e37f84350a262fa41a583d707a209ac0ca848f003a2684091819b048602c437e42cd8dea0afc5f542bd9c0613a2029cab31489001e5f5825517d20d2c34b8bed0a261b8c3778019003a014401e87e708160e7c2148053084a0b3409182ef0f32001c05883c30d5a0af220acbed07821052473cbef086a1d6a3e0cb810f811f6e5f483530fb5175e5f38b2f0bad0fb65f886b507d90b3616688e688e32fb42b08471036d24165f886f3138507465f881d105b30b641a745d78e9e2412257c52714ea193a119c05b04650b564958a5d12dd054653a8a1e826f29d452541359cce24a2099c5270a2e292a08dcbef026e04cc09a8151095e046c1c181b700921d6c2eb82d506b9295e1c3892e94a71654631859083d307a44578e19132d198e1408662841f134c52482931476083a1b5caa706d523de7a888f6930f3d444c3462d9ea218b241acf4f130d186e41a861a94a320d479e47a38f46186a527c7a31e7909f6744827c849f3a2412746158c2a397a005c6150015035e06b8e5e9493035c73044d381ae002a077c0ef09a513a607784e8898f03bc72e427184e2131a0c7c271031d07a60f484c68c5718ac5f740df81be2faa0bdc17b17e1286e50d8bea8d130f5434448cb91962fc2512ca2517d1199621a8664940b28145f8415b82b62fc22d6cb850b59173e21c85ce8c1318245f1439186ae0e423eccb8f0fb122d645a8bf08e6b1cd45f2485184c62142394c3c50e51282e21d8a0a93d327a45f847a98f522fc2086c10d17c522864508bf086d31bfc1b44013889a004a1c2c39907090636232818c82ff073c0bf490597ce2384482413b8a2e04ea331c2930cc5083e4a3820e8cc7198c1074a45964e2c2a075c03903a60f340754a4383aa0ca437988a90d1d28fe55484fc947b06844274a3b97d6399c2968a028f532acc3d44a398c2a394c0058e5f052528de0b18be6883b10742084a358d6a12222a5c53117c90cfe19f854a8aeb15d45f3465b97c6196c089440397ca146c056410788062fb2081c2db0206041a056cbe500b602b2517cbe5145e1a745f34a33817e0a8a518ca3117dd28be5178be2946312b43e84a2f84ca2fa23d8c96b12d20e343d8466589e619921f8c04d07e108d65f2805b046928b6010801906520b24049825505491b9e5f280d3009d09265f482490dcd286e5f4834b04da075450d46e797d20d6c37349e797de10e44f3473b81a61cea46ec86711ba21f23d5cbf103d60cd2297c52f0f5624da22cc6f308b1222e04d888a840b081c102813891f72af458545fb926e23ec46785fa9457026c05b4a299182289e2738889123505665f784ff02b126c61c0858e8f5b2fa402d86370f59250631b821a90ef0e8443b434f97e21a341a7436d97d606d44d8836c8fc30e9c4a087d68027005400987e0944b016c1d94a2197e2275c65d88d488cf026c2334a1d86e21592344c6f70f49055e5f3815702a62cbc3a7868894372fa45f5862901bd04fe5f28517027d28665f2851701c222e2253c32303760e7425348bf917e0b3c5f547db97d2016c3ed49a78d562fea4d2cf2f17da186c31189070f451b963728f6892473c84491421b97da144c10d45ed8df617b23d9c1590db60e343d948cb9732232a424c6f7109116be5f6851b0b5d229e55987e48ff32fb41cf83d3080d198e3878946880b1b14331856486d3017420283688a0f2f9450c857d11fd128e5f285c30b8a0b6c28b812f0f4e1fe2239c6d308e6) (ReplayFast.packedGroup 6 0x11945224183948a11940c181aa82e72f941a98be3170a2f94290805b074a18dc43988ff015222a40ca8461049a05ca141c54111c905ce25588d508ca05ca126c53d0a1500be5f6802f15662cf442a8be6806f2f940268037025d05fe18783050b9d039e2258642805f2f9c0bf8bef07e63dd47968beb0a5a399c6bf818f09a60a9c5f18d910246292451d80e71e3208f45f685190c463d941f5863317ca1d340178873107628fc1a98b270cbe3f5c31c84650e4e156c73889b5116e26347be8f8f052223a40ca824d0a2e13cc50c81bb0855093651f83b10cbe2afc41d8b2708323f5c8018f970fa6208434287dd03d60a0c21884af205905fe5c28be517c621cc0bf851701aa22e41a9819517ce20ec593865f0c72119439389030e2105fe3b987c90f8e1fdc5f340e797ca2f8c26f851701aa0d4c25484a302fe0c143cc80e71416087410c8bef104a0d9a0bfcbe311662f9426f8be317d62f9c25480eb005e05fa0e6cf231e6e14ba0bfcb8510762f9406a83530946065428b88b917da21cc4128711088610fc0dd83a7032e1c9c35786ff11d618d42cf8abf157a29ec2a581cd119609340bf8331036e02bc3c544df97c62fac5f688b312b221cc5c2871117c623a45f28353032a137c5548b1f161623643b944df904a110c5f3883b0c7e147455f8abd0fa6293452588dd14be149c53d8373117206ec39386391652137a28ec83b10e62e14388882508862f8c4748be506a606544758727100e06ea26fc68d11250c461ce85c30b6500be5f3869d17ce2f944398be3005e137c28e8be500ba2f8c1a9887310760c440978b850e22209422182db0e4e1bfc2f4451d97de10d40d5883b00ba2c9c382863908ca060a26fc02f061e2f9c26f8527149610c43e487f689bf01745f38be3005e14745f2887310760c4436a8353164e1c1431c846509be06ac24884428a9720ec3e986390c7e237459288fc8a3b21cc5c2854b0e22162437f874483572fbc1c487510b96283a0b8ce7f117e39f20b7c023004203d20b5c16b02da2202041c16f02e2220200cc019003603d2017c02f0d3a2f9a017cbe303562f9406a805d0a2e04ec5f5887301062f9c36a80af06a6128c28e802f015e21cc5c288250e221b5c3cc402f97de10d42798749085600bc0c186ff0e8914765f280d500ba04ec5f58353032a128c28b8873089e15e45f28353032a20ec02e8873089e2e144128711088610fc0dd83a5032e1c9c5f689130c7e18e442a8b25157e2af428e87d31196223446e88fc8af32fbc279842b0376065c489874488572fbc21a84ad08560bf20d5c1ab0d3a2f9a0d5c1ab10e62f8c02e8be703c215e45f78a45164e119431c818308861b140e781d30cf6064451845898a7a129c0c1457990e62e142a588250e22129c0c186ff0e8906ae5f1857917ce20ec0d5887317ce22a441d857917ca2f8c02e854b17de29145938465157e2af431c87d3030604cc1c484430daa1b14248867b141d152e4398b8509560cdc55e8950835706ac3d4854a8af3020c5f1805d17ce15e441d851d03561d5c2a5457997de10e43458a310d3a14f40c186ff0e89152e5f689c517d51476454883b17ca017435a8825094e060c31086350c722ca41a9812f032a05340a3814b05b611841fb851d139911e638e8308846f14644c64083810627a210bcbf110e616aa0adcbf1174e056a0f2cbf110e62aa450241219106090204bcbe50a4218c43fc88b90ffa1b54030812110b207fc4e7809683371ad421c81fa83072f9439382db0fc905de53187d882e71b1421f40f7921a03da041c2610a9608dc2bc8173030605dc2e7867f127a1cb423c89890105060e11b81730af22fb435a83a502ee060c33f8733042d05de0bb877283072fb458f8a5d12561cb441d8be50306066c2da41738af208dc52e8b1f03ca168c4c2897b131e267c0b9894b13061f1c43d85a883cb2fb40f245798b9e2fba242c52117c90ebe41d872d026f1f1c09b42f982ae11e43c682f914461f3217cc78d0b1108e63e98972846f2f8c02e823708961ad42428aa9163e1d542e78bef05f215e429e87570b7616e41d381a30d7e19fc38085f50bae06e211bcbeb0275060e0c1896704720ebc11b47f592822fb23f2cbe506a622a4097413b82762f923e0c5fb1ed11e5e36983e08ab7131c701440397ca156c20181b68edf24dc4c34769967a100458a474590762c9c586472d963e11e458547298df21032384cb830e8916b644a85ac859b3c8416643fd925a0ff2360c6c314791a5e1ea8704859b294416646778346202231fcb3716362c3223dc47b090e04e22dacbed074a20720adcbf11546056a1f7cbed074a148440e41998b8a14f40cc86b70b69029e5f280a7028e0fba2deca6509e629521f8c01d00362f9416d80d507e1062623081888b5f2a8c3e045ad931a1dbc47b459987f619ca2cbcbe3028e1e4a2a3c5291eea3de2298c8931159138e04d863e89ab18a418441af8a6606bc362848888db2cf423644a78a7a110a252c52709b2292a247ca3b1ca61c3a1dbcf21149d099e5f88267076d11de5f28353111d11663518b93170616f2214cbe50a2e258a0b4c16917dd109679184e2883b023c32c441589fe16b20c8c43b115502fe05f8190882318dc135440b81a61c22203c67717e1101618e8c4b06310e5e3608390856f))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc4028137027e2fbc437854f14361c24482411b97ce238440d883b0ece055c0168beb03b2056c31b8be717d62f9402d802d11c220ec43388a9103615d459781770236056c31b8be717d62f9402d802d11c220ec43388a9165e206c0c0857502ee094c47888f9137a04745f38beb02b6219c01682170e12153c0b18bef0be6066a08ec3b313ca0b944328433023a06f208dc1d506a609ac08d8a6d14b629520ecc83b10ce22a439687c70cfe1fa43e1809d06520ac20decbfd05e606e652d8a548197149c53a80ca82b72f9c5f2802d11c222a440d821702ae2fb41d781d50de60d4c3b8413f8d8e06e2099c05b0c6207541b5411b97d62f9c1d981ff0236219442d81a308660f842878bb10da504765f58b9d10d5025e0ec809682372f9c3a98576812f1524139809681bf1edc11786ff0af9025e2aa8877036d01de5f5834b061e037a017c247025d002647c8008805b00bc29d802c806f1ab408d402d805e01dc01b802d17de025c50d81e4812f00b45f7803710ce19740168bef005e01dc314872717c61ad422186b511522f941a982db09121c04054813e80ef00bc03b803717c6290c46b4077805e00dc0168bef17d616bc416402d97c600dc01781d5012e0d2c04380770d8600b40178097037a2fc401b8aa3046a2fb42c1402d8aa220a431485730afe17dc33c81b7005a0d0203bc037005e025c5f1808706960c2c37686e10d8601dc0178097037a00dc46b40778aa220a4314812b00ee107a04bc037005e07545f18beb012e0ee4314872711522f941a9819517ce11644338aa91076226c2e9895f10be110c244811d03ea1aec147864a812f00dc04b8b8317d6262a04bc03717ce20145f3802f026622a45f88be304fe09d413b803717da1e24550866f00b2025a099cbeb005e1bcc17a83010dda1b8401b8be7103623840ad802f0c521c9c5f88b8310ce2f8c4548b2f0a661b1409988d90ada2f940fa8a170c9504ce454802f0a5e122203bc2830afe178201bc037069622a45f18195005e2f9416980b3026600dc11a8bed00ee2f9c3e487c70a8504ce3eb88a30c521b0c0d089c90e4e1abc417814709be149c24585a280ef171c01b834b10e622a40178be300ee2fbc174813317ce00dc11a8bed121e171a099c489105220bc2fa896080ef00bc01b8be505a60d2c05988a917c627dc0ca813300ee08045f34077846601da169c62f072d08ce2fe86990a021672100c037046a2fb448785c68267171c5f38be3005e00dc5f2834b1152065405989f70dda1b8403b8235121e2fb203bc8a30d8606844e486af012a12c41694037805e01dc21485c710e600dc3e387c9026600dc5f185c710e600bc21480770f921f1c45481eb17de17f4314872717ca0d4c0ca83230cea1a841c88489142e22e404a80a9065a13341da86c9032215bc1414133915218a43938be317ca0d4c0ca8bef064607ac09986750d420bb41928331115a0e4450b84a1141616fa099cbe317ca07ac33a88ad1172133430440378b8e21cc03b802f0c521c9c21488a903aa2f941a9803717c60804119837717de2f945258133095e22e445686a3035d0dde01781d5115201dc2e3887317ca0d4c5f186290e4e10a401b85fd0bf22f941a9862917de04cc3e188b901f6193c24481af0d561a8c3c0875b09222032119cbe517da0c844f586df04650d8e3558781083d08065f283530c522fbc37b843509e6128c3b586950506107203bc5c717d621cc03b8a2f06ed01de5f385c700ee243c5f640fb8d7a14da03bcbe506a62f9c2e381df0e6600bc5f58be3174e23842148bef1152075431884c1111e09ac290823300b60eb43ed8a25029e0b6c05a80af000a0e641b1880911a223e4100828910c61d4c2c380771326292a03bc471081201dc07d8b2900a51cce2148bef005e2f8c3448bed17ce243c2e343778f8e1f241bb41458a42016c0a2452f97ca22e429786088d7f02bc11944298b8e21cc454802f0d7e288446a86c508522f8c5f28353091222e4293843114961f243d54429805e18a4393844311522f8c5f2842906a602a424445bf9172107c28885bf05051c062d18a2f0a4e22e451a46bf805e2f8c1328be48d172c9c25d45c7905a00ba245cbef17ca02cc24489f70b8e12c404a848b076a1404169464d886a01cc3a445f597ca0d6c2514583967a1ee42c14415882a190a2ebcf1917da3cb428c89948b9f2fbc49684e70b97026c3b545b58d8a1ad446a45ab8646128207ec1bb073a03f225dca5d097516a66bf80d88af32f943a68d910579156e595843c85df0bbc460454d9e42254a2a5ca690a99057e4e8815e8a8720ec59387688a5f2994490451d84662f92090c71f1112048215dcf750c9a3df441a82bb130d136e5f280b30a2e150a017c02f0d3a2f9a017c02f07722f9c5f28353107600bc5f886b517de129c29e88a90a3a2f8c0ca8b2714ba18e439381bb1172136a28ec02f129108de0ca81ba82e73cb45f68895046d00be0b98be7005e1a74360450b8732209a0b9cbed02e628445f344df97ca035421443058ab21b5a126c1d30f32060e2ac870282e72f9c41d8be5005e1b0c0d088a9164e197c47d863908ca2afc3e983110e4e04cc5f182db0b8d00be5f3869d17ca00bc02d8be706a614845f188ff015205cc31b883b10e622a40ca846103060e9431b84910b76) (ReplayFast.packedGroup 6 0x24027804d005a19c4004404f97da28da026c041009e00b4004804d17ce058c08e805d0275013e5f3804d005a2fac020800902c605540278bec809b2f9c020800902c62fb4016804d14ea168a026cbe5005a0104004816317da20ec4708629104a0d4c0268beb03b2068435b885d12e60e9c04a8707099502563e988110aea092412d8504809b0104004816317da00b44128815101e1bc44b987c9022a111c016800902ee2c9c41d88e10082058c5f68a75009a0b7440a86f10836209435a82470192247c11c88110ada0a140fd828b099e0ac2026c8f907f101060268be50082051c02d80a9068101360048bed005a19c450c8041805a0024020881513aa2fac04a81bd009a149c3734095801200b402089d717e22af419b87d312e62fb2027c8c9047101065f3869d008218dc5f2805b066101364b68be501aa013a020cbe70d3a2f94016800917da29d420d8825009a2fb4004802d0082242c52f823112b220945f28a7508362f9c41d863f17d6219c23985b511a60d4c1f08195034611841b3843f0dfe0e9c24c84970b3e017436a404d97ca0d6c45181950376066439383a7092e1bfc2be89568083013402040779ed21fca020c04117ca00b40048bed17d6203c4338077104a29d420d8be710762384593870502ee24242f487c9167e0b74064838d124e247c11c874303260a241f0868d0abe094c2da8443046d0106004802d17da23bc5f6802d14ea2f940bf8040809b1adc0d08009104a2f9c41d8be5164e18e42dc846101660fc2020c41b06a61bd43b8400997ce0cb4004802d10e61204517400997ca00244548353028a2f941a988a9032a0134016800917ca016c1a9853b06ee055a004c02d065a01345f68009008205d406586f717de19945f24041809a2384004834b005a2fb453a8be508362fbc281853b013a01040e28095105e051c053810d09ae01740f781f5164e23642b681a710220bec50687e10b0901065f2802d17da013453a841b00120d2c5f78629034201040d086290611032e09b8a2f02f502760268bed005a29d45f7850317ca106c004834b034218a402081a10c5211e2004c32d005a2fb45f7887317d62ea40048565013a10d4442813703d502f65f28495091a124c221872712c50276016832d10e62fac5d480090aca2fb453a8bef017a25140ba817b119a1f1c3f487a102a20274259877a817b2f941a9804d17d600b45f7858117da29d420d85030a7618a402940ad85220bd2029c727032a1d6a004c32d17da00b4340836514b6013405680bd164e18a43e387c917ca29d40ef835311b2234c016887317d62ea43548bed11c200242108b370196068c116891300a61c641a340bd83aa0132056c02d17da1a04118404d97ca1a7441d8b271152291431c846506a601340d081ad00b61c6c10a85210f5a187c11380ad017906b634e804d10762c9c1968a45157e10643e9802d08ca18e45f6830b046102f63cc80bd074206b2026c83b148a2f941a984650d3a22a40168beb009a2fb402d82150a4205240a388ff0936055a026c32d10e620ec5228abf164e10643e988dd005a2fbc586867d03661f0c34e863903be18fc118877514b60dcc220804c86ef2f94290849b11fd09d613a823a86d7183c41082ec868322a41fa433b965218e20b5cf7902d62472199c1e91c050cc635a8588865b0ee45f7404d8a7a2f9439386b512ba01342c442dd97ce0b7440b83330ae90ba67ed82e8861f3cb45f685190c450c2e393815a812f3c6404b42f985a63de430782bf05eb1914410828f118e08ec7fd84dd04fd0a667c5829885e3388445742ed8fba191a174c7dd1fdd0b967bf8f9085a73df431e42bf9efa3e42153c4d3054d0a0614082a68527134c149400b80160a4a147d02d0c15072e81681ca84ff40b41e54277a05e072a13ad02f079509ce19d8bee81bf230c06f426d857e2fc207dc62501f5099e00884da848f0f245f8423589c62fba029c05317cd08ce2088be8845f1b8411942178a162fb2077c1e501dd08062d6817283cb044426341d98a762f9406a856b0d8a17d441441bd8ad620943628156808301040a487af05e2192a0cdc49b02ad060604481b682ef2c9c470854a82b72f9405988a309bd055e31b8728827f065448140f789ce07b407b411b87120902074c3eb0c7501de08d8be700ee119427e4077827e085c03b86f517ce046c51f8077042e038435b81fb08ae1154074413f97ce238408d883b17d613f409f8b931642206c0c08077005a0be45f3883b17ca217c0fa84f301360ca4286413f80ee085c37a811b042e2f9c03b8bef088228fc35341339e32153208dc21700ee1c3408d411d88da2fb208dc07702361bc410b411b805a2fac08e811b17e22ea42b5411b97d604745f3881b11c2055c016880f0ca2046a08ecbe5023a2fac016877f00ee2fbc22084f30d29047603b83db07ba2fbc5f5802d10ce1c24133411b8a9e1a0c03b40cb97d6219c3cb40979e42254c7b4407797ce238440d883b0ece00b410b8157165e046c03b8be517ce238408d881b02ae00b404b855710e20d2c41d88a90aea04740b18bef0c62085c139805b0a92158427881330fa6032c52540778d3a2c343968a0711e6076437f867f08ca1adc136807707c5025e5f388e11036055c08d811d02c62fbc10b809717c90476016821717da)) (q (ReplayFast.packedGroup 6 0x2fb428c86231eca0fac05e8f7507e618cc2328e1917e221b429d83b102fe400c06f8a3b128e175c368808f0f1e0aa47eb82fd05e20a441208645125a0a3c29a823b026601da06fcbef09e6292449f84e703da1a7c47340bd97e211945d488a0813b00b45f88beb10da001c232833517de13fc1c586da811f2fc45c184aa80e7026c01f405386b21ed2020cbe504d60102023c02d17e22acc4508ba717ce2fac023834b0e6e13045f5808702f9011e4508adb10a9001e016800700122fc4480809d156622845d38beb06960caa003c02d17e2001c2ae863717d61c9c4368047170a1c442218040808f001c31b872712022f940208353088604dc248851c80832f9406982db08ed001e004800706960274480832a800f0024003802d17e2011c4808b851e5a0ec47f38f971c0607cc7498beb10da205443a8fd717ca36443a6835303d229241078a3b128e0c3c020802d17e2011c5c28beb17ca21b4388844310ea240404e880700122f941a9819503760ca42d2828d06a1010678c896d116e35fc29381e5117214d40d790030081011e023809d00120d2c480832a808f011c0038e031166014c003802d11662fac5f783f31eca002474981a71eea386402e4053805a2fc45548fd71eca3cb40f98e6717d614b415380091d263c641d58bed0a32188c1f58bef07e60ec47cb89011afe2f946c881110e9a079452483df0a6a251c09981731ed218ec425836b00a501767968e0303e6399c5f5852d054e3c641d58bed0a32188c1f5863317ce2fc40ef886d07623f9c7cb84ab1142101c1548b7917463f5c178860f1492191451d89470bae1b4441088c71ff6072c11d827f055e1cac7ed88031ef23da40998535125a38ac716876d0ffe219421e81b880a72f941a98bef07e60ec47f3802d1f2e212c41088c71ff6072c11d827f09ba0abc801872b0bce3f6c4018f791eea02f40294047813a00245f28329081500de7ed8ffb0e56072c157827f0475001e5f3802d17e200240708037008e2acc00389bb0669011e0168bf1008e15745f5886d0c6e1c9c01b8b8501c21c445f289df08ed011e023800901c202741a5832a808f00dc0168bf1170a2fac023802d17e22fac436819b17da00dc5c28be7164e0024070809d066a1c4455e844317ca068c1a98517032a128c0a881bb0dae10fc37f86210c6a30fc31c81c7074e0d6434581c10bde291c0b0832906d2141c06f86e306a21efc24180bb051a0d7201bc00901c202745f3802d17e22fbc01b80730aba021c003814500b901ce5f7803709de00b45f880f71566023c0168bf101ee2acc55e8beb033601cc5f3408f811e13940d5408f8c6e1c9c1d2851317de13cc0bf803d0fea11840dd876b00b20a0c1c4808f056d06ae5f7843509e6002407089c107ae1bec3be40f7833600247498e0303e62fac0168bf110da2fbc01b8689200613cc21a851301c22f9c0d388551eea386437f826d0f1e1c9c7f386a1080e10ac1d880f71fae04340c9cbef07e63d9478c81f31cce2fac29682a70756292451d89470f460fac319815d09e60aa42e78d7f0a6a3c8416686d105221914147823b04fe13747fd88c713323de47b48567052a363c16d87ee806f00dc00480e1013a0d2c1954037805a2fc401b8ab3157a066c5f68be700e62faa0aac353032901ce5f7843509e62c9c07083290d3e026c05287b30f62290413981c70e4e0bec31c825106b100de5f68bef086a13cc00480e1013a2f9c0168bf10356021c03981930dee08bc4dd8155028a193428485150f1e00dc397833e835700b45f5826d17ce2c9c3aa8bef086a13cc070872706521a7c04d8272834f2fc45d488a0833702740cd41a397ca145c45c419b895200240708be506a603ac0bc408981c21bec0db8223011106661ce87c480ef01dc13f41939422215437f830a82ff2fbc21a871c82f72f946c8874d01dd05de0e6813282eb0d4c4f5415b8dca0be20aac325062d0516134831281632fac623833d034202c4126413b97e2021c047841517d5027662381d703aa2f9c0168bf1164e2c3439886ff0e4e02742ae8beb10da04ec5c28a5d0e221d1c221814482772f9c59381d703aa1cc404e8b0d0dfe1c9c09d414597ca0b6c447413b83a6073c5f78191188e04de0168bf10aba2fac4368be501a605140ca851d033604da04ecbe7164e075c0ea802d17e22c3437f87310e4e311c04e8b85120206540a8896d0a4e22e40dd890311460554388409d97ce07540168bf117da2c9c0eb8b0d0dfe1cc439381d3188e073c5f78191013a2fac4368053027505564368bea82a32f940168bf1170a1c9c0ad851717d622e44368711120504ee48081371172133438e4053805a2fc44368bef14ea2ea448085bd0cf6014a09bcbe5032a06ac0dd40ad874216da020cf191eea2fb40998f2100820f4415d82d30159047613f823a822b2fb45f2801708050436091893f1b1e0904065c353028903262d086ca814f034c1a8409d810e0ce43cc40959c06044202ec6fd0f49013e80184dc809b07540eb8730805f13d41e384ea805b00245f28be706a6034c01786f3164e00b439881e106520c9a016c009005e2f941a980d30652225c19381d30dba1ba435a8555005900be0048be506a6034c197402d97ca0d4c069879907461b5c016802e8083146441a402d843208742d840098082) (q (ReplayFast.packedGroup 6 0x3f65f2851717c6034c194862906a6068c1768853032a04bc12e894f01f902865d38be517d2075431480a0811f2e9c5f18be501a60ca4362853b17d206bc221835305b6023c144848883031bec0c042f98bb617641b342f581760a6a177c41f032a16aa176ca1717c50b9631485530f790b7e12a864085bb097447142d982e2169c36c42d390020a0c4d640fb9ca626d407d805085970f741ed86fb0cb2088c04686528513024c32d421b8e421dbc10d860f05120472128c3b704020854307825102390a9e08886b9000e394a04cc2a7052614b472980d680e72fbc03980988593024c0a38112858b0e3422d42c196c62f8c5f38901065209845938be90eba0b0432f835117c90b061328be4817302e451942bf94ca1d1c48b41ad8d861fb438181ac81ff040409280fe84030804467898c85771dbc48381e2851320840cc87211eea0a22003c00717d10ade49282af84ae241c48e428f93c62634147427f964e2f9a027c27f0762013a07fc0ff17f5064e5f78f65123a064a14fc9e3059a0a3e30786d1051d0a26144816d01ed0a56307828f904204767f383b10239096e4c6825a851b1bcc18d889703b50a2e5938b0c81ef3dd47b18bef0da20afc07b861885133d8c166872102d73d8c5f786d1057e05ac222425b848624740ad825a850b29d452e8a54808b02a402285cc85073dd41f9891884fb2f94069847684ef034c5f242759096151c172408f94aa122429387a681073d8c0478bee803305bc041801905dd09b648e80191181014e59e8052849f19cc5138134811f1b4415f808f09ed002e30a800a826b0ff42cc8135049d01762e0805c803305bc00c82e2832718140ad819284a3208436882bf011e0942134ce6917d60fec15342679e5a2fb4492824883cb063c1998a491c06079212dc60f1042047212bc4250f8106ce1d28be90c6e0d4c02d8521036507be0f788910435047646382ed023901de7968076823b08b4027811c84a310943e08f78849314643b742398a32076211bc76f123a08e40ad8236848f146448e424387e607ba11cc3f301d108de3078821118e0bb411b804f04e905d65f481cf02e908de7fd8276809f3fec02742319e462942116d003051d086e31682d2842b0fac169420f935e18ca0fcc9af0c7507be316863a83cb07941ef41e38bf6261a0efc5fb1ed5076649b8f6a839b07e45f641cb801e099a0dec297061d06e6331830e81df380c07741b384d60fdc4a18412835f007c00d819709a906b612b817e826704cc73340a197d2065c050836683570d5402341a797d21b0c0d08133007505fe164817e83371af4355882a83333dd41f986d082fb2fc40be856483270fcc4cc418397e22aa42b2417f81661b0c162417d996e14ca01bcfe70762191401b4177874a18dc2d941619eea0fcc391415b87e6212a0a8c8bf0e2d03ee25f80fa828b394c7018e6709d22fac5f38a29099104ee02a83f681db2fb45f2895501d904de5f6863700b20f5c10d41338d8609541a581a1059624e2086c6fd07fd019e5f68be500b6207403389d880cb394c70181111cb62f9c07781e30ce612fc72980650ce603ee2d3812081332fbc21a869f01320bf40dd40f79ef2006448e40e59ca607a472d81e301de0194339824b05bd037e1cf885681632f941a980e50d7d02ae16c8bf0813b097c37d85591361023e72984c3097a02ac0b888470d0d01464da805104f901de0bb8f6880bb12a40db40478a2a03ea01bcfd7076200da020c199037500b60c181b6801310bc1de4007805a2fc40048be7000e1194020804700ee0cd412a88791142017442a8ad9019101de0168bf1008e2e14020800708ca27e45f5405d8bd61b3a023c04117de011c0048be7000e11940208bed167a215401685eb04da2fac12a86ce8083017402086c117d501060168bf10082001c232886d0669010602e86c100ee3e5c7b28009000e150429f845f0a76400c1d8805d0c6e3f9c2328e0303e62f9c0168bf11d262fac733852d10da069c1538f75013a3c645938a4507561d740478e191fae1a8442781970082001c2328be7013a2c9c29d885517de150429f845f00ba26444c085bd065202c436d4041808229942668be51b2211dc45c874d00b607a42078977149225a46bf83eb1476210c0f289471c5a14d414a82cd02b501067978e191c0607cc7338beb0a5a0a9c0048e9307562fbc1f98f65005a01045f78a49017a0432020ca3b128e269445b83eb0c66183c322828f047609fc26e8ffb118e2084368898d02de010205ec3890db502c61c68654813b00b4003846517de14fc2a0805d048604ea03bc05d0d8200b45f88beb10da2fbc27980070a76400c1d8805d1fce119470180091d26386405e8f750a2605fc0478fd700ee0444350842b109e09040cb819280ef2fbc21a84f302fe017428983a5000e31f429f85410c6e11940168bf10782090c1c2838b1396284c0cb8569109d01760038be7005a017403b834b17e2119436181a1066a21b412a82c10a76215437f831101620a7a03bc05d06962f9c593800708ca1d543ae81a103fe2fbc043855900aa2f9202ec00708ca00b45f88beb00ba2e14321405d80ee2fbc016800717d6027405e83f31eca3dd42328e1900123a4c02e40779c060024749809d005a001c7f38bef09e63cb40f98e6717d614b41538f190756) (ReplayFast.packedGroup 6 0x18dc427803d17ce195c19480e117da2c9c34b86cb0eba17240bc84d1043e0ac420b8409085a25aa03ecba700ae00945d486c500fa2fa2041cba70d8a2ea40128bed00ae006c01185c502ee2fa201ec361007a03e203ecbed109e06740cb86370a260e9403e86fd13dd015e0128ba70d8a2fa45f6813713a6213a023c6f717521b140128bed0a262e9c313853b0ec20f541d285bb13de10d45f7804101ce2e1435181430ec6011c01e840d17c617dc2b8832900ae24d203ecbed074a04dc3bb404188ca2e9c0128bed0d8a010437c8be880eb17140c58be3058a164202bc06912b501065f18041004a2fb45f282db04fa2fa2027cbe501a614840038329012601ac22780a9018e015c24f86fb00ea0a92023c07d0056088a020cbe908ca2e9c3628442804b2e9c3628be9010600942328442804b2e9c5f180071ca6380c0f980d71b2207a43878be917ca0d4c3a68ba9010612f40b7802100460074012804717ce24047cb832905823dd47f386c51c32023c04d84ad012212843cc8b270cbe3a4c19581790cc6251c6bf899b00ca051478c861b076e1094107876f03322084156804f0506010408e825713563f5c16a8f64811f36447018047004a2ea470c899717ce215459b86ff174e2f8c00382c1194612ac72981f301ae07a43878083097a05bc7cb829317d23dd45d18b990d8a2fbc7b1865d12b22df47eb87ff0fc60c441fe805103420a5c73389290a3e186c14788950ff625b2041cbe312022f940418be9174e2ea43628be3000e02441a9809b06521a7c2e0821b017e062c05b82890536074c02a80bb07ed020e0478e93004a3e5c5d38be3000e394c70181f301ae2f9c5f4804706520b045d48f7519462fbc7b1865d04ee3f5c05081e10266386473382a9022206cc09586630d7203ec30d851912da2f9429383530f4e06540dd82331e5a05cc10a80830529028665182c1008e2f9c5f7865d004a2e9c5f182771ec6023c7498f97000e394c70181f301ae2fa45d48f750d8a02842328d7f11762f94088817b02560d4c3878663032a03ec30d813b04aa05fa09dce67034e3c6459388070c720b5a050cbe7008e2912047c025174e2f9c5f4804717462e64651883b0c7e023c51f883b0cbe2f8c34f88e908ca2afc55e87d317ca292c1a98527032a1e9c0dd853106761c9a047cbef12b2221c04787c70f9207ac32f408f949a236c47882ea804b380c0f98ba717c6001c72980d705262f9c5f4804706520b045d486c501c200945f7809b09e604ec78c8b2701b60ac470c8e67027e1194554869f1fae02840d482fd071a09040d9896b127e08f44d186b9000626d43d1808f1d2620ec31c872717ca05543c1408f9eca3dd45f783f313c62f8c27982fd0352090421a809b01c20ca433982cd03320a44139811d05521be404781608367035c3878a0313ea24fa09fce0303e62e9c5f180071ca6035c149813b1e322f9c023865f1d260eac59388550d8a2ea45f480db1cce3864194802517de13cc070809b0562146421a83f31eca0b047ba8fe70d3e1ec423789a913462604256872506863cb4501893f0c460aa44a389e3025624a42eb87211182066448e86011ef2058430182ad0532013a09dc02511662f8a099c255108104ae12781350d7204cc120408f97c6001c7298077118224a406d8e66804b2fa45f1802517ca023c075805c804b2e9c5f38be9008e1b1459380251d2620ec32f863908ca1c9c01d4025812a2e9c5f180e117d2001c1948ba90d8a00947b1809b086a1a7c5f283530a2e128c0ca8869031602dc14d82890176074c09d403b97c6038409f402599460b0432e8be3004a023c5f24025974e2f8c0038e530d8a2ea40238be917ce036c73386b9045a3c6470181f301ae0a4c1d5870f128e1e8c70c85190e1603841608f751fae08ec01282f717ca36440ca89970c32093c4f182cd0da213942708291036604747968922804b08ec5f18be701c22fa40238329004a1bfc1bf835117c900963628ba7008e2fa45f38b2717c603841948025032e00ec41d835117c900ee5858465027d00965f18be917ce08b437786e301c20ca4012883b06a22f92012c6c5174e2f8c5f485c1005a2f9c5938047161611942dc812b004a0d4c5f24025974e2f8c07083290d8a07fc01d80250f25069e7eb8e530d72069a11dc6c5174e2fa45f180e1188e074c3cc84a3060904fe5f281a306a604fa0d3c24f04a1036e5938be301c20ca412a80db034221041a58b0b0c72119412681a6845b2f9c5938ba717c603845f483290d8a08b40478be4845b08b47338255034221043478639049908b678c8e0303e62e9c5f180071ca6035c14983ab0e1e251c3d18ba91eea2f9c385822d042a1ae40238e19058221d41548a5d1fae093c16c82ed17c6095c460823a85db3de413a8be3000e2f9c3858a5d05b23c647018e53052204742f289990c06130c25e86190482006c0ae8d7f133908ee6bf8578845b3c6438786b9128e0b343398a5d05b1013e1f48649045a013c11d42d78e4e240a144c25f060a1bea0cfc19f099a1cfa10dc2db05dd05de44c879b02ed04be2ac844281fb3f5c45b8f75043502865f784f30d91023e070825f011a113416b407381c20ca45f784f300e5011e5f2808f0a76011c5f1826f011d011e02386c517522e9c04780a101fa2fa2023c357008d)))) (q (q (ReplayFast.packedGroup 6 0x1f40f08843015a04cc4288967114e399c29988cb14022df41798f631eea069a03ecbe7008a1dcc5f2815f009e3a4c43a896d0a4e36444998b271e323e5c5228b0d0c721cc423287fb06ce16ec6bf820d00ca04e424d80fc80e3017c01d8be317ce07b427382610d6a14f45938be5015a1cc4481406b97e21ad4130805f048200ec5f38069094e2c9c0e98be517c62274045405f80be2f9c01081c51c5a38ac4dc806b17c609dc4038be480d71a2c5f78be70686268c5938be30652240432a838d0db61404051405f97c62fb402f406997e209842e080aa80bf2f940a3827c80732f8c07081a300d61704034816702a605943408bf100be00e401d8be306522f9c7168e2b048a092c2738241024211841ce8a4508ca2c9c22188a301f21aac4588beb16be2ddc5be85ef01da038c58683c3167e0724213406b8d022fc401c803b17ce2acc5224069807600e43408bf117ce01a40f58a4480d300e401d8be7148a06fc2e08223008a1a045f88ab30b8211940df803917c603841948be7111238ac273806900e22c9c5f34069836e1bec04680f1054a02d4034824108c20014593806b0c72228c1ce844306ce039c07c86c50cee05e2038c0390d022fc45598639002a11940df805f17c603845f38e2b00ba0e8c52e874f077e06c44b4838d0686218433685c3025e0ef426c8367090e083436a405f817a2f8a01cc68117e200e455985c117ce20f40f581c117c6038423281e11076092c5f283530e721bbc37184e109ca028c1ca8363088500e63408bf1007601145f1832917ce03840998beb004a20f471688451086078441d8e2b044a01f426285650dc613840b3800104c6215403880c10f221bfc4a68b77018e17045f18039008a0ca40648e2b04161bfc01d8be317ce092c71680390112090410b89fb167e0c4421381c900bd032638981b6818f1ac40638975019103ee099893b17d500261c3800881f3080c10485b681cf082c10985b681bb2fc41318255058603360128bea818f2c9c5f687070d620e9c09481cd08460d0a060c20704221e42038cbef01361a7c3bd816900e2046a056c83b015902f60f684e70b962fba056c1e10115028e5f28e2d1c56091412581ed09ce090416d88b90a4a028a054c0bd17dd029e08285388147024c5f288b9096e02a428880cd05c22fea050ca5d14a902160128084811f21fc012853281170ca4053408586e214ca029c6bd134d00ee5f1805303aa0ca401d8beb11521a3a03ecbf1004a007a01dc05300fa014c12581ed09ce38ac34080e117e2009400f8465156609bc31481ab17ca068c01d8353010901f6480808b17e2009400f8053157e2af45f2873b126201f2045c26517c9007e2b2801f1375014e029808b17da14845f2408b8be22fb41d2810717c9014e5f1805300fa163404540538de62fc45f38be3065202845598053121e054c50a8901011d02865f1808b00f9023e16f8bea8117179c37b86ed0dc2092c2738e2b0d3625b45f2852706a622e4244808586121aac10687be80fb139c5f781ed0646001c04d83291c5a38ac34f82dd105a1dac04286c90f96279c532843b086e06440ed845f17d2092c1228a4d099a2f9448a835317d62144012818300f902165f78007013622cc19482dd071a0e0c1c4845f048207140418be7010a1c7c5f780070652026c16e8383071209040e2845f071a22cc17d8b270ca902165f3871f17d22fb431883d900b21f9c22e8329164e1952041c45f0322060203ec43b086e076c003832901360b7422f8191045e1a7c3e184cd17ca1d2c45c835307ca1b54428849111ea20c4244846515761d7c41c8ab90fa616443498279080901ee237803f00e21e1a01cc0e1079a00e40e9857a80d70b3c0a88bea80bf0304084812d17f5007e5f880251099006e00383290136006c34f80b68037006c55480070652026c348802504c6017c0038be9003e074c02c801b0652026c01e805704561bfc3b2405f8d460c1a00fc0070df6097c5f4832901361a7c05f8057114e18dc2ac80ac8037001c194809b003e006c0c5869f111600f402b805f17d201640e986370455017e37d838308c5015e04f808b0535013e41d87c70f9207ac5224045800e2f8a01ec0a305e9009601e802517ca0c845f440418df61eec0db403d804a2fb401e80b117d100f65f28ba717c6001c0128bed17d205d43608e67008201147298ba7007a00945f685610692386400586150d8a2ea45f4884f032e3c645f18f97074a3cbc1608be70e0a3a4c1d58e0303e60aa4178870f0d72251c12789a501fa03d4027404597d20112023c0fb17cd011602082c10c860104160883f17de2e9c5f1809b175200945f6804507b21b141d282e5032215840cf804707a60f64252847d106617b2023c8a5015e2f92022cba900820b0441f8bef174e2f8c651804700ae0ca458f88df004a2fb45f486370ba610dc1d286c503c2017c5f28521008a016c1198409085a2b2432a405f97c6037422f86fb033a1de403d81e680af2fa402082c11946011c41f8bef0ba610ec0128bed174e2f8c36283c5069206740f3808500f60ca43bc404780820b0441f8bef174e2ea40128bed17c61b145f4884f032e2f942908869029209f201ec02517da2ea42898041174e0e945f186c5008e015c39f849d00d6020c03e800d002a070412f805f17d2) (ReplayFast.packedGroup 6 0x1645f1406197de026c067806300c2032202cc0a700b22f9c0038bed02c62fbc04d863117ca016c29083530ff223fc19480af0d3e216403f80790ac101fe5f6863117ca016c29087f911fe02bc42c813c80f307fc03c807f053901660538bed17ce058c5f7869f065212c404d8a4d0f8612143e78469087603145f681770106158402c8220814f2f9c5f48be301aa042405381af0ee62fbc27c8be503360b6c3f740d5964e20ec5f181550652048441d810917d2064c32f846502aa1bfc3938b3f0c7e2f8c5f280d502be0d4c0ca81a30376066c3cf8a5d0216232c537819d0d4904863b98bef1166026c34f81210d0a1d3c4c7897f106e1ec2090c77317de026c459883b02aa2c9c09084f908621b6c4bc8be5071a1f7c286419d910e21f20cdcbef0f8602a20c9c35f02be2f920c6c6b9049d020604088e281930324235413f84c204fa005c2610015037613080dc804f096c0138236803f009400f40e5808a0392078c0f117c50106003804083070094262418185922f8a0bfc32917c505ee1f3881280372f8c00d8bf082ef001c16e4175804a213203bc2af00ed011e022804682d30adc03b4099813209a20acc0071ca6063c06b4155964e2c32001ce7d097e000c13c801d0f29054e0228a3882a301147298614800f001c5f1414f800e2f8a047c08f17e101a60138068810b02145f84025804a2fc20a1c89f17e104fe4538bf08277281c5f84139804e074209bc02707d904be47d8bf0825b009c1a7412b804e0ee2094c8df17e1048e0c68bf082431fdc5f8411b804e20b2089ca1117e1042e1c98bf08213243c5f84107804e1842081c37117e103ce55e8bf0819b2d7c5f840bd96fa2fc203dcaa917e101be55f8bf0809f07e4307884b10421ad408e403b8d6a129a013cbe300f609840138833007619ac3be8be8807702f40798be306522fbc30e809b004e2f94419826117ce2c9c34682a102b200ec53284cd009e01bc0668be3017a0ca40798bef0c3a1a3404d826117ce2c9c013883317ca056401d8a65009e052431540cd822e03345f180f30d1a28c2066c1bb00620f945f4404f81360e341c489670206202a01dcbef013600ea013c0f317de02f45f1809b00f60ca416e861d04c21a343e1810708be043c01f811300da06ec0278315004e0ad203dc261019a2f8c0798bef17ce20ec5228abd157e1f4c3e18329087202f45f7809b0d1a02dc11a88a900f5041e5f78be308a20e0c11a40f78e4e224c594875481e714f4130868101e62fb407b86b512da149c5f38be317ca034c5938be906a602b445c863901120b5a07bc0cd14222f9a079cbe504c203dc0798b2717cd03de07b8be30a7a1ad45f480fb97ca09f437c82da81ef2f94130853d0d6a1c54079844317d103ce0668be3145e1cc45f481d7011503c60a381490689039e5f280d305b614843fe40e397c62fa40568be6819b03345f2404f809e11ba066cbe904ca2f8a05cc045032e02e43ea40c9816e01ea05ec00717c502d60038a2d08c1029e053866717d5029e333868101c6009405e8be717ca0354424851706a6068c43f819506521bdc0ea885304ba097c165861317de0b0c299818d0e7a2ca42ff86eb0f3e297405380e317ca02f43cf8a7b14ba2df45bb8be71092058c43f80d503460d4c01284490446107c29c874b029e07d415c896712d202d424889f313fe25ec1b681b512f212242cd881f05a1029e33080c90d1617bc0538001072a06ec0d780cd136d029e5f280a7083d038e3408bf0819b1a143a7897b12d103265f280d50346145c0e380c9020a0b6c1ca85388193203405a81a504a6065420f8395037502f605e826301922fac066887f17e21bc445a40cd817a098c41986f70efa2fa2064cbe505ce1f2405e8be903962444386800106f62fc205ec0bd17d6199c5f440bd817a1b140128bf10de2112c2a281fa818f2fb430085190325030630282aa817b02f43e387c90d0220645f840bd97ca21245f440ab850e11fa051cd91066502265f280d30329004e046801280fb002449f81f31c0501c630a80950e1d01ae0cc80f6801300245f440379fae2fc41748ab3006d017e233875e80a709845f8826304aa03340be404f81e608d201dc07b046900e65f18329164e1a7452e8731009a1d1c5f28353015a0c9c005c8a717e1002601d806b00a6237c029806b009e002c038805f04822f9c01c803b1c5a38ac122876d09ce118403e839d001228444ac8089142211944d98b0b11d62cfc3668b770c86158c5f586c503420c42044c43f033613b203ec3ef17c9014e027800b00e201ac02f8241073a2f8c5f38e2d1c560914273805308c201f42328ab3087e13b435e86ab001220aa03ecbe717c601c406e80ad17c9002625a800880a70ca407d8276809f002c4598be28017017c120839d00762f8c5f38e2d1c5609141258b2700162fbc027800b17ca01ac5f381e110762fbc038805f04822f8c1948e2d1c56091412581ed09ce057c056840b004a098c453818d03061a7c45680a90886042c27d8052809f291431c873108ca02a4221830d0d7a1d7a005c03b17ce2c9c78c807100d62f8c02f878504820e740f680f500723e5c02283291c5638b44328e191ca618540058e030eda139c52e893312da1dcc5f28d9106a6057c0918997004a21d4027870f08c23a4c11e89470f46)) (q (ReplayFast.packedGroup 6 0xd45f180071ca60774018804301162fac01280d306a6046c1dd826313da380c0f980d7014e1b8408980dd1d26003c52e8f97097a0a14050811112b2364453d848f128e17c45f18f75000e07745f38fd700aa3c640a6874d1ca6399c5f580d103ea0dd46bf87e301ca13a446083b7084a092410780490c1e208401b803b12fa2c9c358403597da0f64318852107fd00c60218848801f2f8c0ee83cf024e010c5f180d30652044c1dd84050dc217442ff8387023900365f48be30022003c0068353083d00a65f18105000200a402182631896022c5f4402997c600a40828beb004a00044f686a30102312c5f780d30652026c05482db0cb601ac018803503761e9c098844e80632f8c5f78329013605dc23280d3012201040c8810b0cd21f2c1918483028200c408b402997c62fbc0828beb004a040c0408465000227b43518c4b01a6010c05482db0bba04345f183290052192a086c10b0b1e04345f4410597c60004021873b17d102a65f1800117de010c256809101360ca40548be30002034c021832900a610141a98be881531a7c0bb822f01520e243e8843703222fa45f181db0226034c5f5802506a61cec0458055083e036c08285d113e2164a090c021003a0482091c1f301ae010c74987a3128e044438741218bbe062208ecbeb004a014c06d859282372f8c19480530639044e5f180d30dda0d5c1dd410d97c62f9400d808b037609e435d410b97c60ca404d809107060102035c5270a2e2952021c04317d10126035816d009103360ec80c102c23d8a044c2bb04cd010e021815f17c9006e00d8be28087009404480430199011e12382310402012a013c027008d0426013881281e7009c0794043804e010a047c027011d00de0138036810b009c0424025804e009207ec02701f9041e013811c8207009c0be40fb804e1ea2076c027025d03a6013817481b7009c09140d5804e044a067c0271275033601385648197009c43a40c9804e14ca063c0270c85031601385328187009c16140bd804e0dbc5f840b9804e040a057c0270199029e01380bc8113009c1af4083804e208a040c0270ac901fe29980278d02046c0138be8803f07bc00f407b8b522f8a025c27502b62fba00cce530ede00640f14045808a394c02540799ca60af4032872104da05a2039c83b17cd01be3cc826a80db07d42cb406981a6032a031c2cd01d101863b781ee80b32fb4049808d021a06ea024cf75033205aa013c02717c601245f2402797ce2f8c013853d0d6a1a7422180fa804f009c5f3404984c201a40e9808a804f09840134047940214ca01dcf7517da180411c8f7905a5009e01d853d026e2fbc0968be508a22f8c023869d0a7a04dc5f7802717d22fb459e8759080206fc1308138808f0a3401c8be8807714f409b8bef025a02843f885271066011c5f4853d025a114422981070d6a1a345f1813910b222e401d80b9037617c402440478a7a04dc5f7812d01422f8c5f287f108a6114402385271066041c1bf86ff17d21c9c45c803b03760c040ca404797d21e64045402782ce0594498401f9eca2fbc1f980e8800300045f6801f17ce009c0898f97008a394c0a88e191e5a380c7b28111055201e43878e93128e00240dc813502e6225403181c2804f2fa4013801f00022fb45f38b2702861b0c06d40279cce2fac0228e5317c600047968e19004e011c5f3801f00f23a4a023c04b0e4222cc78c402797ce007c01380791d25009e5f188b31cce2f9c5f580451ca6380c70c82a9001224a45f18f65000207cc0888a49091e1ae4023804b02e602640de8bef1e5a22541218059003e2fb47eb8b270a32050c48e802702b63e5c148811d018e230442380728097380c5f381110552063200fc12b17dd006e5f28353011100065f38be900de01ec5f78be317ce053c04d806f00f201841948be9164e1a7c012801b00022f9c0a7806f00f23a4c70c8009003e2f8c02588b31e31012e4098e531c0607cc06b893f0cc61c3c4a382a9026a186c7cb8f65059a0edc0e18059084a012a000ca450eba159441e826303060afc000845f05fe00fc03680a9037501ee5f5807b08ca204c2ae407b84aa2f8c52280ad17c9007e5f18be700de0ca45f48bef029e1a7c04d84f301c2007c0378be9102601ec0378bef003601cc5f1407b8d822faa00fca4502662fac012801f0aca138413180c880f3010c382406f82562fba031c059124a012a030c32902ed01665f18bef17d2026c02c8be700c2018c3648be317de026c030817f0b16011414e805280c72c8403d8b0b03c204ec0bf8be300a60afa030c69f17dd016602c82610259016621c8bee804f3d945f78fe70762009a025cfd71eca2fbc03b804a808703cc03787d317d2029c02185c101d9010e0218be88097090c0ad82948087029c5f6804300b62f92021c04b1eea01645f18be7000e394c41d8e03014e2fb43b981290d3a29143a28fd708ca1bfc36087271cce0ca45f188b31e322fb434e83a517de0fcc04d87450dfe3d940f980d705263e5c50487c3033635fc204815d0222010c38786b905c606ec11e89b5134a0a7c28f88a909d206046c7404b97c6001c0538bed00c62fac1af83290e821a8c03c8773149629345f78be50a4e012c1a9850d11fe01841908029018606dc04089ea80f32994526406397c6029c5f689c480b3) (q (ReplayFast.packedGroup 6 0xe200bcbe317d6033c010801d097a05bc78c8fd71e5e2fb40038e53065200947338be70c6e17041cd8b2707fe102443086b10d6607d43a7891b031e0a0406b8a03047a188c00b8be306520164268810e802f3e5c021865501463a4c48f86b9128e021405c8673116e280406187210ede3d8c232891d009e103200acbe300062fb45f480e70a422f8c00e800317d20d4c0698066801300245938be6801f149c28d896c80132f8c007809b01263d8c004400f97c6034c5f4800317da016c00a800f001a00a41948beb004a005c5f1800317da01a45f44017808600242e4840b1ec6098c0eb8799018a2c3452e8a010dfe19544b383a1085a0ac4266840880132f8c7018be901a60ca40218e930b92102c5f1802917d600940068263018a020c7eb8be9002a1e640018e6703e602640078f19075625dc07a8f2f17da034c3a680071ca6002402680db002e3e5c4b68d911176149c6bf81e900ca01e40f283fd00a21ff407e82cd116e0524294804f120500565f180d3008627745f4400f80060fbc5f4400380062fa2002c0c10522041a001cbe71afe2f8c00680050052003c0568beb004a098c06480db00063c640a980071ca6399c038823d00863a4c4a387a31c32025438580cf1fae146400480d90af204d41db801513461c94460842500320184013401597c6000c78c800d02a6001c72980291cce01c411e80431d26251c3d1851917d602540048e1901a602f400780ad04c6009406480d9026a0edc6c8874d164e1ac40a2842500c20064701832900da276c7c380db019e1c2c7eb801b123606ec0fe844303b2012c02782911f2e041c00a80c0804f2f8c78c8425164e02f428c835301a6006c0138285002a068c03b804703760a4422181070936030428e8600804f01241488107104203347cb860109ca18dc4df400f800600340148e190e16055431f8b3f001e01ec5f1800317d60034014809500863a4c00480071ca604d47338929164e03b40aa80bd01a61d3419488c1004e02e40df874f1c061ac401789791ec625b404d869f09e6042c01f8474801f2fac73e8e7f118a003a013cbe3000600340038e53005201c40218e93128e02f40aa8beb01a61d3401280c900623c640a980071ca601c411e87a3164e2fac0678fd7004a3d8c1388015004e061401b40319c0600be78c8153000e394c7338071047a251c3d18519076e10940308e1917d6033c7eb800900ee011c1488107018236444b2400f97d6148c25c82d8800b010c5f180031e323a4c0068be702a60eac0038e530052399c03889470f46034c4ee8beb004a0d4c194831904c60314041840b03a6075c0aa8b3d0ab2001470c807d1fae2c9c38587990892380c01d85190012297415482d9125204d446083b7084a01840178be306522fac0128027001d00be7b18077008e0a4408380c10c021bf428d87fd06f20b6a00acbe306523d8c1388a01001f02944b3400597c6000c28c800d1e320d4c01480d30e9a001c72983291cce2fac7cb896d031e010c0658d9114ea0264749840b06320eac0eb813f17ce380c2f4800f02461fec6bf807101de26d433980fc80072f8c1a9802901a60ca45f58025000a00ec0018be301a60d4c002803b01d60052001c0430196102c18c89dd03a61e64131813f01b60e0403f86a3000600d4403805b0c6e0acc01980e706920e84303860d0296170c497843f01fe104a00acbe301a6145c1118031002a00ba01dcbe3065209740e7831e800b2f8c02185c1000a022c0e9804517c6001c02180d31c0605640068beb0052033c5f380d51d260d4c3a68e531afe201c088848f0cc6251c02e8be300863a4c069800502b2001c7018111091e251c403800d17d600a40678be701c618fc04580d51ca61a8c0208be30d46010c002808b03a600ec2ac80b0808306e403580a712b2380c0218e9317d6033c7eb80071ca600247338041136501ae03580a712b2380c0218e9317d6033c7eb80071ca60024733804080d7178c1a2801a80bb031c2328d9100ca186c02e805b01ce00741cd85c302ae11ec52b405d9f2e3f5c00380091e5a225470c81c304ce249400f860f020e20841428048808b12a40184041967e38643f18045055214ac01b403b97c6034c40382b300860014045800d17d600a40678be701aa00cc0a682db0292052c07883870736170c1de81570c0e1834080811917f500ce5f180d3100e0acc31b805b0b820ca423f808d0f320d241d08521082500165f1800d17d600a40678be701aa17040698329004a098c12f830301b60324351800517c6097c075805c800b000c40380e700660d2402d8637056600741c3839b0b8600d420684130f2a0ef4303860d024a0a1c080878108fd000e5f186a3001a00a45f5802501b6001c0678be701aa010c7498fd701a61d3472983290012399c7018d7f117636440f98111054e01940f280511252035c0dc8037118239f4001827b000a271a01bcf2d112a3e5c1338925003e183c08388210092011c1388364806b2f8c069832901e202ac04e403197c61bec00981b6801b00345f4400f97d639f473f81710b4e148c46284bb1662156a006cbe3008600a452e800d01a607541a9873b02f2046c03588b9003606ec1be8120801b2f8c01480071ca6399c006814705b603d40078f1917d201540218e931c0607cc04c83ab0246) (ReplayFast.packedGroup 5 0x2f8c001804300022fbc13b8007000a09544b68be50a4e0d343ce81f70e6a02cc0158be9040a075c10e821917ce00240d684651489001e5f1800300860954070800517d20d2c3f5832b17ce13840eb81d3039e2914145846517ca045412c8339036d00165f18003008600045f7825506522fa416f88bd126500060018be9069600145f1800317d2010c1a5800700020ca404d817704aa002c19581d30efa0a941638be7010e1e64006800317c62fa4021834b00020ca404d817704aa002c19581d303222f9c42086c102f62912006cbed01aa1b0c0d085590dae00b435780b5023e017c01f400b97c60384499400580062f8c021832904aa101413b400397ca2f8c001800706522fac012800517de000404d800b0d3e02dc05f805700a6036c17c889280172f8c003800517de026c001832900161a8c09f80b680172fac08480c6800b2f8c001800717d6010c0c58005021204fc06386a3054602ec04f8be900132f8c08480d306520d4c045840503ae2c2437f81f1044d00165f1800904c6010c002846504fe2fa43ae808a800b001400180090ee62fac2e2800b0d46031c079818717d22f9c0cb8b270c720d9a005cbe3000e000c004826317d6032c19480b700ea02bc07b8be880132f8c0018beb000a032c2e2800703163f5c0218e931f2e399c72988470502009406280810d46119452988931afe3c640c783ab01ae028c50186b9128e19cc3d183b717d215e446084250112007c30780091e32012c39381df0c6e1802004c821020e177c39d400597d2000c5f580cf0316001407d80e9011e119435185c500e6165459486390e4d0016004800517ce18dc02d884906a6000c0058be304be004a005c00d17c62cf400580ad0bd100362e28197046601bc0068226800b2f8c002825f002500165f180071092000c5f580cf03160d4c01180d3065200940078be31e5a001c4248e9300062fac067818b1fae00247338e53108e0a040e38025000a002400888490006075c5f385e90dfe2cf42e281970ab20d9a002c08b04c6036c00580c50d462f9c2e28a5313c23c6438580951ec614641d584450d7235fc3118071136a19cc2bc85d7012e018c460804b0c020012007c7990116102c0bc826301b61b8c0758055018a1a8c2e285950abe0ea411f803d0baa026c30b8229071d00361d0853f01f100265f6800317d6009431b800901b6002c393400980122fb431b8be317da022c00981cf0dfa037c3cc400980062fac5f680fb01d2119431b872680072f8c0698029001a000c5f6800917d2016c00a800f0032005c16d87fc80332fa4006802917ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000000400050000000000000a0008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000000400050000000000000a0008000000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000000400050000000000000a0008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 103, 156, 158, 174, 202, 205, 210, 219, 235, 250] 0x4000800080424000000400050000000000000a0008000000820100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
