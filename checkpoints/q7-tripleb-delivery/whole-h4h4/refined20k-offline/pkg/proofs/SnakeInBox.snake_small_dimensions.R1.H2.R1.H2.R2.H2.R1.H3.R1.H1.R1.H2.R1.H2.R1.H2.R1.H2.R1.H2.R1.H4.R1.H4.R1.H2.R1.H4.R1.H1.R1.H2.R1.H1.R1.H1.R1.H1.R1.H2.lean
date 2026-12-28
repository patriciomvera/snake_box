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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8bc61f828285a32c9c16842ed84e62daa16ccba317f90b4e441888102f50b465598b12845f08bc5f442bb97d622a465188a0856f29f452742b5934a269c5fe42b3972e2e845fe42b18b6e31ac2dc42af97da0ab4634840a855b103c5f642ab90fe2fc2154c1ab0dad0a9e1a9831c853319e45f84297923e259a14ac3c5077e05e2149c1a10b610a465f88877051f2e145b6428d97c60ca4046811285170634408883710150a2612a831c850f0c7462c8316850b12c42568180850708a45f4428196fe2cc45e4427f91d223ac5fe427d933232ac4ce427b96e22fc213ccbe301360ca4089427395722aec0bd42719352268c0c142678ea626a44b542658a7a1a02129c14702920602128c45308a205e2127c4f517c509364cd8bec8477110c21f81788473111c2228178846f105420d8180846b41ac83d41c5838a3b7a119c1c51db908c60e28eda8443071476c421b838a3b5a09dc13b1be5085e09d8df0842b04ec6f7420f827637b2106c13b1bd506ce0d98de4840b06cc6f14201836637820ffc1b31bbd07f60d98ddc836b06d46e341fb836a37120fcc1b51b8507de0da8dc083eb06d46df41f3838e358a0f8c1c71ac107be0e38d5e83db071c6ae41eb827235020e0c1c11a6107a60e08d2e8387070c69141c9838634820dbcd13039206dc68241e7839234020f2cbe1128d078e3e088da808b2f8c022810e83c311340bc41df97da189c0e6c3a5080d072e3fd87fd17f901f603e8178838b3b4c0008ed4837f22b445788b11166060c4df89c317f906f61128be883732af455f817a816f1e9405b8bea836b36ec0c68dbc836737646ed81a383462fa20d8cdf51bee06be0eb8be88277379c0d28de8823f363c08f400b801636846c781af001606ec0e38da10276354c6b18d750016368c6bf8d88835f359c6178d688277363c6a48c251a95002e0e5813b038e35940dd8d57038a351c0e08d37036606c40da81b9037a06bc005907920ee331a005c00b19a906be0d78ce2837b06f467641b9837233ea0dac1b51a1506c60d88d1a836706fc694413b838e06ec09c81c1038635e46bd8d691ac6354c6aa8d4b1a8634c469181cd036e06cc6818d0519fe33cc09d8cf0839b344c68787d2839735fc6c641c9839233bc0c38cf0839306cc67941c79ab2064c6ad41bb827207146a24139838e07240dd81b70366345468b8d0f1a06341467f8cf3027233c20e4c1c31a49071e0e08d32838b07140e181bf1a4d07160e08d34838734740018d1e838334ac0c48d2c837f06c40dd8d18836306d40d88d08836b06e40da8cf8837306f40dc8cea837b06f40df907720ea33120dfc00b19a506f60d78ce0837706c40db8d06836306d40d88cf6836b06e40da8ce8837306e40dd907520e6330a0ddc00b19a106e60d78cde836f06c40d98cf4836306d40d88ce6836b06d40db907320e233020dbc00b199d06d60d78cdc836706c467281b3036a41bc8368cbc836b002c66541b3835e33620d8c1b1036641c48378cbe8367002c66641b199b606be5ef8cd680172f6c66440098012322400541ad8012321c00541ab8012321400541a98012320c00541a7801231ec00540078012317c0054005800a303400341a5800a302c0034193800a30240034003800a301c003400180023014001418d8002300c001418980023004001418780022ffc001418397c22f745fc418197be2f6c5fb417b97ba2f845fa417997b62f7c5f94177979e002a0bacbc3001505ce5a9800a82e32d44005416f952e002a0b6ca95001505ae4a8800682d3253c0034167929a001a0b2c9110005055e417800682ab20b40034153904e001a0a8c825000d050e411800682831ed4003413f8f66001a09ec7ad000d04ee39f800282731cf40014137800e1cec0024133800e1ce40024131800e1cd4002412f800e1ccc002412b80061cc4000412980061cbc000412780061cb4000412580061cac000412380061ca4000412180061c9c000411d80121c84005411b80121c7c005411980121c6c005410b80121c5c00541098e260022083c70d0011040e385800882031b3c00440ff8ca2002207ec64d001103ee29b800881f30eec00240f787720012077c3b7000903a61da800481c70ecc00240d187620012067c3af0009032e1d5800481930ea400240c786ee0002062c3750001030e1b9800081830dc400040bf86de000205ec36d000102ee1b4800881730d9400440b586c60022056c1b70009029e0da8004814706cc00240a18362001204fc1af0009025e0d68004810b06ac002408383520012040c1a7000901fe0d2800480fb05e4000407b82e2000203cc16f000101de065800480e703240024071818e0012037c0c5000901b6061800480d703040024069817e0012033c0bd0009019605d800480c702e400240618106000202ec0810001015e03f800080a701f4000404f80ee0002023c0730009010e0388004808301bc002403d80da001201dc06b000900de03480048063019c002402f80ca0012016c063000900ae0188000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b3a0f6c23103da10cc75f41ed87fe3b320f4c22103d210cc75e41e987fe3b2a0f3c1e7042a035c6e8820083cf06c46fe41d183a2083c0ff81f71b9d07460d88dfa839307b41ad83e303d207240f3840082fb06340e8819b02f914160008941123113f60c4808d010d13e65938b0c89e31ad412743e180020f82181cbf108721a2c1818c590cfd13a61818bf0876306241d8437980020e0429f837889c7069c5178a9e89bf06340e7819d02f900260048bd282a300040a8428986520a22114c0e5031202bc21d825f0451137603280730941136e2538c230941135e5268c9714a9132618a8c470631131e5f8867f18b219e2066c1930199131633e8bf0898319d45f844bf914e2faa25dc8a317d512e64528bea896f22845f544b5800e243a235c46b17dd12ce0008918895306b4383411382262f8a24cca0917dd125e0008378892b000c3c0427d84fa2fb2249c99f17d912464ce8bec891f06340be446988d22fba236c46d17dd11be2378bee88e711cc5f7448d834e14e2238c47117dd122e0d28832890f0624043410d821a2f8a08bc11717c5043e0878be2822304445f14115822a2f8a019c187006508ae1158be8877b00141de4227844e2fa203ac00300e912160c6880a857b0af45f542bf857e2faa1b5c00706d50b061608bea881310245f64483909e2f9a208c41117d9101e2038bec88ff2dc45f8447980122f4a23bcb6b17e1119e5b98bf088cb2dbc5f8446396da2fc2230c67717e1117e0c4878687eb002438a41f98b9217345fd41c38eaa2f9a06bc1f901ae36bc6d88da71b4a35fc5f1814f1b1e36546c181c303df359c3e28d6881af07bc6c783f517c635fc6c181c31ace035c6b4445d89460a1425784ab0486091c5fd445b87a60f640bc445997e22e9c43f83b888af1b0c0d081b481cf03ac073817888ab15240bc444f80121bb438a440b97da101c205839900860602200c4011a2107be0f78d9885e70bcc81f444785e640f21fac1ef1b350f8e1fa8d3c86b70f8c6a640b397d602cc1ad82b8888b0a8461d82a488873d0c20e8f44888339f445a8e7e887b3e145148f8688673ae40f88eb688633a2c7468e7d1cfe39c462d8e68885f3d0c4d58f44883302dc0588417913e2faa207c001086e0f82127c3a50b7501161278be301c20112206cbeb0d8602ac15c43cf84e20f3c0c1422d845a2fa2202cb7f16f22ff216ccbf105b22ff45bc8b6e88072f8c08b8c1102250d4636182b8860f1d3c4b34259906e20f40bd41f186a22fac47f41eb84ee09d40bc41c7860e2fc20ddc40d17d906d631b82588367061c3a4413b91ea22b4452413997d6207c45788a2823f12bc2558bfa81eb3d0c2168f448017100c202813b036607046eb81b503e207ac00581390376071c6db8da51b72359c6bf811f1ace369469c80f517c5047e6a08d55023e35a46d38d4b0f9d047e6b18d511ac235dc6c4811f1b3907ae0f58d711afe361a0f8cd7f03e236246cf800b1b7110160d88e008807384c70141fb836237fa0e0c1fb080607bc6cf81c103e2362a201cdb503de36646c78db31b4e30cc6d241ef838235fc6c341c3836e35b20e0c1b703d635ca0dbc1ef080610140e081c3080206da202c3f51a7d100e1f18d4e8803100468687631a1d10065f68be91a1e017c68643ff9d8a001c76343fd9dfe001478043fb9f660c347da43f9a01e2ca480842f385e640ec347903885e70bcc5f843f7a0b606b482e41f3a0c6002483241f183d635dc0f983e30376354a0f5c1f107ee0fd40f543f787c635421facd3917c6027469d43ef9de60e9c77842b985722faa1f6ce7d05d239fa1f4cbf105a62daa1f1cd49016e352a114c091010d08965f88b7281032fa4112808104510f861cf83d306f10f7e0ac8180879f249c4b743c980020f1c1c0837886eb2a444a5437397d61b0c1ba8beb06e60eee055818086eb2fac0cc837487732fc45b541e188920782161c2c317d50a7e0318067053d0ede33d8bf0876b2fc45d28ab316d509661d285b084af095c12c817887671a5c16682a08763096404343af8a7e16441d6c5c30b8a06021d5c0d901ba05e21d4cbed08220c321cac9bd138e060a1c3cbef125629745c0837b94062fba1bbc68b0a8a1a021bac2c905810dce15c82bf01060dc6165818086df28cc51b818286db0e742e183698b7630fc2da430388720c0a1b3ca6f14f62ff21b2c86110ba2ff21b1c85f10ca2ff21b0cbe917da0c4431882f9080e0894065835f81020602179d03920760bcc5c38bee86b32af4585434f92461a7c235434d92ea05944b54349987a08aa168cb3d05a100d601a8be2868b2adc55a817a8683102c5f6433b9c62391a19cce7d059e39fa19bca7d14ad0cd664687f085b32e6416c433397d208bc61f828282ab18dc206414397d62f9c0a18155114d06a681181a920490cbe7c284b31f0d0cb65cc8ba305690cae7b08f70864f3efc0d38fc0861f411418743238d1a19e2190c8a917d50c465f68631081506ae0d5904e861f06ac82642fb85f62fba186ca890a462fb2183c67f18a619d20abc31718a20c4a0aac15702aa21320a1c14317cd0c0e345867885ff1a4433d42fd97d208bc61f828285f711bc632847085f32fa4318828285ef3fd42e38ff685e740e4350903a835741240d5904a82a3246c48c41438286054442642f197d2)) (q (ReplayFast.packedGroup 6 0x1a4e48d89370965053e6d3814f1b491a3e02c8a7d17d91a1e27984ea8d0b1eec3df817a868b05ec1a2882105151a0e5f88ba908c919fe5d486c5094d012601a8049006519f631485f68cf7088c10f85b88cf307541a981568ceb0e0c33a467797d201645f486370342074c0de46758742125a24ac365092919b61d682b08113029404446698d4e1a0c34046658fee1fd45fe46618b6216e41ce80a70301181e303896e8cbb108c0c046598bf22fea2fdc34b0bf5195648e84b28ca73fa47fc42499c5609247164651832e1714158464f9cfa22fc73f464d9ef23e2a325c79d082d06de6bf81b6846b070c08741c9846a070c0e446499e423cda26ece2b10b638b201bc113021e137401b81808c8f044c01b810e8c8b2fbc04a84b105f5130e7c284c31f0d190e2da8c690b7119064618182871f2fbc4968bdb071d18fe04684448c7b1b1435a84648c6b394c72d46338d1a1a02316c353062d182612c860889c72af430d42b598d616da09fc13f11720ad42718bfc8c5739f44618e7e86df3e141b78f8682a712e40a9841680132cfc0044621964e2c2a30fc3a30b61186e48f84b28c3318e45f4461387ae0f440bc426b84d209ac0bc461184ba097c0bc460f9dc20e34771460d9f4e140c7d445e79dc224b477145c18b82179a305c331064a2fea304c80d0909180e45686028c0f322c4b645ad97d622bc2d6415d9b4e36940ae8163030118161d183688c0722cc5fe46019efa3e3a044c089090d17ee0ea83128be7096458545ef965e099a2f6cfdf1fda3fea2f4d0190c72406a2f3c5bf17f5179645881828bc70d545fd45e19cb639c22efc969194a25aa2eecb2717cd17562df86210b71174e3a681b28ba32fc4130869108c1173630d85f68b930c941a1828681672fac36181a10165166e2cd8bea8b7b036c06f8178857b0af461e82be8b5f1ad436284768b5b207c25f42bb8b6212740d180b7057516ae05b80af0fcd05ce0b88173161916a659b8b191625161634585848b4f2fbc1c484ad08e5145e5f582c9032a0b0a1a7c34f17dd035628b80d509d516961a5831e8b471d3c0d945a18a8214fc0bc4559958215645f843b1889a036c1d8459f830609c449d84928b3b238441d88da8b371e6445885998642326425c45978d421a2c23245938076010408a458d847a090c14245899706118a161cbeb0582309c161434997d20d2414145878d221616350846288ab151c22a4347868e0d745fd437f86fe125a2c1c3a3092d160647b8bea8aff0e0c24b45578aae15540bc457d813611aa2bcc83b164e2c2a2bbc68b0d010ec6058808d076115d63dc845e8a07140c5358bee8ae70f6c1ee81788ad72f8c0e18a6514ba043c2b4c09b17dd0a062e086ab0b7506b653181ad11d60a0208bcbe3022e3074088419f8d86067c2d8456597c60574295c095022508867e78fab044114667c48f988a233d9c7bd450d9ece3dda285cf471eb507a60f48f328a0f3c7479943ff9e3a3ce21fec3ff07f910ce7418e9688033a0c74e420d841a39b21fcce571cd90fde72b8e7283fb07f472343ef9c12388a1f1ce091c39086e0ff85191e9107fe0f484331e6907a61f181e903fe086c77443e387de3c7a0f4c3e303d2144475743e38722143474c439185e6142c74242f3841a141c737420d841a100472c420d83fa0fe472441fd8362083471941b1836207f470f41b183ea06c4705408783120364047826b010d07462958390836f06dc6ca81d107ee36b20fac1b703ea0f8c6cb41a983520bca28ec51d05e5158e7f890008ac33fcc7ff455f9fe23ffa2aecfd51fc9156e7ea8fe28a933e8c11945439f023e5229ccf831f2514de7c08f928a6b3d847b945339e7e3d4a298cf411ea514be7a08f548a5b085479441c59d460712294cea50389149e73d8e8e842f39e474742059cf63a420fdce4f1cc5002e0058e3e836f07ec0db8d6e83f735ac6c241f3a0a607ca0f3d05320ad035e06b8e268017035c0058e288383079c70640d78a4e07ec10b820501ae07046ea452783ce3842291c1e71c1d07ce82a81f28357411c0d542f3a06a0bca223d031088d06a680681a88a3b402c0d4435ba0120d6a1fdd00706b508ce7d8823284633ebc11843279f5a0c9c1fd8fb8864f0c9c7e245199e6210ce1f78f1a842b3bbc10a420f9dda083a100ceeb04010ff677381fe87df086c21983fd1dca0fbc77a43fd87fa3c0a219cf0d1e1d071675a81c483ef3acc0fb41ed9d6207b21ffcead03d1086e288821b07fe3aac2198eba87ff0ffc76445119d2a1436740850b9cd6141e72a84019c8a0fe6717820d9c3607f60d88e0683eb36ac0e841b187ee06c410681fd1b9a36a40fa41b1836237e21fbcd9307c735ac6c041c999fe072211accfd039107ce11a81f307ee41820f9c1f320d108d611a83e307ee417a1f1c1f320cd06a60d4902107f2405a0d4c1a920550d6e1ad901f07f240521adc1a9205108ce11983fb1f7908ce1938fc8846308c41fd8fba84630c9c7e3422184420fec7db4221864e3f0a10ac21504420fbc77e422187fa3c2a10acf0d1e2d083e107821507de3bea10ac3fd1e11083e7868f148403080410783ef1df1083e1fe8f0684033c3478941ff83fe08041f78ef684030ff478241ff9e1a3c420e2c1c503fe10cc76141ff87fe3b420fbc23303ee10cc76041f787fe) (ReplayFast.packedGroup 6 0x125a3d7cbed00b6146c20347ad83020dc404c806b0eba1d9c06647ab9626326c58447a98dee075418f47a7836a18dc1d28c7d0b65123e0f5854b091d11e65d784788f4b247c25947a18f8a292a2d2c2550b491e7e0f8834b09711e6e7c58f8d087a3dd4286479786520eac18a479381360a723c8c32901c20c523c7c2a3183e0a92076c0ed0cf11e1e11f824705091e1653c8a4a8e9339f41718e7e8a4f2e042f3446197e21a3423042058a4e081473e8e7f1cea39a462d8e668e232f8c194856a8e1f10d452546d394ba295a2f3cbf108c6328c233459f83aa1b4a2aec7b90f7a06e226fc18509bd156e7a189c51e8904fe460813e846708cc2ae42018466156a0f6c1ed0401035e06b8e3a8abb1c3c2ae42318e1e3f8210ac2311f123e72107c20f0bce0854795456d841e3c9a193c20f1e4908c6193871081e73e8411840f181e203ca19fc33f17c50d862cf8bec85f30be41b0406d8ada15c40364549957a1522366cbf104c61c6a33dc45b02f211543a446758dee0ca407081d50b4910fe1e8843f0ce915f65f7869f0af90ad63668bea8447087c11182b50cf50d3e48f834e8aff14fc1d1857e8f072f8c2798278868b04ac1a243e18a8e10dc1c183e08f0321ac3c4879708bd192e3258bea879314fc22483a307911dfe3178355089d1b3e3678e2c87df0ff41f7477d97c6051c13c452b8a562f8a20bc41717d51dee5d284668ef32e1423245518aa2154c0bc477797022fc23bacf9f04610a465f88abf05211dce02c80328ee306e423b468397e22e14436868281e703cc0bc476f97c60384089476d95662fc23b5c2610ed30ca4150454d822a30ac086454b8a9615340bc452381e2121a1a2c127024621a41a2442b8a46156a213c42708562fea02fc05f17d11d9e03180670541100e5f1809308051d967c587111f360c9a3b1ce2b06c638b2125ce2b049638b215ec2bd17d51d760378077054101ae035807105411d6647b88da8eaf29f4525442b9e8610ac7a244279e8a3d0c2138519885e2fb2262cf4318e23d12215c9ab08562fb2110c519044111865f8846118ee13120b0c5c102b605841d640ef81de0602036c3ad053a01b4151473d97d6399c2208e711d0d17b631485b718d61cf20a7cbe31afe053a088c3fb0e1e17b2016c02d02211d560dc84b286e30b241b845b997c6034c13c41f98d221a02067c5b1019e16e20a6c0e10dcd052e0a5814d03f2094a32cc5fd0cb110c674684311cce39c23a8c31b18560c4a3a6ca7914951d2e5f681bb18ce0d023a4c39f086e15fa3a3c179075600ca327c64f0c56060a072c0e50e851d1601e804302191d0e05784868e831c3c7ef456994ba15a439b438781360e1a39fc6290b611cf631485b88e771f243e3817a8e732fbc1c4846c8e6f299452e846e8943128c63384a088db2fbc2398c1d08d91cd61c481808e67299452642f997da2fa402886310682011c17c409d813a2f8a398c87f174e2dd2397c003097a0602396c19d0b611b5e01f86d68e57061414e4729928612ca393c42917f51c965938b148e472c9c4b3472194ca2974235471f926a054238ecbed085e3d2a38dcba708ed17e6087806b022117362fc85cc8e3310d407085130d0d027e14e809f05411c5e0a5814d17f50bb607c818080bf017c3b18bec83eb2fc45d382ec829f06dc0fa814f1b1d1c563b085a28e272fbc38984688df32fbc04d86f90d3e1c4e639846a8d8f1a44235460f94fa1f0452544cd94ca0c342668a548c1b06940c14549871a12ca291c60d0a910886363860d04410c9e306832687fb183c29143918bce0ff2100c5e70401072630781c907223a72107c5e7041d14b62f3852c8383183c0e040d78c1e035a0ffc60f0bce07240ff41e98392183c2f381e8841b183c0e4820c85e7183c0e482f28437072430785e704363d6a2f4c1c90c1e0e4474b41b18c1e07240d841f58c1e07240fa41b78c1e07240db41fb801607ea28ec5e90a3906a62f481a886b717a41ad43fb8bd20fea2aec6c70ab9156e363855a8463183411842338c1a3e9411947118d8e3f42387c6c71fa50e36496838d17dd1c363dd8a4a8e17073c0e981788e130c6c618831c86f72fbc0bd891f06f5076e0ed81dd02f109be439886d17d60d2c1378c3106351c1e19c8e8a8e0b250430d470381c60602380cbef086a0a1417d46ff97c613d437ec039021d1bee73e82e71cfd0f1e1e383cd02f11be65f7809b0d3e11a2375c5af0d8621fc5f546e786521322372cbef09e60bea36dc1d506960c6a0fec1c90c1e38640fe46d994ba293236bcbe30222306c08a46d58eb61d2c0d9426f90da21cc5f5826f0da70d2c18e46d188863cdc78c8f208d9f38ac42f8be6882f12dc64e84168c9723dc43e864a8be72c9c2f946cd91621e6425d4287850e0ee2365c0e106521bd426446c9861a29f420346bf963e2c4a005c60f1c061afc00546c79f9615647e6460f9b92063c6e545e98bd22fa22f3c5e70c1e2fba306c60d17c51afe0e080d68d731eec3ce845e8d670194031811282d71d3c183816b12d11abe1d2804b8c4e16c201ac04b006a00ca31cc6390c522c32355c4fb0a022fea354c1d503ae2c2a284c50909d51a9e53284f309ad05565f683a502a91a9632285a703011a865d38ab316e91a761868a79094d1a5e31c862916251a561ce84ad09b5))) (q (q (ReplayFast.packedGroup 6 0x98421c82fe8e7b1cf442540fb81f62fea452c1b707c5228e79d88a19e9e20b244ac8951ed10a86348809b05411c767c5871d1ff5208e78c8822904f394c72d83f7104d225e49f84e290833dfc7c7482387fe21a4418842f1e5e141a3f6ce5305e610cc41583908eab39f473f83ed1045155e009800f0aad123e00b8013091d14a609281290ea9137e2a0825d09bd083e294820e838b0714107452d8a5214b20f3c1c50a5906ae0d581e68a6b1fb429a482f8fda3dba416c7ed1ed9035e06b882e83ef3a840fb47e19c6e20b2030ca7900c11ed644b8bf08c672cf4420425b84b618ca33ac53d0fc1149e2938bf084df098c137458d84aa19d221fc53f087d15fe21b857e83cb0e9c0f240f980ee03e2088cf7d0221125e6d38da50f6a05721c9c393092d0e462c6839085830ae403382c083db3a1c20041c9839207b244fca790a15226e19d83f69133297452a489796fa119a326c64d01e520c67a68830912b3c84442486f90de129a447c077093d1afe55486be911729645378a549113166c2d68182910f1bd42318b8517e11ed600287b489832fc413686f5098108c61188fec8e3b3fb40798740898b20c4262871c8fc31bd43f048859e6e21a2413c82706723a1a43dca5d149921de53e86850da520464088bf090eb057c0b048719d3e07da2c1c25d0c2207842c1486f80d2011c077486b9c6a20b23c6cbf11552149a162c0ab05891d0e3c6874290d33d2c418486781260a6a431c7c50db121865f88ba705a60ee2191c25b0d760c8a42fc06700ee128242eca5d09ad1d0e43586b8877b10541de40e781ce1d0a42dc33b1cb9216619d83f8877710d414283ba90ab3d0c7a2855b13822ff2306cf851f0e130c30648539e463cda306ca370c1921467a588311ed10a1e3848263050d213e2c780050c9d209e72e8e670e7a39c4413484d9ef21d921ddc4a709460e641dd484b9d3607b2424c181046e0ef2176c4a700d20bb2191c55915660c8a423c39f092d11865f8854b08c11d863e08a7d0a1506ce3b081b290832acc41d87248d432e14350450b94ba295a0f4c1e903fe142c41fc4431e3113de27b84a8906b141c2854729923e1ca23abc0e10f8a1d5a366c26104aa1b345f5483396ee119232ac9350ca9203e49b86548db7095436d472f8986060425ecf85097a3e1a2f4cf851f0e130c397836e8b1f39f41718e7e8927064c0c1444783d2142a126cbed049a3234249431786860c5a187c447061d07f63518b810b1d07be40781ef03f9142e7ac850a839307bc40781c88a6b3d6429a432b9eb20caa0f4c1ef101e07a2106c1ef101e0832179c1ef101e0bca2c6c1ef101e17a20d8c1ef036106de0f781b68677203c19d41fb901e07ea005c80f0016393c73241ab8b1a06aa187c58d061d20c67ac8f5c905f203c726482d901e392a3f6cf591ebd022e052808b0a451796351868d08c50cd619a87ec843722bc2f241ff901e3d640f781ff0a161e1c10d482b8672399a414c6a30eb61c4a413ce891ca60fe23eec75b0fb92096590883b16151d6e5c0809b17dd0c2618480e10eb5208e16f8bfa8f8729c43ea475b94ca135a184c30901c21f0c36c86f88ba71d6c2e9430981c21f0c411830901ba03642d084df17d1208e1d583830db22fba200c40103d920861868a79093d207e0c287de90372c7c5548b0a81f303e40568180903323dc433859c8a3f147c1fa481597d60684161481397e21de23c3cf2d098a3cba2c6d0410d8a410a173c58d0f0e047a171c2e705c60602408c26108c1203e72082631c851c1e5f58e691cea1c1a3ffcbf108961aec260cbf10ffe1302319c6bb0c6504467c78110901b1d047f6443388660e42043c0b10876021a110c50d04411fe627f87f890171bdc2fd48039b4e3694401880117f905f60c2817c829f053c0f7480994ba135a403c3271e7504463ba8110900b027414e46338a8a1bc422586328fff31fc1db47fd8a8a11823fdc1d50b49155e2ab83a50e591fe65f7838b0df1183625e8a330c191fde39a828503020eb41de47f583da3a1c74d43158ce619ac18a47f3886e05e23f8c0a303011fbe34287568fd71274639849e8f731fac23b4695850a1a5425180a9030107b63dc81ec87231ee41c841f78f7207da294c7b90a5107163dc81c483ff1ee40ff41e98f7207a210dc7b904351fae64f84668c1b18340c047e795662cf458947e581c22f8a189c34b062503ae0758055006502161d284f1010a16c23f1c6f30bf50186186869d00d203ba029c05300c21272034c4a700d21272277c4ef086a13aa147cbf1051d18d60c585c50b2910f621e8f7488633a2c21884410c690f3e13883cf0ea6177a3f0c68d0d6a112c13086808fbf1a7c14e47dd8d462e0c14e45fb8db630ac2fd47db9c56218c71647d98d0a1d3207acf431e8a03d432e47d591be239c5fe47d3800a060a201c06b0805012e0258627059302142dd42a385920a8a166c2cd058e2fea3e8ca5d09ad1f3e43b887902f51f367a183951e891f2e5f6863700b6101a350c86d0d411ef65f88aa90a4d1ee6754833f1d4d035e06b8e191c411ede3518b8108dd1ed63fc87ff03051cce4d5842317d9195e351865708fd15ae4b5856b12dd16062798732863f07c418f815704aa16023d9cbe3065217e23d8c4eb09ee13b45fd447181f203a42384397872e) (ReplayFast.packedGroup 6 0x2fea3f2c41f08dd19b629d866c8f071f943c148f397de10d440c467184c619c2471cba50bba327c23b48dd8652184418e4839886a1a1a338c67108ed168e41c85a290232fc42a286f3102123360dc8620918729f436948c18d461a2c2314795809205e23c4c7890f2a117a0cfc3a5033d05860b088dc86e72fac010801904aa0dca25bc63518c60cfa0a0c6190c4e1eaa09ec141027a12da315c3390c562faa1bbc6f306ed22de06b81c11c05185659486149057038445b47278e4e2fa2304c1270c1116f62de8be28e0f0044383481991c62fba0bfc8c117d9003e007817e89d713ac5f642ff85fe2fc23ffc61916890de61df83788ef7025441542e391860b8a2eec77b17e1139e00e801904810ae6011801f0481031e0f888f70571030e12a84e50ffe030c12a8be909ca139c55985dd1032030c06345dd86261aa42ee40c7956618845f340c384aa20645f484e50d86068406387ff03ae2f9c59387a7161618e41ac8bed018623340c4870a919b096455f81b90d0a1c52063c4e717d20954272831303421b0c0638a5d066e1e9c5f640c797d21394273881904aa0c4c0d086c309a62fbc5f3883b0c422c9c1a585590c7208b401786510cc2233438040c38186031c2d842938c322cf4361829291e3070c08748ef8d860db240cc3dd07b62fa440c801302f920662b983b117c501f620284648057031c015807c8063104401884068f3720645f840f38f3603ca45dc23705591fc6116802f0fe10ab65f682ad1832104243ac8bb17e105a65f7838b0af905861ea8bec82b3058443a81590759059e0b3816912d520765f784f3011e11aa304c81d0c1122de19488b68e4f0d2411680510e4d23b6173834891d72acc46c402f845a00bc0de48e78f82239653e8a4a837f06fc58648e381321bfe258846e81cb023c07245bd8b7a1bfc0bc48df861a144c5254825955220921bcc3a106f113065f8844b098123765f6851303bd188641d862091b32cf43d5447f8d461a4423f43a997da0c341d48c1905590b2616485b08f270ca434882610f25235e1308691013d235644186b891a72fc44368ba704f5116622c818091a30e9402548cf8df60902466c09517c506560ca822d01460b0a282c4fb17f5107e323828486bf011c1af42cd883e0b32139c27302f614121a0cb0d037f32e4585406f868226e40df406380de018c25147078e161dca218ce5b0e0e39dc21848cb82f61a142d14835886e0e8c26d482b896202a40a380cc88eb0e2c23a40af97da0e9428987cb015e184a413c513074a01a21c8ce69072105f622a817c84933c6441a40918122121a120ce2b1c5a2fa412482408e372fc443f871a903321fc23b47a9886a135a0b5c16b03051cc6142846c8dd7097c37346df84c61b9a200c5a106d10cee37186ef17f507260a783fd1c4221ac1f1833b104e394c17981c9105610022c8c65306b5160e3a4849680db01b41ea8a5d09ad0d0630189bb037d01b61a0806d0b0615643984583868201b4375806d0f82206422b8bea88b30eb41cd85ba86a3144c028805903c20bb219fc18b0b8a1642036c06d0f8221ea036c06d17c50cf65f581a106a1096e538836280db0d0403684590b1a2faa036c53b08ae01b20f9c5fd0dbe0cf40f9406d8a761f041a08bf104b618c45f588f710fe1adc41d88db17c60cfc07088cb00a201642c1806d04461ea2465c5130ec2077a3aac755083e0b7a32ec42d0cb91ec60c2817886832f8c3e8844b04c21bc4194854503aa03843d485cd06860d5428986690f61032e1a080cb080d190e0f8864291931f0440c48c780b205e238ecf790e3a0fea457c449115d155e05885569183105446048c5865614da393c19503010fb61b8842505990b7e73e8e7f07da163c16f84250e4d178e1a185e291830e6420848018e9e177a3bccda71002369212dc25b07aa297426b425b8a76096a398cbf110e60a3a375cbf110e62e1445d425b8fa2096c2c68be282fb05e412b817c88b32fc455984588c9706740f0425b84b62fc45f5864b15661162325c7d10c62192c63186b68c970e9412d8bf1071a18c435b8b270ade29742f685bb060e068c37586c50c9606e235bc1d50dee17da120c2410301123e5f888730ef10646050829a82ff05fc0c8848e8827060411b80510825194e7f382f70ca5190e0d181bc85c30b941708180810b1ad404244bb896e12ec6508bea84b71bcc12d85451021155e5f586b703420ae2064c0c901a20ea2276c6b50aad0f9e0cb85c50c85096e12d83e689d7014420d874a87cf1f0443d425b97c6112c2a2825b17d629741ea86f1071a18c459380e109da144c27583e712de1cc432884f1074a1ad41768051085a104a3e1c51309d51cc6593883b15661cc458a8b7702e22cec41d887f0f8223dc28587c303c522f611e8243030122ee2328cbb08c522e674381f685c722fc3e982e291470c9c45145998b322faa34dcf791e461a6a45bc6110f5122d67a78534916710cc22087ec85332fc429e86b5053108363f6820d088210ca003c855000e109a457c3d1108d20d65f68f2d085e20d2456c0f503261f32221cbed1e5e110c442469b9e6e214227bc64f0006163a0f9c69b09ed06ae0d581f289db1f0444f436189da142219bc7c1066d09f65f6827106c21d7c13e48a99f1603ca2e8c4390ba1229e2b68f3a85ff)) (q (ReplayFast.packedGroup 6 0x2fb428986a3000218640318b2717d20a14068891f09c627f41d38411080e129402c817f03020a7c05287b085ab0ca44a1426b89e615f20cdc01900a2102c3c1417f82fe1ccc4b740d1886a2fb4289819b07321044068873117c5066e21a818109aa206203bc43505a22fb428981290c320aa437186ef0dea20f40d78be915660ed449681f50d9a01da08dc6f51566177423182d104c60aa40d78ab30235065670181b6823710d45f685130c321b8c37786f517d2119c2f386c500ef2fac0cd834b0236145c03b84a680c70aa437a883d1566018c3e78c9f0f5609ac5f782a9035e018c4368be905aa0d2c559883d0f9e1eac13182d10dea327c21a8619032a2fb42898be91566139443e84670d8a2b6403b84e317de0eec00e8051122a0d7c393426b9566138c56c846683372fa41a580770335018e1548be905aa0d2c37186ef0dea20dc0d782d117da2acc1da888717de144c21a826b0d8a018c5f78435164e2fa41a58ab3013a0bbc5f784f317c50bbe1b58b1280c70bbc3d5861915b20dac03188c107261c9c17384a308e602dc1c684b304b21a1422f426b8dea2acc3dc419b8c3210d42898be906960f5c1e8826b032a0eec00e89150e4e066c22e80b10c250dae5f78be90c320bec19dc4b1095a1c5a177c4f317c50b5637a892917d50b365388a5b14ad0af670183f885532acc4a5411b97d609545f4834b0a2e2fb428986e30dde006400e805100621d2c205839f0852011c212811b0e4e0bbc385836b01620cec35682bc82ff2fb41e0817e845b2fbc21a86a4823b21c449b411b859a0fb2026cbe9045a0a0c0cb804d05090466733885882172fbc08d810b023204742578661070605e402486a50bae0b5415441b7836e1f8470c88a483f707ec497482f87ee2434102871b129920b67a8882c8adb3d4441745359ea214d2297c56d0a5d24ee2b68f3c864f0c9c29741f79d1207da425ce89109522de45b8e5e801722dc00540d781ae397a486c0d71cc10fde06b800a83df07bc1fb43f983de0fe21f7c1ef1cb9053e0a783ee836f06dc1f748f9987e2fb40e6819d0c250e0614a838091c70f5449d483390662fc23c4c7bb0f111ff65c2890c84cb10e4132435786ae23e21efc7fd17e10f161e283de90fb238c5f8460982561822072c43b01c91ade35b8bf08a9b15345f147b98f722fc2073c44d01cd0ef61cc83bc8aeb1e7443e85748ce31564338400f839e003a4a7ca5b149d12a62ae84a8925f0814497494d90e20712497c92f0389252e5938b0a81d700e40e983cd01d50ff60db83fc929306843d3471b97d6399c220891a8d6f2acc38d437f886e0dfa20ec41d08210e4630e86b685e70bcc1c848b397c6140c089439191660e4239ccbef095a1ce2317c96b12d20e3439043f58c5e0fd2474c8e909690dc6010801906520dc404982550889251e3e088c2928b07543c8467981a619e2262cbf103720a3a221c443098a21a23efc09b0fbd20c655e8b0a8a0f21a441887870a0d250e04d809e927f10cc37ec4e70fb6213a340c63703990a665f8868d0531153e5f1809b09fe0ca437e43c38786075434041f98a9e1bcc0fc40e7802a004c07345b587b615fa0ccc1990b8a16d20fcc26103f11e4637b87908767026c1d9493d85a611da49dc6f70e31172e2e58bec9273186402f89950399129e1428181073a129a45fc8bf059e2faa0fcc43903f124de7978bed0a5e14cc41f83268e47184c01841cd97da144c0e644fd8c2213f20b4c1690df20e34391493586a620aa419cb99106503b637b80ec8f972fb428d87ca92672acc366493197da0e7c1e98406925f10c4438492d8d8a198c23b492b94fa1c32494cba710da2acc5b5407797d602ac03b82be832b2fa40ca8bea924b0f0c275453185da16ea297c52f0a621e1c79d43e3829e0f8a0a5c25302960e741b44923828e02a40a24731804600743988bee90d73884435466197de047c23640e997de0604142839d08e603a41b4402f805e1984116491797da008401189169243112c26b43bd804600741de4387813a0e1a18dc26310fe0c6a276c63709d924765f886b50a7a0c0a48dce751d15246601882ec910b2fb4796842f110901de0338077094520a65c0882889271f6c249417f8a2605fa48bc51311750d7e1af874a877b0a141c283bc83f31ad40fc45d18ba22fc21bfc39f06fd1f2e5f683a10f95245630c802e92270c245f142a383160a8a1ddc513077522ee5f683c11175195e362865685871fc416140fb964e03ea132c68b04c91c5e17387268b9f1a2c21c85ce8d0317fc31885f68b9f1aec34045a7870622ba1c9cbef086a169a1bec37d0725172e1cf83a88297052c2e585cf0e2d244630c8b3d0e95243e5f7868b0d491bfe5f780950dfd155e2ab8bea921b2fbc351838b0e251fe626a8a6509ad152e3fc8bee8703152c0bc82510702211a132c6b504c9242e5f483a30525242627982348eb3067415847298c221e42383cab50e510f7e06e80390e0d08be5f4822d183208ba07dc83b037d03de02180f707be03ea249c4dd09260902365c2610d9512a643f875881fb06bc41d8be906960c7207dc0fd01f50cc619884a8920f065c0c0470197de13cc38049058136235a481c43908c5240659b8b3f0c0523fe0dc8bf091f7165c1ce867e87970f2c35b48f98a4a113a30ec61d0c5e) (q (ReplayFast.packedGroup 6 0xbe437a84e906d20e9c5938a7d0e1a2fbc21c8b0b04b21a9c2a4833a8f0f1c540dc42fd8bc60bf2153c0d3054d1dce043890b0e150e0613b827507011d660e581828e33184c38c4741a0060fea398c1d503ae06fa38ec8f511fa2ff238ac7bf14950d063df8714843b2c9c1a04219843208742d842b39ed21c7203ec1ad059a0acc03e46258c4a06aa1ddcbef09fe0eea097cf79025e214237fcfdb0dfd1c9e7968bed085e14ca233c8a106d604cc23342159f16085238bce210fc115863a085608dff1d047f745439efa150a1fbcf7d1f21085e1fb8216840b0fdc102400b8016081228ed02d0a3906a681681a8861f40b418746d5a05e06a2312d02f061d05b6525816d1499117e04e845e82d720f40b5444f8fca2fba063c349018d0fd64948bf087df1894227435d86ba0fd219dc33b17dd0cc63708330860b0c145f6403587b200d20f7c3ef03dd1af643c878886ff0efc1bf43c5801a0f12359c7c90b4511d623a839887df053c1f743cb8a7618a41e546ad811205e224cc637093103a627382b901d11a661c482408bfb0cac29c45559e32155220bca5b14a9031e1158283034607c420b4091818e14ec048410b8d5a042a048c7c1018e1af40488bed17c60adc2fe80c70c521af40d086c30696075401742b794fa1b4c5f782b70e1e19122fec0c70d7a02445f686b30c662f9a198c5fd0d32140419846bd97ce2fac464444f8d7a113a360c52100b6248a2ffc08f05f50f2e2ff83ca8d6720440634687886a030c34342b794ca13cc15b462d85ae179a2cecf1917da3cb421788a28b2f2fbc42d84e70afb026c3804575833a06d22abcbef0b2e1a9c3524105820a10ca233c4670e79155679088848983197420443f58d820fd2063c0c717e213042ba855517ce23222aac4ed17d6115c1a5826d0aaa19dc2ab817882d72c9c36a816a87030f141c0457581f62f9a2aec4dd0fb615d2277c513078213ba260c0c717da15745f886bb0982239a2aecbe717d623221cccf2d17da229c2be40c7818e2f9c35980fb08390dce1e28bef09fe10e41c0800f121d0c161cc8916818f2fb406388eb17cd031e5f686b310e606843618be711c220ec5938579094612a41a586390ab21574316859d018e0dcc01740c7860a1c2c05880c68da3074c38586c78b42187a359cbe717d62322340c5410eb113c629e84f08cfb112c2f344439e463cdc2214447885e111a336c39d0b8616ca316c53f121517e6538894e8bbb39fc45f8e7c826f008c01080f4825f04bc09887cc826704cc09b87cc8baf006400d80f48b132fbc21a84ad11f60e4a2bec42f114115d63e9824084432fbc7b2832f044115b6359818081d31bfc07444978572125a28cc7c111bd141e3408bec82b72f9c70184dd02b512ee02f81a30455129e2838f68894b21a42b644a390762c9c586449987ce116223ccbef09fe023c1dd4475914e0daa07fcf2101fd11ce59e87aa88cf124c42d445d90b6226a20ec6c31291102e1ea862081ff24ec07f43ff834612ea1f6cbef07161a2c23943bb97de0e2c345846a876b244c749439794ca13cc52a43778d3e11d21b5c8a10da220b21afc3390fe90cee04d86c6866f18a4336431d861a1364525431994ca134c526430b8e36394c2184301893e31dc25242f988720dda135c26b17dd0bbe0ea867c849b2fb44a082ef167a0932177cbed17d20bbc13082f912822ae42598959066d0be64a28be285eb3c8c1ff42ef97da2cf45f68125025204ac1398941049a256426b42d789fe1ff216ac43b0fe506460568190857f2cec23c42a381a618b211dc58917e107d618e8c4b063107760bc823b072d03d607a851882b7229442c41058926216207fc8a1105a1e1c79b40bb837631bc20440b99ec627f47b240ab878a05e2048c09117de2f9c0368be8812302ac16a830b12260244055801307c205f45f44091812219ea055cbe305aa0c2c055891307b200d417a869f05461eb45f38be907320f643e0863100da016439c86c90e1d02ae1ec818703ba1f0416a86f317e20c2c18082f518961b843768913055221cc43a8be317d218c402c8773027a06f41a481a311be292c53e831105f203fc0558095017202ec15f8ba711ee07d42ba879d111a22aa05dc0ff022602ec0ad8bfa8173025408280cd01720b5c35542d592262f8c19487fb17d10246058843b01210afe05586ad05ae0afa0eecbe30b1a2fa201ac1dd00690b46438880685531b0c4a48be8853f0c342898a54850f2fb400b80150c261f2a059c5e708c6098c059414f829e1f8470c83e28337026c484417f8dee018a09ec33b17d10346142846e80c70b445598b27055206bc41e883b0dea30c409e8b2715662c4c154883b156620f437a806301a22fac5f48c31035e0d2c1448be2827b2fbc09e883b035e2fa41a5828917c504f65f58ba710c2247c271880f0f560e9c56e861917c60ca414381f114ba2fb4289819b0ea6070c27284d5082200c408785f902fe060404e81a5027a12620cdcbed0336259a09ec13d0305066e4b883c10839046e219824110b103465d3893c814b226c3fa884b00ef0ce408c406389ca046c03b826305a22fb428986a30c322fa4052870701a2018c35182d517c503460cd80d0814b018c08d807704c61a8c05282d517c502961688bed0a2618645f4819b023601dc131843505a2) (ReplayFast.packedGroup 6 0x2af40678bed17ce2fac085cbef086a13cc59380e106521a7c04d819b02d218bc520844f034a194413886390f020962061cbed17de10d4279809101c201f45f3800317e208f41a580870186086437b83310dbe05ac0af86870a121454460810b0cb20e42126c6f70f5508f60018beb07ea2f9c593869717de10d427980e10ca20ca434f809b089d08be5f88ba90f71033e0018bf1019e2acc2a58b85045e144c1e283c108ae0e9431b8beb0ca221b4341823d00062fc422b8beb10da0db43628812847b104c11e88270c7908f60f0863d0ae908be0018bf1019e2af455f854b17da21da044c0e10c2205e40f08088819f02440708be700062fc4067822f047a2fac22b828f02fe1b7a067c09101c201f45f3800317e22fb42a58b85051e1ee42f382630dbe09bc3628beb10160bac47581a1019d08f65f8886d051d08be1e0851309ea03840018bf117de07ac277817f074a18dc32884130b860ef210ec2b3061d033e5f88b8508c6098c40a840d019d0866475894b0f5620dc30c82930d8606841d3802f056e07ac271868483d72fbc21a864483971c444498891090506fe2218554819f1eac30c80cf0fe105ae192831682bf09a4189415197d6311c19e81a101621b4209dcbf1010e023c3168bea80fb074c0e781d703aa2f9c0018bf1164e252c58681bf06b22afc30c86510276115c1d28beb10da01f45c28a5d0d0618f414f821910ee101c2048c6d0fa21d0c0f0882703721974400407d80062fc45f38b2703ae07540df813b161a1864328894b06b2380c03e81511f2e3cbc04881d3039e2fbc16a832f1eca115c0eb81d500062fc440d82f71fce3f5c55f900303823a4c0a7890d105e1c6c438893706561a9c06386451eea03d429b842b0abe14740d5830f07f63fec40687750c022284403854b1e3105465f783a5087e144c279870b011e1c040288409007a010c2a6407d80062fc459381d703aa252c55f835900fa1fba09dcbe7164e075c0ea800317e2252c55f835917da21dc5f381d500062fc45f68b2703ae252c55f83590fde01f60018bf1164e075c0ea81bf06b2252c55f8b0d0c322cdc59f8bef0ee601f40e981cf05aa2fac43681ad06821a140dc82cd03121e7448082d90e1623d41d1857f0972136436282ba80fb000c5f88beb10da2ea434287a3027601f209ec3a10b6d04e6342889e818f1a143c24085861e06aa001cbe70122031c136834b0006021459387310ea21bd440440c7800602145f586a10006031c37a8808818f0984048813901ba031a09cc0910dcd047e47a84b4818f1b9c06c8460810318ec08f40038a7a000a03ac19510d6363c120800f86a61b02001c09117de000c13687e30d7602141818ab30f562fbc00186bb060609b42e786f50dba1ba40428619012209b43f188eb17da2fbc21c868b06962c9c398813d0ad2135a001c0c717de04e40428beb15660d14593815f010a2c9c0638bef02721cc40d68beb057e21b45d38ab3068a10e430c8b3500061bcc37a86e90dba198c10e883d16ea135c5bc8a5b0c061c742cc84bf016e1e743d18add094205ec259815105ce25644b288890976072c24a4003810a2fac0638ab302722fbc0488b270c322cf40018b350e6206b415f868b10da2e9c21c807511c60cc4582800f17de024419883e10c321cc43458beb10da2e9c21c827504ee199c0f583ab08b6047c02c8035006617242e689110101003e33485770ea21ac40f8800f02d61a4c5ba84d711122de452d81cb06ca2ff430188e882d702145f5886d174e16b45938731035a0afc1a284390d0a17e43018599097e1e740bd88cb02d612ec173856880eb02145f58345018e2acc59a81ad057e21b45d3894b107a2dd45bc807501221b2a03ac4d714b61014301871d0b3212fc3ce8add02f6054444481cb00e9057e58a8b13107a1bcc471815f09ae2fac4368ba7156629f449587ef149609cc4a0871f12b226843af87d71111057e13280910de60f0c3188bef06620f84398868b17d621b45d3843904ea09dc33381eb0756116c08f8059006a00cc2e485cd0e9602062ab81c30cc20694040838d03e225ac2cd839480eb0d944744003810a1cc45f78beb10da2e9c21c8381077611e41b98369013a000c2bb82f911aa1ba436e85f300ea1a4c6488888827302145f68b3d17d6031c4368ba7156623ac53e824d0e4a09643ce86bd027209f2063c91d17dd01d65f7868b08720dcc27f838b00a2106c01f83ed05ce031c03a862302be1982007c61917de10e4345873917d6064c3cc88b1056a166c3cf81a30c8608bc48a805905ce0604236800f047e08f41c181790d5617fa1b4cbef087211e41b984ff07da014420d847b0902102215fc8fd14fe0afa042c08506d21bd43e84369810a09841b480e110c50da604886e686671e942f942438dba1a241db411f86aa147a042c53d17de10e413086b504ca13a437a86e90dba0da422b8637074a02142788beb02b221b41218abd16c62afc35387ef0d0a155c46f8051023e1024192809b0e89090e5f7826106d22c9c13286dd0dd218dc2788159010a10e435486a7121e014408f834304860cca08fc5bf0b82047c287842509190da65f786b504c2099437a84e917da29f4386878717de09841328bed0dba1ba41b4815917de098413286f514fa1e84353827886d32fbc13082650d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x21c42ce8601018e23041f18fd707261c5c10082410abe216c28e873d0356155410e410b97de13cc486886b09ce0ae434f822c81ef2fc42ac8ba90f7103960018bf117d621b403e8559051e2fbc27f838b0df1031e5f88b8308c5030e04d864680fb030c03e87d0811f0964392407d80fa2fbc047809580062fc455987b9174e2f9c5f58095069619dc1f08beb010e05f204ac7b915b61eaa03ec003011e02445f88bed0eae01f455987b9174e2fac1a58288811f030c3e88091021618dc328808f17de02540bf8f2f065e3d9470181c108ae2fac2208e67042e000c5f8886d05ee3f9c0618f9717ce3a4c07b8aa9157a2afc7eb868503063c6459381ad149617e43a681e709ae1a9c53f8f750c8a053c21b890d0e3621c449b832b0a6e10ac2af80e501ba0eac0ce81b50d8a18f45bc87630286386406340e59c06053c53f84b1065e18dc32883a508ae039470181c1121a1c6c438880717ce2fc40d68b2715523f5c5f5886d05ee3f9c362863d16f2050c45086010eea20347fd81a903560c3c1fd9003160e072a072c1b5033a0b5402c80e481ef024408586370ca2023c0108bef096202540bf8f2f065e3d9470181c108ae2fac2208e67042e000c5f8886d074a0a0417b8fe701863e5c5f38e93045e057c2d7858504763dd478c81b50b763f5c0f3819d09ae1a9c39b8713086e10ec16a856f029e0eac02c890d0e3621c449b8807065614dc215855f022216fc198845b05de05540ef86ed01ee143c08a4111a006147470c81ab07c60c3c233811082872fac5f38f450ab622b44af827f0e3a050a0c1cbef012a000c5f8845717d621b41e284ff05ae191431e857505a90456305852a81cb1b24410802700ca0452047c17f0216030c701808e818f0bdc7f3832f03822fac2208e67042e024474981e70a660cac29b842b0abe000c435890d0e3621c440388a10c021dd44068ffb035206ac18783fb06b6400c32983e11fb61d947bc8f6910d23cdc790873d10b6229426f86111b1e03940bc408f8c6e194407a8f2f17de0cbc7b281c108ae2fac2208e67042e0bdc7f3800317e23e5c0488e9303063c640f385330656023c5548abd157e3f5c0a7890d0e3621c440388a10a7210ac2af86a7018e3dd43008775101a3fec0d481ab061e0fec80183e10652137c04d86f90756191c39a408f8c6e194407a81c108ae2fac2208e67042e024474981e70a660cac197800317e221b417b8fe71f2e08bc2d7823b1eea06d424c8fd70a6e067421586a70abe053c486871b10e2201c45086010eea20347fd81a903560c3c1fd900307c20eac01a8179011e0ca432341838c6e19441d2800317e208dc0af87f7157a2afc02884eb0d0a0c74204417f97de000c5f8810b01862f9c0bf81a503260254258892b056e1efc0dc8b2717de000c5f8845717d621b431b83a50d4e16bc2c28469036a16ec1c681a30b8e099c14587ef0e3e15240c1821b131625dc40b848b0e4a210c4b541a580062fc406181a5157a2afc3f741a58122030c0018bf10eae380c0e0810b08ae2fac2208e67042e3a4c03e817f1e32079c5f7832f1eca21b431b83a505020bdc7f38f970b5e08bc11d81b506da12642dd8f751fae38640ce824100a216fc03a83e30d4e243442d871b0e7a21c429780ff065614e4300842b0eea157c4068ffb035206ac18783fb20060cc401a82d50cf6023c17d859309560bf20bfcbef00062fc40af8abd157e1fba0afc37f00062fc422b8beb10da16bc09d81b5033a02aa085c09102160d2c5f6807d0eae0a22085c0c300062fc45f6810b05222e145f585e7157a1fba085c10b00fa02441a58bed0eae0a22085c0c30216030c001854b17d62fbc1978f6501223a4c1178f751c3203a2085c00317e22afc55e8bed0fdd03a67968e030382399c5f58441042e3c640f38bed085e14cc195853717ce2fc40d6886d05ee3f9c7cb84630f7208ec1f18b7917463f5c38b842b121a157c38d88710b3a18043ba880d1ff606a40d5830f06b6194c7ed87651ef23da42aa873d10b638ac71686cf0ec621941b38416819f3f6c7fd865303520d6c18781aa81872f9c0018bf10122038406180cf156605fc36f828e819f000c06180e908ae2fac3418bf110da18dc32883a50a262e145f380cf164e042c31e81b50b7606741a888f90812062422684c505da1d3c21685de8217000c5f880c302162af455f88768217030c00180e908ae2fac5f8886d051d03a6074809101c201f41a5828881d3000c5f88beb10da2fb4061828f05222af443b40c38122038403e8be700062fc45f780c301d2115c043817f02be1c62074cbef0186169c0018bf101d22acc0d2800317e203a45598abd17d6033c0858be6834b077427281a483bb18dc32883a50a262fbc27981eb0062141c1d681810e0201643408389011e07720d2cbef086a13cc04880e10f860f5c30886e681d3033c0488e931c0607045f5800317e221b45f780c311c6400c27984350a2603845f3822f0f563dd470c861907ea23043288fe70b5e08ec2c482f701d23f5c03a816997de0cbc7b28f190382399c5f58441042e079c486871b10e20c9c195853702ba13cc1f185971afe1cf479080ff0c0208042af851d03560c3c1fd8ffb101a22a47bc8f69104608346c782530b71030e061809101c201f41a582888187000c5f880c31566) (ReplayFast.packedGroup 6 0x2cbc2b5418d81c208f2025c04b17da2d8c5f18be70eae000c1948261164e2fa4354818d0af21b2c26483150cb6135c3fc885d0ad22fbc04d88d7083d063613086f303f21b9c5f789468097012c5f340d1813610e434880d080970a7c21c8bef0cde197c229845108962e9c5f180030652098412383a516b61b140d8862703b6012c22c8a5d10c621ec18a80350f921f1c128818d030a0b0a0d8c29f0cd611445d38be304c20b140d7883b03621e5a162cb6312950b0e402837a853f2e9c5f1800317d218dc14f86750fa10a7e5f786a717c613c45f787930af60cea123c24706522f8a123cbe30006024c5d483a50d8a091c5d38be3053e11441d584ed17d10a7e5f1800301262ea4362885f04c21112123c2470ce6197c035875d0ece22cc14f8300848f217c130868d0ed104de123813685671dd40fb86491eea0aca001c00317d1066636181990a610b06429827d107e214215fc20111520ada136c30f05ee09b20eecbef1eca21440ee42bd8cca1d6215dc8c501fe10ac30082ba85670acc098811a85771dd415bcfe705ee021213fc8a104fd0ad65938b0c82373dd47b18bef0c020fdc08d860c85673d8c07f8649025f3d8c5f7860107ee04bc1b7427f84ee21440d4827e849f189c127428f9eea0cbc426423d8f8a23920adcd8f1c0622940ad823c82fb0b6c0be423d9b1e216424b82bc826f08fc0c040e59ec603945f741339e5a229c11e4105826e04cc147810485271fd437e811881cb18041fb80e50d35002e45b800a852305ec12c85d2823311741af81191095031e26f80c6851f04dc2eb858e83bb14440d481dc851739a45f58339042d08f65f6842f047909ce7968bed10a609ca13fc42b0eea021213ec2f5094d08ee11d843d04c9021640685610109033e79680ce810b09a4136808484e710bc252426f894a214413981a904dd09de197823a84eb03c40c04273865e17f2137c42b0eea20342b0826f04da1892045c44d04be022a137cffb0da909b67fd874084d3400c28e4267916a150a132c5350a85090e1958542847b22d429b423b8a6a14e20f4c8691ed501d60f48074845f090c5f840bb81762fb2116c20f0e4d08860fd872683df380c0f7421d803e006c0cb83368437057c0bc421982a2399a106ce031ca638645f482f3030605442ae409586aa0252017cbe90d8606840a8802e83ef3dd4197860083d73dd411041cb97e2072c23b41dd865e22a20e5ccb708c905f609b817c837f0e9401840919fce0bdc2af8090837b293c3d4869c83770e9431b85b2836313b45f441ad9eea0cbc32641a9865e21020d2c8bf0c8104ee37d813a8307394c7018e6707f22fac5f3893f0fd903c626f80f10e160f1c3ca417f97d60d2c12a851682fb175c170842682d3087c20440cd97da0e841df81ba8133026417284cb0199057e5f6863700b20f5c0e641518d8609541a581a105960b120a1c613019502967298e03029e396c5f381ef03621fd437d8e53014a1fd409dc62b0ab9047e5f784350d3e20641c9818082373de42eb8850822b0e7c3d7410b80d6060207bc5b318fa16c2074c8a106d604dc2eb858f0fe9039672984c3097a046c2ee87490bd101de45c807703ed033e0df8f68818f0f240bc40958a2a0fba03ecfdd00f902467eb82f7019d01f67f385631fd23ff40d481ab0b220c3a03acf2d088e2fb2037c6c702f1000e0018bf101222f9c03e855900de01d4063828f04aa21e43dc80950f562b6419940c780062fc403a8b8500de01f42ac88d317d502562f585fa80eb01bc5f7809501222f9c03e855900de2fb459e87ab000617ac1fa8beb04aa17ea037c0e500de10745f5406f80062fc4037807d0ab221b4147406f81ca10740748f9717de01f42a0853f075614ec80182f701ca3f9c2ac8be700062fc45f5886d045e3dd407b8f19035a031c7eb84630f7216bc5bc8ba30f4e065c037807d0ab22f9c07b8b270a761eac5f785410a7e0eac072899113020e5c194810b0df101be3538f2f1c32380c0e08e6717d6110410b80911d26079c5f7832f1eca2f9c001806f17de2434088807480df1c6c4388937100e0cac29b842b0abe14740d5830f07f63fec40687750c0222847a18f450ab603d44568855138201bc13f8857023e0ca42b2411187121be2085c38d0ad503de001807d0ab22fbc29f854101ca02ac09d40e981ca10740018bf117d621b45f784f300fa14ec80182f701ca3f9c2ac8e0301223a4c70c80f71eea144c0f580c71fae03a40a785af0b121e9c120819702d103a65f7843509e607ac0728513074a01f463e853f0a8218dc2ac800317e20f0405583bd0716104c40e81970cae1e9a072c07d17ce000c07280e906962fc42ac86c303420a3c4368255058214ec3d586190cda054416140e981d203941a58be7164e01f42ac8bed0d2e1aa40d081bd00be2fbc0018bf10a7631f458588370f721b142d983a7010e1684347849114aa1fbc4ac852881d32f9c593807d0ab2024435480e5069603840ab85eb161606bc14440e580fa15640018bf117d603945c285e681cb042c5f7800300fa2fac07280f7065e3d947ba85591c32024474980e88217380c0488e9301ca000c03e8fe717de13cc79681c11cce2fac22082171e32079c5f6842f0a663d9419580f71eea0cbc29b85591c322fc4436853b05ee07ac801810b0e36)) (q (ReplayFast.packedGroup 6 0x70406b8be700fa0ca40258f751fce328c0f78be3024e026c04e8329013205240f54099824e02745f4804b125629f404c84d70e2a27f40dc80b28133386404e86c5174e2ea4025807d17d2380c07f812717c6000c72981c101ae163c48d82051d2621c41078353065e3e5c7ba8fe71eca026415c886b0bc21fd429788c503b204ac21983e310b102667b286c5174e2ea4025807d17d22f9c701809d01fe049c7498be30006394c0e080d70b1e246c438822906a60cbc7cb82051eea3f9c142818104a620d4360877b01520264385822d05ba23744628055124614941f18717026604ac21980031ca6216412586ab0ef907be6c7892b14fa06dc21881fb0bc221c434f84d70d4e1c543238e19037235fc2c787ab08c6056c3fa89fd017210cc2978713118a0e34095898b0a5217ca0f5c8b309ad07660cb863700b606ec053822682570e640fb8775019e07ba093c09d17de217207fc60f013b380c0e08ba717c6000c72980d7040a2f9c5f4807d0652012c5d48ba317321b14070809d17de026c27981d91e322c9c01782351c32399c0f5855915521a7c7eb812b11e60e4c1c6824103fe25ac435852d134e268c4d285e109ee22e419380ff1d2620ec3ea84a881ff3d947ba8bef065e23145f184f3072623cc12084350136038419487f501fe07dc100844f056e0f8c1f38127035907fe06b84311236233c43541ef851e08cc0d541eb9c0607045d38be30006394c06b820503b23c645f3807d0af23a4c0f38b270f561b145d48be9005e399c70c8329013a2fbc27980e1013608d42178435065e3d940258f751fce1a7c317846f1352268c4c084ad0c9e124c796891b10d614cc1f18871118a04cc42c859d0c9210cc0fb885104923de40d6850d046608540d541d9813a152c5f141b184aa03f2099c2930232178410c8240824f2f8c0018e53019e10cc42c802f1ccd02765d38be3036213d40708be717d201f41948ca30d8a137c1e481270316065c2e2809d00060ca40c4825f011a0a7447885e5157e2af412c814a813b031c2de8187013a1ae40dc87ab0c3216cc1d38332824f2f9c03e81d90266062409381c3164e17cc271891f0f5625d452e8970824f2f8c09381b109ea0384194810e8267049c0d883c917c62fa426f83290b79049e0ec81b107922f8c5f484df013602347b180c7015603c4075872f1b1e35fc025878d0bce3f5c5be8ba717c6000c7298e030382035c0db84311e5a2f9c5f4807d00962ea47ba8ba317321b1401785790b5238647338e9310060f8c2f08871052608840c184750266033c09341d9974e06c41e48be317d2137c27a80e106521b142ac836d0366024c04682748367191c2de808b030106c65f180e117c62f9c03e8b27065206cc41b81b117ce06cc41b8abd10ed06c63d588770c36247c0d841b380fa2f9c5938b0b157e20c443b41b192ea15aa017cb2717c6038419482550762068407e834b161618e42ac86d1005d06ae118856304d209b40d5417b8f6e133433f4165904e241c0dd413f9fae201c7ba81d882572fbc2798712824f18047bc82be812b2fbc1c1826a811f14ec10e836d042d01f60478ba7036601f437b8be301c22f9c64d883710761e440ab8be904ba097c1e5821d012a15cc10f80d514ba21dc000812b052d023e5d38be300fa2f9c5f483cb043a2c9c0938ba700fa0f2c04a81a3043a2f8c001858d0652038437b81b3063e328c55f8485031e023c5f7809b0b6a1f7c38080490c21049e06a8a5d024e21da095c1c30e8d049e55e8b150c3605944ba896e81ab03841948bef09e6030a047cbe7024e2afc095808f166e328c3048b2714fa012c5d18a5d079e179c3cc8b7d027e0c8204acba700fa02545f181f30a762f9c65186c50e7e17b40ac83a701aa05ec55f860882f72e9c5f1807d03e614ec2f6809502b21b14314861f03662f9c0bd83cb164e2f8c07086f70ec229741e787290326012419b417b8f062fba06ac78317de138c43b407d83de29f45f1804b0f7a2fbc1cb8ba900961ef45f7832f1eea3d940bd8f19174e2f8c0018e531c06070406b80d51b1e06dc21882050a5a2f9c3078e9310e20c9c4628d7f1c32229404d8aa91f2e0ca47f38ba317321d5c26b85e70c8e298c52d88290ec60e3408c85ef036203fc42787790c020bcc3ba827d04660a3c118807d03d609240ff82a91ccd07be5f181ef10ba152a0f7cba70a763f5c7cb8be30006394c70181c101ae03546c781b7086208145f3804b17523dd47f386c51e3221742968bef1eca35fc5f48e19065e0f8c10e836d02ba07bc03b8327118a10ac3078e93052603fc3008775101a0244147827d041a0bcc0c98240836707545f4417b97c6012c3de854a829705ec34281b281ab2e9c36280d510ba052c5f440d597c60b1406986f701aa2fbc165894702ad0b2e0ea8be8858b0d4c5f442c38c221ab2159c5db0bb20ac202ecba90d8a1fac02e867e8147028c14d429f806e0e7423885ba82972f8c29d821d17de18a41ab833117c6052c06982790d4d052e0a58be284cb18a42a9872c84a309542cf42478bba160a09dc25d103d01de72988b9027601da10bc0490301035621a84f30dee03541ee83db126a2fa20ecc649094a099421582b3056d01261ee81d90091047e10b82050882394c06b40c397de030c08f41478126051c08941b1865a) (q (ReplayFast.packedGroup 6 0x642005c02900162fbc3e8400b8016013c016862117cd002e014804f174e01f40058be90f822fb431b8be3013600d41d286c504ca00dc0258a4a80bb00f40218116806b01745d38be3009e0c240148329005a01f45f683a517462e6465186c5006a2f8c03e8bed078a2fa201ac7d111ee1f042fc8be70c422c9c41d80350a762c540f188d10faa0a140b881bd0ad629941c686f880bb00a43e88bee809f00a40308ba717c6017406e804f00520ca4005802d175201f45f683a51746328c04d885d17ce252c59381410f56161c3538be90a9e1c4c4788059071a25ac3a586c9138a26f438687ff04b22d2c294837503c901865f787d080bb00b465185e517c600a4030818b00b901865d38be300060ca4014802d00fa2fb45d486c500c2004c00a825f011a0a745f387d117c60e945f7802b0d4e05042b3807a80c300a45f180030652002c030802917c6026c3e88bee80c3014c2bf87d117dd017600183290fa200ac5f7838300af18443ef40538c221cac0bc404f97d21b1403e8ba717da0e940148265009e17ac02b8bef17c6026c12786e100a60ca41f08159075607aa02bc0290fa1013e01480570d8a01f45f68053174e0e9413281d50c4e002c5f1853b05020f8417783ab009e05ac32c405797de1f4201bcbe30652234401b825f0aa1014e04081070efd013e3628ba700fa2fb41d282650016143c25581df00ba231a026c75508420b7a025c30d07521b24347803105aa0182005cbe300060ca40058029005a2ea403e8bed074a328c36285e509ae299442e802b17de02fc1c4809b103e027c1d580a88057135c42e85030df1002e015825f04aa0974733800a8057000c5f1400b805a00ac7298ba7005201f45f6845b052a386400588b70d8a2ea45f487a7032e3c647eb8f971e5e012c7ba8be70c423a4c0f38e0303820f8c38b84310bc221c41498937027e175c39782bb0fa23d92015cbe9005500fe03b8be6805700b4025802b0bcd00de5f18003032e06ec05080ad054900ae016804b0a4e2fbc5d38be30006026c5d4807d17da00ac1ec86c5074a099416a845b0d4605ec256803707a60f6418e847d0f8a13f201bc32901361fac0298057013e1a9c01b402b805a012c651802b0d8a2e9c03e8bed0a4e2fbc21b890317d22f8c194803f0eb61a9c087802709be0b5201fcbe301ba0eac308819d0fba01e40da402b80fa2f8c015802d0096149c5f78ba7175201f45f683a517c61b145f480030c6e394c0278d8f0a42136c02d87eb081204d458f81d910de1aa4026402b8056019449b402b975200b4025852717de0cbc7ba8f65118a00b45d38be317d2012c2938ba90a962c7c5f7869f0e721b1403e8bed0f4e065c31b83a50056363c290869509b6016c3f58409026a011c354804c80572e9c5f1815d00fa3cbc78c8807005a00a4025852717de2fa40018bed1eca3e5c5d483a51fce1b140158f6517de3e5c1f88f431afe22840fb8775046606ac14788510c9202945f386211d2500ae3f5867f00d2090407a802b03ee1dd411981ab1c060a3c01f889480cb000c729800b038a3a4c4128be6809f22dc0ca843110e23a4c4128be680572f8c0018637074a3c64194880711423d0c2eb80f507e60b240cb81bb01f20284053878f0456015c015403f9c3235fc0e4402980fa2fb45d48513005a2e9c1d28be30d8a00a401f867f093a01a404c8065001a00540c4825f009e2fa431b87a700e62f9c45d832901c22fb4593840b0be61aa426488dd09a2087c11a834f081219744b54065974e00fc03e8ba90d8a01945f44099974e1b145d4807d17da00fc00d80230b8a05945f44073855a00c4077406597da1e9c0ce81970c6e144c1d280650c26246201fc07d174e1b145f48bed02be192c3d340298dee2ea4362807d17da144c5d386270a7623441ea83a50b76246421a8bef005a19f45c286a302c21abc014803108b22f8c2fb8571065200fc433406597da0e940af8400805b15645d3807d17da1b1401683e717d100b65f18099175201f45f683a50d8a00b40c08093013a144c41380c500e6019424f409d813a2fbc3e840c597c60ca4267876e807f019c447402d813a2fbc3e880c500fa2fb41d28513006218dc5f4401980322fb411b803f09ea00b415740c597c601f45f680c5011a03fc30984df17d103fe04e8bef10b9031604e8bef00fa2fb407f885d018a11341eb817909be2fa207fcbe306522af455f8099175201f45f683a50d8a1a1418c80ff01c200da07fc09d10ba2fba04ecbe300fa2fb434f809b013a10dc21f83830e42135a04ecbe3013a1a9c3628ba900fa02640018329013604ec5f683a5075602a2059c14d17d102a601b810f004e0b5204ecabf157a2f8c5d4807d17da000c194809b027615fc1d5868501320e9436288df0d4e1fac323856c80f72f8c5f7809b06520eac16a829e805301ec01481e081332fa42ac8ba70d8a0db203ec099013a2f8c03e8be70eae0ca40258ca3125629f438a81b90f56118c05480b30d46135c532809b13fa23c438983850a922c9c1a640b390ba2fba054c07d17ce02744958a7d0e2a06e42f94099813a2f8c0018be70eae2fa41948ca301fe049c04d869f0132399c12a889d0696021c14481b1053a1c2c0c780010fde2afc2424099974e2f8c001812701362ea419780ff1d2602747cb8e531c06) (ReplayFast.packedGroup 6 0x15e0018be28093000c1b883ac800b00142c68bea800b16340548a7d000a10d43698bee800b29f406381d5006a07cc00580a90652038437b831f012a012400686eb04be023427e808b0b5624d4415887f088a02dc02f875f0686106419a84b9034601a417182e9000a058c02b80e109a60a3202bc3610bc6187409b822a809300d4054804907ba15cc0c286d300ad012604a86f701c200d419480c701521b4c5f7826b09e6026c34f883907121914237805308f601240478181013e24ca04ac0a90da60252063c67517e102a60548263018e2fac068887f17e21bc41ef40d18152098c3e286f70dce2fa2063c0a904c61f044058be8815302a45f5858d17d102a605486c500162fc4378844b0a8a071a05fc1490dad02ee5f68249085e077205ac51101e501ce3248072815b1dc45f840a98cea2fc423b8abf157a1a1204ecbed0c4e06fa024c0df00910266478896681232fb4318892480af0ca45f7809500ad020e0f888f711b901fe5f683a50a26067c391819880fb0234073407183ee046a004c00917d1019e7eb8bf10dfe2acc048406187661aaa019c26117e2098c12a80bf0395009e071833a804324cc5f8400980422fbc5f1800904821a9c050402180661f42004cbe31c5a38ac122824b006a01840a88beb004e0084033803500162f8c04980330652152c11e80710066222c0058e2b1c5a2f9c43286cf16ee2df41b38763001223f2038ca7d12561c540f581b9044a01c4346876a80cf2f9c24989a3164e00cc5f183290eae15ac1c6802a804f00cc3e88be317ce0084249803317de152c593802680c32fc435a806117e2098452e8921053101865f8826101260ca415c84e717de0a1421c82a105fe08bc04e82e50dd21412013c4df17da0ca401586a7071a0e0c1d5807b0f6615ac02c8027137a0552019cbe317ce00d433a8bf100c2019c090812900660dc45f587bb110601fc4198b7d0132142a019c08300ce19d45f88061006601f45f382410aba1e2c4a5855911de2fac46a40838cea2fc4019807d17ce2acc4a5406780fa00cc33a8bf117ce019c0dc894a80cf00cc03e8be71296061c26f81e1006a19d45f88ab309be15640c3803317c603841948be70fb638ac273806701062c9c5f3406782f218440468523088a02dc0338241075a001459380690c7223bc1ce836d0562034407786c507fe2372041c0150ab2061c092812300c22f9c0638a5d060e0e344578bed10ed01860548be280672f8c054867517e200cc5f3883d03722f8c19480e103622fac55e82d3106e01fc5bb8b7d0d0a026435c89fb14ad00ce33a8bf100fa00d45f1832917ce03840d88beb001620f47168845108606bc41d8e2b044a020c1f484770dc61384094800104c61eac05680b50e1218643da8b770176137c5f18033006a0ca407c8e2b0416186403e8be317ce092c71680330112090418288d9167e19b41b181a700c103e631f81788177177c05d8975066503be10182090b6d034610582130b6d03165f8826304aa0ee405fc00b17d502ee5938bed09c6177c1d381670176108c24940b5840e084438440ad97de026c34f86e504d61d7434c40a590760292054c2b909ce029e2be8bee814b06bc04040a382be0782050c11117dd02765f78691087211ba03fc00b00fd02667168e2b14fe096a04bc87f00161192040c329054d01fe169846480fb2f8c03f81d50652027403f81d517ce38ac0408bed00fa03844718bef00da055c108816080fb02045f6807f17ce025c2ac80990f8a01f204cc099012e2afc55e868500f902665f885d104c202645f7409d97d61b6c48985a4813301b4373407d90f601f204bc08117da18c401a832900fe07545f38e2d1c5602743e28913012e2fc42f3800b08ee098c18d8a4b149a05b4108830d14fe05d449883630f2e2ddc04c8bee813b02045f6807f17ce0ae4273808304c21b9c0368bef01360a1434884390d4e11ba04cc09b0275025e3e282b909ce21ec5268bef14ca0342041cbf10016013a040c07f010201fc33a80e117e2002c0278abf157a01f443b40818eae02045f8800b009e2afc55e87ee81031d5c130860f0dcd013e23b804f0dbd01fe5f1807d0dee1f4203ec4e717de0ae404d869f0e0201f43898a6509ad01f65f780030136152c194813b071a0e0c1c483ab0482064c03d8be700fa13745f780030652026c09d8383071209040c983ab071a152c1388b270ad501f65f384dd17d22fb431883d900b21d2c1ca8329164e15aa03dc3ab05aa0b0a03cc5810e2501ce7298072807311bc323875d0e0500ce07083cd0072074c019407797c61b2c5f4407390a204141604069859e06945f54065816e069425c4061816a04040848bfa809f2fc4005879a80972fc443f800b0395007e00183290136007c34f809e803f007c55480030652026c46b800b04c6013c0018be90096074c02c801f0652026c01680370456186435f404f8d4609ea025c0030c22097c5f4832901361a7c0c88037126618dc2d0813c803f000c194809b003e006c0c5869f0fbe00b401b804b17d201640e986370455012e3088383075d00a60148be8806f020c03f829a806b000c5f1402997c6000c04d80290d3e2acc194809f0d9900a6014863710fe16bc2ac8650805b025c0514029874a2f8c00181970c6e0b242d98559013621fc005847f0652)))) (q (q (ReplayFast.packedGroup 6 0x152c78c405181ce015c3b68e531c06070406b886b03f610c443883e3023214bc7cb80391fae3d945f787d91eea014202ec94b08ee20f413181590d4e00041d582790c8e01ac050818080a72fac01585590eda115a015cbe3013600f4194894b03620eac1c1802a80a30cbc15d404b97c62f9c023832917d22fbc09a869f013613cc070804b008e2fa43b68051008e2fbc00f80d517c5014620e8bea8097252c0d88beb0016013c23b84e104c601a2014c0290c41011e0908bee80872f8c3b680630d9a02ca01ec329027500e65f18bef013600e401e871317c62fbc04d803902aa162c01a829d006500f65f186a680731a7c5f740259eca2fbc7f382f7004900a607380570e76006e014803900362fb420e8be880532f9c0238beb0556002c23286a3077215640258be30052006c5f680e1007a13d425b8043046e0f943d9404380362fb401483a5007a0f0428982ad17d100f65f5800b05560ee42ac803d0072128c30c80430ca22fa2021c03d094618640148beb17c60aac0238b2900362fb41d285130016010c19484650d460ee42ac805d071a27fc4578107015a061c02880930116014a02ec0430da600f4251817714ba20ec5f582ab1066181c0b7817311ee1f5446d405197da1acc3a7805f0982177a023cbeb0016010c247802917c60aac5f384650d460ee42ac832901ce015c00d8bed008e0e3445780ff030a249c5f48beb11ee057c051861102f2009c046813f05220194222404797d2006c5f6802917c62fac155800b08ca1a8c02583b90ab218d45f3883b074a144c47b815f09be236c02383c9011222ea023c83b17d60aac0218833007a297436982cd0c0e29fc0b987d480872fac01e801b17da2fbc00f802917c613cc19480e1018501065f680510e8a0c4201ec02917ce006c5f683d50072144c04e8be917c601b410e80a6807300a400d8bed17c600f45f3803911c62fba01ec0fb17cd00a65f4801b17da00f402880591832017c0148be317ce20ec36c8bef01361a7c07d894b0b4615640898a4d065219440c48a650056014c06086a4807b1d347ba802917c62f9c0018e531076380c00d8bed0db2046c07d894b09463f5c2ac8619083a1944733832917c6152c78c8bed01f60e945f7832f0136128c30c8f650382035c1028f9711be16040b38d7f081205740a78745086217842c781810a5a22e449b82bb0fea07b41da83f9028e363a01dcbed07361054204402997c6006c5f68be700da2fbc34f802902fe05ac02e801b17ce000c0148beb17da01b45f7809b0c6206040488051008e0e3401e83d90be20f4c2fa8257069204dc45e803b14ca293c186835d0652018201dc03b00822fbc04d8329021900f65f38b2700362fb43a5865d008600f44b78a650a99011e00d8bed02d601740c0805117ce00a45f5806d17de026c318871314ca13ec2808a4f0f520c3423684af008e18c42f885f506ba23b2023c74b0852011c1a381d50505017600d8be717da01b45f7809b00f22f9c00d8bed00da0e245f7402980362f9c0b58bed00da2fbc04d8631065200a434f891300ba01440c080c902da10ec04a8a4c80bb006c5f68be702d6244c0368bef00520ca4318805d00362fb45f3806d17de00a4489869f0652026c1ec83d300a62fbc04d843b089e031a02ec74b00ba060406588de81932fbc525858101921c4a0b6c3d307b2014a0b5c01b17da2f9c0368bef0d3e0ca4258809b149a160428c856908d210ec0608bed027601ec22d810180b2077a00dcbe717d22f8c00d80050c1d006e593883b17c6006c0b58be3107604045f485790ab2006c30c8651128e03520b5c6d917de152c04d869f02d6168c3a7898f12fe1c3c317416b822624aa0b3cbef0b02028206dc08d01b6043a0b2c5e10525031e28180c6812b297404a401980322f8a034c06908d5058e06c801509f904ae130812a8043098401040c584c203120b0c3d51499009e0018026804b09fc012826e809f002c02740c381862f8a029c00300a5056600583e8817f02fc5f14147828e2f8a0aac32917c50546191876c803f2f8c00f8bf08277000c09d414980161e6a09fc25f0a4500fe01a803e823f047c145411d886207ec08e401b964e2c3200cc01b003104f60ed87908007000c5f1413580062f8a01cc03917e100a60148bf0812f025c5f8400b80162fc2099c7e717e104ae4998bf080c7018c5f8412790622fc2091c38717e10486012891c8237206c5f841178ce22fc2089c8cd17e104460128810821323ac5f8410791aa2fc2082c89717e104063198bf081ff07f45f840f989c62fc2079c025098d03be1698bf081cf2af45f840e396ee2fc206fcb7d17e103464408bf080ef220c5f84057957e2fc201cc0fb17d201b43198bec804f06243ce845f00a500960128027157e2af4342402780ae01dc07180d117c60ca45f78905013600943e2826117ce1a344a581af062a1a9c01c833a804b01dc5f7805717c6026c071832902762414130868d0b02037c1d5810f0c8e044c0358181004e0c54012823881c709840688be300ee2fbc5f3883b12962af455f873b0b020ca421c805717de026c346809f0676244c01c40df97de2f8c2288383067501de06f80770fa1037e3e0867510f503460fc8bef0cea2172063c7c114990256532844e804f009c237408f964e0c1a034c09f0071) (ReplayFast.packedGroup 6 0x22840288a5d1afe153c4b8805d01ca1d4c06782010c1a3de445480ee80332f8c5f38b2701c20ca42b5401797d601dc053818702f2137c5f44015802a003400b401597d600040558bed07a2112400a8005003e00642ac8847071a2f9c52e808e80332fac00280770be62f9a00acbed001a00745f4400d97c6098c5f58077012201e40028be9029a2f9c00680e704b200540028beb003e0034073809110ed00565f682b509ca24e4465400d97c62fac03c80031c32022c1318329011a11145f4814d0dc61bbc0328013000a03845f382f7001a11340b180b7002a01dc06086a3002200645f18005003e2fac07080c1012a002c063800f00ee1eac59b8b3f100611cc7f380791d26000c7298d8f07fa035c0ca830b10e207ec0048e03114a046429780c31fae399c59385f30d5202ec32a8083130626244c587e91e5a35fc15e88a700ba1774139885300ea009401f80b50402021200ccbe7003e2fb428983a511762c9c2f9891f09aa297404c401397c62fac048807904c6001400f83290026297409c8707123e03d405d80e717da0e9c06085130d460064006808b089a058c008849b17ce252c303814117d206bc32e80f702d21c2200cc005003e2fac048813901ea000400bcbe909be086a009cbe309ea001400f8beb0122098c0708003065204e400080f50176039c5f683a70182144c1e086a30032100c1d68013001a11340b180db002212241f5884880272f8c0158be8800b2f8c0098bed000a2fa2009c01303aa2fa2009c01b17c61bdc1ea80e111c62fbc010801700261ca43c8815703c2151c42380a9025617dc2b788c300522fa2010c63117d1005e00b815f17d1005e5f1800517d100465f180030652097c00b400f97c6003c001832917d6002c0088bef003e026c010869f013e064401b8033019a0acc31a402197c6000c0088bef0136003c19480210d4604ac04f402197d603cc06040118fa200445f44017811a027a008c00f17d6030c0c5801101d2034404b85590d46171402f8595165218e4328401197c6004412f807c80232f8c00180ed001e2fac061818b06a6008c0698329001600b45f1800f17d6030c0c58017001600040108017002203b400781d717ce13e430c8b3d0b8a065c2d082b08043020413180cd004202cc3518be70b8a065c2ca833f165202f42db863901f500b638580810546237413180cd0dc603ac02a80b30d4617142ca833f05e208fc01686150136185c0e8838e803b2f8c015844906f1005e5f6800f17d6002c31b8017019a00843284017802e2fb431b8be317da020403e81cf0c2604543854017801e2fac5f680e901a2156431b8650801f2f8c0698017014a2fb40628be906a6016c00780e3003a137c1298145015e1f4200ec01d17da2f9c31b84df07362c9c06584090e66177c0e187d117c60ca402384d1021d003e5f180a517da2fa402d80c501a6003c11b87f9017e060431b802f007604b4146400f97c62fa4052800f17d9041e06d8178820b11241be40e3861a146c44c40c597c62fa4194801b0546005c5f480c50e16029414387d0818b2f8c069801b0dd62fa2052cbe917ce2f8c00b80e3014a031407380fb906e21da071c0fb002e2c9c0718b0b00ae21da07fcbe306523d8c05c8a010336259a07dcbe301f61bdc5f4801b0cf103ee42e801797c62fbc194809b01f6007c37b80d3002e094c45984d681f72f8c00f801b0cf22fa200bcbe317de0284353401397c6004c00b825d027901c65f18bef0652026c09d869f14ca1c842278383075500fe0388131007d02d60f480b5035a3d8a07cc09f021500d65f18bef0d3e026c26b8167021622ca00dc0350035010e01a804281eb00d40824057806a015a079c0350ed9039e01a80e6812f00d404b4067806a019a056c0350159013e01a804e801700d400540ef806a0ada042c0350109018e01a806281d300d435b40e3806a049a06fc0351065035601a812281a300d40a440cd806a045a064c0350211031e01a87b4818700d43c640c1806a179a05dc03501f102ce01a8464815700d407740a7806a23fa04ac03501c5024e01a80de812300d40684079806a0aaa03bc03500ed01ce01a877680db00d423b406b8a962f8a01ac1110069009611d802480d30b44074406582fa03d202ece671ca6056c02e405f90762f9a02ecd8f0866091c0c140539ca6046403940518bfa10f4133400f81a6003a025cf750e5e1802023cbed012602340a18180807f3dd40fb812e80371f0400d4039848610f42fe4035803e297435a868d0a7a2484079402f8c6e0334015c4df015500a65f6863704460732012cf6517de0cbc2fe401f803e2fb40238be7005200945f7802b00ae039c3f7402997d20094023801f17da2f9c59381330d8600ba012ce6717d600d47298be3003e3cb470c802500722f9c02380291d2500e602586490a963c62012cbe7008e00940148e92804b2f8c2a58e6717ce2fac01a8e531c0638641f1800910b22f8c7b2801f0382053c486830b0bc200fc0258399023e08b45f78f2d114e09dc01c804717da3f5c593842f0266214401281a91f2e080415b80bb08661d2406a404b9c062f9c0a783e302c9011e0908bee803f2f9c5f78be9008e012c0298bef17c62f9c09a809b008e00f4194869f0016007c02e8be7026a011c0148e931c3200240258be300a2)) (q (ReplayFast.packedGroup 5 0x16003800100122f8c5f48be7000a137c003800114960c3453e821d001600043e8400b97de1a7c1f0800b00e21ce40b0809d03be060402c807a80132fb453e8a4a800b380c5f18001001e001c5258a7d1e5e0c343a68f7517d600147eb8be900363a4c7cb80031ca6363c1fe80d70652002473381b7023a004404d869f065e0f8401e83ab001a001c00086d8801b3d9403588c51e3210ac00681f70eea004c0078d8f1c322292009c053051e019c095804f0b02027c01a85f10081004600087d117dd002e21d8bed08b6040416a400597c6000c06a8007065200cc0028bef0d3e16043ef858b0e25001e00087d117c62fa400d87c50652001c264800317de026c34f87f904f2191c05080f8800f1efc3dd8beb0016098c056400590ba00065f18beb001600040598329000e3d8c04d813b09e61a8c0708435000a0ddc25683c9036600442de4005800a007c5f5800b000202cc0038be717c6038459380fe800f2fa45f18005003e2fac005800101660ca400384f517ce0f2426f806d01ce015c342801717da29f452b89fb0d72096405680150295001e003801317d9005e5f1800517d6002c000806d00ae039c342801f016601cc3518559096e137c1e48be70652144c1e283a5003a0224013808d11760964022814a802b070c0c3810680270004002801f17d6002c461806d0f761efc053400797c63c64002801f17d6002c00080b30126037c0708e67001e363c1fe811f0652144c00d8e9303ce2f9c59380151e5e005c52e806d0086004c2ac80e710e21a141d284df0c6e057c0518327100e142c16686510032003c002801f17d6002c000806d01ce1a142858a7f016601cc1d28559050204e47ba8f2f0a263c647eb809301be363c1fe80031ca6002473386e30dde1394003841100622284026872f009600e410080ef11523de442886490fea178470c886a80331b9c37586110c26211c2e5810500620e340c083070ad6064c05689c5072a1e7438e8152802f2f9c002883700ae252a00ac00517ce00545f5800b000204a409280ac802b005441b8057129500560028877003d004e0018e53001e363c1fe80d7001210c470c886a801b3cbc5f680031ca6003c6c783fd01ae399c2f0830b00d100060028beb003e00340008091002a21da006c005001a005400b8beb0122007c009870510ed004e5f18beb001a001400a80131eea005c5f484df02f2061c05580790006098c0a6801f01862f9c1268e931ca6003c6c783fd01ae38640ca830b10e23f5c06080e10012399c2178b27123e02ec4ba898b1e5a088400c80f11c06229408c88a700422f8c07083291ec602e40cd89708043) (q (ReplayFast.packedGroup 3 0x18c2ac861900fe29e2004cbe30002095404680b1090d001e5f1800100360384002800717d20d2c1448be703ae252c02b80e70d09001e00186d317dd00165f180010036000c5f7825506522fa4128880b10c5000e0008be9069600145f1800117d2006c1a58003003e0ca404d813b04aa001c14481d30dce11141638be7010e1c2c004800117c62fa400d834b003e0ca404d813b04aa001c14481d305aa2f9c07e841d02a2252a004cbed01921b0c0d085a10c0a01bc2ea804902060184323400797c60384431400580022f8c00d8329013604ec12a81f501ba03641d584550706103c5f6818c8003001400087d1003d) (ReplayFast.packedGroup 1 0xc5f787d117c60004002801b04aa03840038be9069605341448be709c2075c004800b000e29f2005c94b056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000000400090000000000000a0008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000000400090000000000000a0008000000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000000400090000000000000a0008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 103, 156, 159, 174, 202, 205, 210, 219, 235, 250] 0x4000800080424000000400090000000000000a0008000000820100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
