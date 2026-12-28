import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x15229444829))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a27446885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf6de625a)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1f21e434859) (leaf 0x13683c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23d45a875)) (.fork (leaf 0x14e23c43883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd65a5246)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x101dfc260)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1c234450861)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb8569236)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x1b2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x128649490))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd159b244)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c22844e899) (leaf 0x151872))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x43)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x110189) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b124a)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc608bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x2b9))) (.fork (.fork (leaf 0x10316d) (leaf 0x107607262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 2 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1c237c68861)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb55632c4)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe3dc024e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a0940a805)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf8dea3d2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc057923a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x42004)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xefdd8256)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15a29446885)) (.fork (leaf 0x15a2a452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x105603262)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xbad6e238)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe95cb252)) (leaf 0x1a232444849)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x14a22442805) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x15229c14827)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfddf425e)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23c474869)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc6d8630a)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7e07c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf4de2258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23dc74879)) (.fork (leaf 0x15a23445885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdedb624c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7c8f7)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1e43b867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb3d60234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe1dbc24e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x9211404805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf7de83ce)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbe57523a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x2023e4788e1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xee5d5254)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444887) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c32863)) (.fork (leaf 0x16a29451885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb9d6c2d6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x13225c49817) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe7dc838e)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1e23bc748d1)) (.fork (leaf 0x12621441803) (leaf 0x12964b494))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844c891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10317b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x78070)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf3de0258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdd5b3364)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x108609264)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 2 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023846e861)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe55c3250)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x122814)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfa5ed25c)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11e88c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x5a034)) (.fork (leaf 0x13a26c4981b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf0dda3b2)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a44c889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c236450899)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106605262)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e43b859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2644b817) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd4da2246)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc216428849)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xffdf825e)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x120810)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf5de4258)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023e47a879)) (.fork (leaf 0x15a2744888d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10a60d418)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11a804)) (leaf 0x1d22a444829))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x15a2344280d) (leaf 0x140850))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12781e)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10a20c02803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf75e73cc)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1d239c718c7)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc788c1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xed5d3254)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x18e25c47887) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a29451885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x102dfe260)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x101177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0xb8d6a2d2)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225c49887) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe75c738c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x14622c42883) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c336)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1a624c29813)) (.fork (leaf 0x1c23045089d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfbdf03de)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc3d802fe)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x64048)) (.fork (leaf 0x17626c4981b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12c8a8)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1181f7)) (.fork (leaf 0x15623c4688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdcdb224a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c2364688c9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x10a16d) (leaf 0x132834)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c23746c8d1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb65652c8)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x340580a012223044010) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x128820)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e23bc738af)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x126645274))) (.fork (.fork (leaf 0xda13425845) (leaf 0xced96242)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd212414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12e82c)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4988b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf05d93b0)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15226448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12589a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23244c889)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x105e04262)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 18 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc34859) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xbb56f2dc)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225c43817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xea5cd252)) (leaf 0x1d232444849)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3105209411821441004) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xa213424845)) (.fork (leaf 0x1c62ac538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfedf625e)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e23a464869)) (.fork (leaf 0xfa1d43685d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc7d8830e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a26c4681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf55e3258)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x119882)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x109e0c416)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 3 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfe1e43b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb45612c0)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422444788d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xe2dbe24e)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xccd92242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3a05406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf85e93d0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1de39c718a7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422805) (leaf 0xbf57723a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e4708c1)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12b826)) (leaf 0x1b632c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13224444885) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2a452885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1318b2)) (leaf 0x1f23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x11c808)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1298a2)) (leaf 0x1d2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x14a23444885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1822844c821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12f82e)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10817b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd214424845) (leaf 0xc5d84306)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xf3)) (.fork (leaf 0x11719b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf45e1258)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19626c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12689c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023e4788e9)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x108e0a412)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 6 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(forced h 56 1 (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 25 3 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1c2364688a1)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb7567236)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x110a1f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe5dc4386)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x127e48276))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd0599244)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744c891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfadee3da)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc257d23c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf15db3b4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x2b5))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x106e06262)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 5 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f21e43a869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbc5712e0)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12a8a4)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14e23c44887) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd55a3344)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1308b0)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xc958b240)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12d82a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d474879)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe05b924c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb1d5c2b6)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 7 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1d432835) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1d22a452829))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023e46c879)) (.fork (leaf 0x19a2b446885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba372)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf75e725a)) (leaf 0x1e234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x11662526c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x2023fc788e1)) (.fork (leaf 0x1b22844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xecdd23a2)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e25c47887) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1025fd260)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x20238450861)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11161b268))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb85692d0)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x14621c42883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3a06c0a813)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfbdf025c)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc3d8023c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc3)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf25dd3b8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13623c4688b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdc5b1360)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x10616d) (leaf 0x10760740c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 2 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c237c50861)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb5d642c6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a22844888f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c124e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xce595242)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e21c07807)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf95eb3d4)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x105145) (leaf 0xc0d7a2f2)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x4c018)) (.fork (leaf 0x17627c4e89b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf05d9256)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13222442809) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19a31446885)) (.fork (leaf 0x16a2a452885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x105603404)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xbb56f238)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe9dcc252)) (leaf 0x1d236464849)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3105209411822042804) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd3da0246)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1c62cc528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3685d) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc758730c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc216428821) (leaf 0xf4de23c2)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdedb636a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x119802)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x108a0f) (leaf 0x109e0c264)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 3 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c237c6e861)) (.fork (leaf 0xfe1e43b857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb4561234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe25bd24e)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3783f) (leaf 0x124641274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11221404805)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf85e925a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xbed7623a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x2023e4788c1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xeedd63aa)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444887) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x131832)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xba56d2d8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x129822)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x14621441803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd2d9e244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc21741081d)) (.fork (leaf 0x1c230450899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x104a07) (leaf 0x11e635468))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x73)) (.fork (leaf 0x10f19b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf3de03be)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15626c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12681c)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4708d1)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x108e0a264)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 2 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 56 0 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10f617268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11b886)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a626c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122894)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844f899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfadee25c)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc1d7c23c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226444809) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xdb5af35c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16a2b452825) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x106605408)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ea394718a5)) (.fork (leaf 0xf21d434859) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc571238)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ae2644b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x12a824)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e23c44887) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd4da2342)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf21a42c849)) (.fork (leaf 0x1c62ac51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1005f925e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf5de43c6)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19a2744888d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb155b2b4)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x10ae0e264)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x116a2b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x10c611420))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11a884)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12789e)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcbd90240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5209404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf7de825a)) (leaf 0x1e238468891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x2023fc708c1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xeddd4254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1161f5)) (.fork (leaf 0x13222443885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd75a7248)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a29451825) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1035ff260)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ce39471863)) (.fork (leaf 0x105177) (leaf 0x13583a))) (.fork (.fork (leaf 0x10613f) (leaf 0xb956b2d4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1a232462849)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114a27)) (.fork (leaf 0x14624c42883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd259d244)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x16e25c1b817)) (.fork (leaf 0x1822844c891) (leaf 0x152874))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x102a03) (leaf 0x11de34466))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc458123c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf35df258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19623c4688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16e2a453887) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1328b4)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 2 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1c237468861)) (.fork (leaf 0x1ee1e43b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb6d662ca)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a626c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1288a0)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xcf597242)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e22c0780b)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12e8ac)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e80c)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf0dda256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x19226448889) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdadae24a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b452885) (leaf 0x158880))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x105e04406)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1d2394718a5)) (.fork (leaf 0x1f21e43b869) (leaf 0x114621440))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xbbd70238)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeadce252)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3105209411021441004) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd45a1340)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x19231c24847)) (.fork (leaf 0x1c62cc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xff5f725e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1e23a454869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc8589310)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xf55e33c4)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdf5b736c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0559232)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10a60d264)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 3 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1c237c688a1)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4d622c2)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a22444788d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe35bf24e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x9a11406805)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf8dea25a)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbfd7823a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x2023c4708c1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12b8a6)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15226444885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x104151) (leaf 0xd95ab248)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x19231444885)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x104e02262)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11c888)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x13e2644b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe8dca252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x18a23444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c628c31823)) (.fork (leaf 0x1c629c528a3) (leaf 0x153876))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12f8ae)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x19214424809) (leaf 0xc6585308)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x7c078)) (.fork (leaf 0x1422744d88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217428821) (leaf 0xf45e13c0)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e47b879)) (.fork (leaf 0x1962ac4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde5b524c)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc788ef)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x10960b264)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 13 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1c236468861)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb7d68236)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe65c5250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x128649276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822844e899) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfb5ef25c)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x60040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3103205409011221842008) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x15a29442825) (leaf 0x2b7))) (.fork (.fork (leaf 0x10216d) (leaf 0x106e0640a)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f21e43a859) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xec5d1254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e23c44887) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd5da4346)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc21742884d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1015fb260)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12d8aa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f23d46c879)) (.fork (leaf 0x15a27446885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe05b9370)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb255d2b8)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ea1e43a855) (leaf 0x133836)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 42, 122] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1d383a9874a2a4a1d3c3a707530e8454143a787460e9e1d38a72804b0e7c01243a3873e0e8e1d18a60873f0e7c1d4c34d14990e7e1cf83a987360ea61cc83a9946e0ea651c83a9945a0ea651783a9943e0ea650583a9940a0ea64c58a06804b00941d4c3a307530e9c1d4c02d07530e941d4c3a107532ba41d4cac507532b3c1d4ca61075329cc1d4ca8307532a4c1d4caa907532afc1d4ca9b154500b601683a9874a2a52016c02d07530e84542402d874e00b60168a74874f0e8c1d3c3a714c90e8e1d183a9869a293a1d1c39f07470e8c51e439f87360e7e1cf8a20873728641cdc34314350096012839b958a2b42012c02507370e9c1cdc02d07370e941cdc3a107370d341cdcac107372b0c1cdcab107370e6c1d4ca4f075329941d4ca7507532a141d4ca9507532a6c553439b87460e6e1cf839b94760e6e51e839b945e0e6e510839b83d6286a012c39b004b0e94012c3a1004b00b4012c3a7004b0d34012c3a3004b0e7c012c399004b2aac012caad004b2a64012ca95004b2a14012ca75004b298c012ca65004b295c012ca4f004b28ec012ca3d004b28b4012ca23004b00941d4ca0514150e9e1a683a7874e29421a6ca45069b0d34523439b874a0e6e1cd8a96874b2a241d2c00315150e6e1d0839b87362a1a1d0ca7907430d4453d439b805a0e6e1cd8a76805b0eac016c3a7005b299c016ca69005b295c016ca51005b2914016c02d148d0e6e1cd83a1875629aa1cdc3a107370e6c52a43a1874a0e861d08a42874b0ea41d2c3a514550ea61d683a98752285a1d6cde7075b379450143ab87360eae1d38a5287370e841cdc39b14810e861d283a1874228a21d2c3a9074b0e9450a43a99bca0ea66f18a00874f0e6c1d3c3a3147d0e6e1d0839b8736289a1d0c3a507430e8450943a59bc60e966f089fe87470e6c1d1c39f14490e6e1d0839b873628421d0cde10743377c4fe439f87360e7e1cc8a0e8737377c1cdcddd13f50e666ee83999bb627e21cac3951b490e5e6d1839592d63682005c00b19090e4e0058c828723002c640438f801631fa1c6c00b18f90e2e63d800b92c231e2004c00900172734005438980120e264e5800a800f0024003c9c9001500160028007938e001a1c3c005070f27140034379800a0de64e1800686e300241b8c9af0015000e0028003934a001a000c00100072684001435b80020d6e4cf800286ab00041aac99d00050d4600083519336000a1a6c001069b265c001434380020d0e4c98002868325b41a0c96312fd0cee4b5833b92c225f2196c963065b25b44bd432b92c20cae4b58978863f2214005431d9106002a18dc87f00150c6643d800a862f21440054315909a002a189c84b00150c46424800a861f211c005430d9086002a183c84100150bee41e800a85f320ec00542f7906e002a17ac83500150bce00582f3905e0022178c00b05e320b400442ef80160bbe415800885db002c176c82900110bae00582eb904e0022174c7df000d0b963ee800685c71f6c00342e18faa001a16fc7d3000d0b763e8800685b71eb400342d98f4e001a16bc7a5000d0b563ce800685a71e6c00342d18f2e001a15dc00705771e5400242b9800e0ae63c88004856f001c15bc78f00090ad600382b58f1a0012159c00705671e2c00242b18eda000a157c76900050ab63b28002854318f4001429d8c72000a148c63500050a162de800a84fb16e4005426f8b6e002a135c5b5001509762d9800a84ab16c400542538b5e002a128c591000508a62c68002844f162c00142158a3a001a108c519000d083e28b8006841b144c00142098a22000a103c50f0005080e285800283ef13ac00141f589ca000a0f9c4e3000507c6262800283df130c00141ed897e000a0f5c4bb000507a61eb800883cb0f5400441e387a200220efc3cf0011073e1e68008839b0f2c00441cb879200220e4c3c70011071e1e2800883830ec400441bd875e00220ddc3ad001106e61d58008835f0ea400441a3874e00220cdc3a5001106561d18008831f0e840044177873e00220bac397001105ce1ca800882e30e4c004416f801205be1c8800a82db00240b6c389001505a60048169870e002a0a6c31f0009050e18e8004827f0c6c002413d86320012086c3170009042e18a800482130c4c002410786220012082c30f0009040e17d800481eb0be400240f385ee0012078c2f5000903be179800481db0bc400240eb85de0012073c2ed00090376175800481b70ba400240d785ca0012069c2e3000903461708004819b0b7c00240cb85ba0012061c00501870b6c00340bd800a02f616c80068173001405cc2d3000d02de00280b785a2001a058c2b9000102a615b8000814b0ad400040a385660002049c2b1000102461578000811f05dc000408d82ea0002045c171000102260868008810f04240044085820e0022041c10500110206081800880ff03d4000407d81e6000203dc0ed000101e6075800080ef024c002406b81220012034c08f00090196046800480c7022c00240618112001202fc0870009017604280048097020c002404781020012022c07d0001010e03d800080830004020c079000500fe000803f80ee000a01ec065000100ee0318000805b0184000402b80be0002014c05d0001008e023800080430114000401f8082000200ec03f0001) (ReplayFast.packedGroup 6 0x1b4611f82a28d9f25cc367c2130d9f103426046cd90da241a363c0df12a91b162e486c58c9219b2361c95b0d871904361c6cf0d1909c613889648d7f255435fc5830d7f275c2c341d583aa256a35ec5530d7b156c4bb45e392aa178e19685e38aae160a289c5e30a251aee27986bb89f225da23dc97108f70fe423d46b792be1ade4a786ec8d5f25c4357c4530d5311f4354c9c108f506960d286a98bb619aa34ec20b04691a6e44b869b911e0d0234bc21b0d2f082c34bc5b70d0719044ae46658c4e255a331c1a70cc7230433045c192e2170619485c08caf193432bc64103b5074e0e9895a8ca72544329c98f0c7911fe23f89708c7b00cc4a846358c6a349a319c6331ae918ee31a8d288c7318d469546378c6635da31acd230c6b0e1c69246339ae218ce1c48d728c47256c311c21303a518864b8862188b611ea290c6150a4117e64ad85f9842617e230cc34b0c330c941c0460f8426183e4ad860f8426183e105860f8436183e4ae860f8c821a2a2aac5551a75182e2aa8d3c8bff155469f45fd9a9617f61ac8d4c8bf310340e945e986620b9a2eac1ab12b1170622884788b7b25542dec32d0b7b155c2bf45bb870e0caa1cec007073916e64b885b985ce16e623d85b9829a0caa2dbc6a912b9076e0ed895a868f1fac1a3c971068f0d1c4b345b586f216d61fb82e68b67189c4ab45b192b216c61fc81aa8b5f1e242d7c78104f309e44b240d58ac2035606a895c8b47257c2d1c59f0dd9164e460859188ee25c22c7c45308f109de13b89648b1b189c4ab427584ea25922c5c6b10de51616437858590e205722bdc4b50af7241c2bdc30d0af7218c1a0457588f625c22b6c62b12ad15764ab855d8c2e18aa2aacd370aab001469c41cf892e073e0e7849a8aa3139c2a8c1a70cc1150e3f185438fd20cb2296c1130a5b049c0b045238a6e148e4ad8523842625ca290c60d0681147e036851f80ce25d228ec1b90675146e431896881f703ec28dc5a312a914661c08519937e0df228bc95b0a2f1eec28bc7b30a2f0cb428bc6450a2f149c34545138bd20d02288c85f0a2321ac1a0450f840a143e10f84148a1b183c286c6190681107646b841d92b6107620e89728a17114c23d450992d2142643a85098f0222b2282c34708ed13f61bd84f1867213c619a84f192aa13be283896689db1764276c5c3068113ae2e784eb8b7e0d02274c33706fd115622a897289cf176c4ab44e592a61396293854a893b12744b944e387120cea262c305098b0bfc19544c38362256202dc95300b7016c2a244c1893625ca25fc95f097f105c37640fd81f203f607e84bd8dda257a25dc94b097703e44af44b5921a12d64f6890a84f709ec4b244079182101e2038958896337646f440018002340a257c0011a0112ae0008cfe894f000467e43a987522eea252c3a91771128e1d48bb689430ea45da449587522eca249c3a9176100960128b4a81b3036459b448f81b22cd2244c0d91665120e06c8b3088db036459743ad875a2c42232c3ad161d118e1d68b0c88bf0eb4585445d875a2c22016c02d15fd115e0168afc874f0e9c571444b874e2b821d1c3a3157511261d18ab8888f2a6c54f444595362a721d2c3a5151d110e1d28a8c87430e8453f4437874229f21cfc39f14dd0ebe1d78a5c885f0ebc52d434d869a292a216c34d14910e6e1cd8a1e88570e6c50e439987322832214c3991415109e6ed89f6884b25b4471442392da194a210c96b08c906d60da8958883f254420fc02f083f260401844178b5a254a20ac6f312bd00e601c8950881f1904207c3fb07ff10344ad43fb8c820fee32683f383b2256a1f1c95907af172c33043d592b20f5610983d584160f564ad83d592ba0f56320866687a725cc1e9c97107a711ec1e9c36309350f4610281d8879f026c1e7c545079f13444a843cd846a257a1e5c37b0797036c1bf43c992ca0f2611f83c9858609c21e3c965078f1dec1e3c789078f259c1e3c23f04e10f164b483c58ef622b21e1c00707870f6c1e1c4030739000667c8001800233ea1d4cbad07530d6c5d7402d874e00b6573802d805a0ea21d3c3a3074f0e9c1e1402d874e00b60168abe87472a6c1d1c3a315410e9e1d183a7874e2a921e1cabd07872b1456643a387460f0e1d28a9087470e8c1e1c3a115010e8e1cf83a3874629c21cfc3af073f0e7c52f43af94ae0ebe52c807180e20ebe4aa83af8a12255a038c071075f25441d7c50512ad009606c8025804a2ce206ccb2b01b30dc45964025805a00961d38025958a009601280d9959e036655f80d995362a8a012c3ad004b009406cc39f01b30e8c06cc3a101b30e9c06cc3a501b32c9c06ccac501b32ca406ccb1101b30ec406ccafd01b32b9406cc0d9075f297c1d7ca71075f0ebc1e1ca8107872a4455243b1962e0ec658a83b195d60ec64d68aec875f0e7c1d7c3a3075f0e841d7c3a5075f2b941d7cae7075f2b341d7cabd075f03641d7ca5f075f29c41d7ca81075f2a441d7ca9b1541036656a80d995a6036658b80d9962a036652b80d994b2036606c83af8ade2552012c3ad004b009458943ad960a0eb61aa8b06804b00941d6c3a7075b00b41d6cb01075b2c0c1d6caeb075b2bb41d6ca9b075b2a8c1d6cabf075b0ea41d6cae507572b4c1d5c9a915a90ea65628ace805b0e9c016c02d1551)) (q (ReplayFast.packedGroup 6 0x18ac406c25510190b2e165881f92d2207e4ab881f915a207e3c7881f90ae1d423b7c9550edf01c43b7c5030edd206e26a881b899225da40cc3150681189e038862789fe189e313895087a30f444ad44118822113210ac2150659204e10282369023153c2c0480f84d60d02406c31b0681202e4b9880988a62572322c9590c8b19143334807841e201e10885b6900b255c402c5cd100b13fc1d6480380e20eb2397c097065519ae320866a890f121c4b946278ef6189e39785d1847e259a2a7c5570a9f157c19644b7896e254224dc071093713fc24dc50709371b4c4a842878ba20a1e2e585d484ff09fc143c28712e9115e228849a885319ac4ac43b192a20ec601783b1930600d21d7c50912c90eb631389568737255c1cdc60d0c5d0d364a9834d8a8a0d362a7834d8f660d363dd834d841e0cb2064c95501931b04064c0e50193032419540d9958a2b2a012c025005b0364016c02d069b0e8c1a6c447069b0e941a6c3a1069b0e7c1a6c3af069b0d341cdc399073728cc1cdca2f07370e6c1d6c951075b015c516439b805a0e6e1d1839b888e0e6e1d2839b87420e6e1cf839b875e0e6e1a6839b87320e6e519839b945e0e6e4a9839b89a628b2016c02d07370e9c1cdcac5159500b6016839b964a0e6e232839b96460e6e1d88af887330e6c1ccc399075b109c1d6c9f5075b27cc1d6c429075b28141d6c985140d00b61d6802d805a115e225845795aa115e569845788ae200e575880393522bb2400c97310033144400c21b189d1ffe68c87ff86f2346a19ec7ff067b255419ecd43067b0cf46a047ff9a861ffe1a38d408ffb35a43fec0071ad51fee6bd87fb92d21fee4388d788ff336043fcc0091b051fde4b887f79b821fde22a8dbe8f931f244b847f582fe06c23f8c33912e111de203847681bf255406fc0e301bf037c3f8c9a30fe11fce4b487f390da22da3f8c37b0fe30dfc3f8c3cb0fe303343f8c13d065500ce01a8033931a00ca2fac5f512ed1fbe20e84c08fdb04dc3f6c12f12e91fae64387eb8dfe32220adc75302b51a2e345895a8acb25742b2c5650fd7192c2db47df8dca255a2a4c4d10a911f464ae87d18d621f423eec00506591f6e32387db8326256a3bbc56f0eef15c43bb47d98cd625623ebcdd11ba51f5618d87d592d21f5637987888fa703043e9c0c909891f4632085b68f9f36bc3e7c41d1b611f266d387c9880e36a23e2c6410ead07fe0ff895c8f8701ac19541298a92254a092c129024b04944ba426184c225d209cc12b027304e419d46f385921bca3dfc79b0f7f0c2c48347b992b21ee60d587b9836a1ee620287b783060caa0d6c097035b03940d6c06b03591ec64b487b190de1e7a3d6caaf0f5b14e455847ab891a25ca173c0a105cd17ae5a685eb8bd62d3a3d4c9690f5321c43cf47a7931a038a3aec33512e11d6e4b3875b8eba1d6e4f1875a86670c9c199c333065512ce25989508f4b026c3d2c9530f4b25443d2c5310f4b131c2a4427b84e609ee4c4827a8f470d341d7479f916a25a23cdc30906f5099664382658e1e322212ccc9904b3326c12cc25904cb09944ba407d80fa25a20fcc95503f325740fcc76503f31e6c0fcc45b03f11e760bf81b48f3725543cdc7650f370cac3cdc09701c91e663ca8799864a1e6619887998ece1e66195879785fa0df23cac37f0f2b0dec3cac3030ecd1e3e3c787888f2725743c9c7650f270cac3c9c18903f11e4604b8791813e1d9a3c7c2cb0f1f25a43c7c07d12c91e36293878d8a6e0cb23c5c2fd0f170c0c3b24789916225a23bbc75d12cd1dbe363876f81362542360c9550d83025c360c0c101c911e64b8847988f21b06246837e8a8f151c4a9421f843e1b023b6c59f12a91dae0bb833a8557259c155c2a70557263c155476981421da604c876786961d9e1a7832a836706cc4ac4417882e1d9e19c80e48ecb02fc3b2c0c506551d8e3e08763883a24323b0c77b11611d7e3bc875f90b222e23abc95b0eaf1ac4346475592ba1d560fd875580d607fa3a9c1330ea7049c19d47518c561d463138751863613b23a7c47912e11d1e4ac874782fe06ca3a0c7410e8f1d1c4bb421f843e1d3e35c895c8e9b15143a6c05b0e9b13744b242218b3e088619c86c68437086c110c2210e9b257c360c6c112b51d263d887498f720cb239ec95f0e7b03e411942a3819e0a8e06a832a8057259c015c2a3005700ac1554733825a1cce098897483b3256c0ecc19303b11cbe3bd872f8f121cb615189668e532544394c0350e5309dc394c08507af070419d407d916a01f64f388b0809f0f5c4ac401d92a2007603e801d92ea0076027801d803a00d209dc13b0675161e2c389548e4f254c393c4d90e4f1f1c2a24723810a0cea341c68312b51c864378721883a243a152c2a512cd1c7638e8721931200e238ec9510e3b012c38ec069006104264b3810982121c76191871d854e1c76369871d82161c764b2871d8f020dfa162c54f12a504263c28109858a2592068c0d10213042438ec04b06551c5e4ad871783ae1c5e32687178326257238ac7c90d991c461a784c08deb1a6c24e46eb869e1bae1be86eb8dd61bce3bf89668dd70b241be41d783ae256a374c95b0dd3017c374c04703ad1b962e586268db7190436dc6470db307f44ae46d780e2199236ac33908ed1b4e4b386d38586) (q (ReplayFast.packedGroup 6 0x28142134875940e109a319ca050c65217650386328bff17fc6c544a5894a2172438c4a51aad21862528d50867b0cf46a7485d867a354a1cfc39f156903661cf80d88c6b0e7c31a48319b7a20c23fbcdbb0fed0e566ce8394872f366c1cb460b9ac6182a429cd610c151556688855490a3343c2aa400199ee0002427ccf5000112be67984ae909b33c425744ab99de12aa425cced0955129e67584a6909333a42534847908e32821c5c38b191d211e1c58c8a801731d4005439398e20e4a1c8cc6d07210e3e634838e871b211c1c643a198ca0e321c5c3a10715211e1d08c66894730fc2514845987a128a250cc3b0941210e61c84a0892b30dc24a4841986a1252249cc33092520f6618849288db20f4236445d985a11b21d0c3a108b920f61d08c2e9077305c4284839982a214241bcc1310a520d660888529067303c42e482f981a2172416cc0b1105200660488828fff1ffc4424447980a22121d0c3a1088d1ffe60383a187422fa23fecbed07430e845e747fb87422f4a1d4cbab075111165d3844488872e9422147f99746110a21bcba1086d1f3e5cf8436885f1f3c217442d973610ba1d0c3a108591f3e5ce83a187422e023e5cb8507430e845b347c996d60e861d08b508f472d541d0c3a1167d18ee1d08b42891f2c842474489963e1222241c63b090510ae58d848287430e84215463b87422c72232cafb08c918e657c846488c72bdc231463795ea118a22fc63708bd0e96578845e87430e841d2463795e60e861d08ad687470e8456d40d987460362224c44901b10e8656383a187422aca31ac3a1156d0e661cc87a28963375c258442793e6109a319c9f5084d0e561ca882c872f0e5c3e74395872a20ba1cbc3970f91182e30588368bff17fc3fc460b8c1620e22ffc5ff0ff5182e30586368bff17fc319460b9ace20ea2ffcd650ff915562ff883c894b1554420433d894a0cf22ffc6390bfd155631a860a894b12942aa46398c7234d231ac6351a6512962528d308c731ffc31c46358f9618ea252c4a50c691ffe68b88428f97345442244a59a261ffa1c5cc630715128e4258832894321344234495909e2122249c87d10ed11b643f880088bb21d422ecc2b10f5111e601888087530ea441a4445894a2182221c4a310e110de2508888885f1254447442d912210b65cc849288572c6423643a595de11721cfc39f088d0e861d08444873f0e7c1d243a18856110a1cfc39f074110ae21b842b94da10ae217842b946210b2213c42b084f109c504430b86161f2e3e589649163101c4b848af9baa22be6eb84b09053177441442218b5a088220bc41712a91d363a689528ea31d444ab48a7915a25a2173c37905cd1dbe283876e914b1fd44ac4823904625a236ac6d512e11d863b089688b17162c4af45e986f217a21e3c781078d01ce0388072806700cc4a841b183622562378c8b712d11bbe34e895e8ca7194c01c41cf839e25ca190c005064101261a18048840308044ae41fb83f62572087c371021d07460e8895a892f125c4b946ad8d5a257231fc6f112bd0d6e1ad863e8c5f18bc4ab462d8c5a255a314c62912ad18ae31589568b2b1bbc4af435586aa1652352c6a512b91a9e353895c84e709cc4b245838b06255201ac03512a100c601889508d0f1a1c4ad46ab8d562572347c68f12b51a36346895a8d131a244ad46698cd22562451c66712b115fe2bf8954910f002444348558712215239dc73b12c9126624c8972893f127c4b9473f8e7e259241fc007107d109620e8424846f08dc4af42338466257a11ac23512bd11f623e89708c6318c44ab45818b0225522bec57d12a912e625c895081c7038c4aa45458a8a254a2a6c54d12a5203e330895881cb03944aa42a7854e259a154c2a912cd038607089548a97152c4a94037806e2542017c02f12a11456459896886a30d4428a47398e72259239bc73712c9194618d880e859325a4164c2c90ca30b0c328c8ad0ca321944b2426f830a09be328895a84d72574135c26b04df09bc355489d89a6254a44dc8bd1137218c4874899853a226644989768eb31d644b347a186f21e82085c1050217042c155480f862a203a10ac57d042b161c10ac2d1042b0b8410a43b387120eca0bcc35b02f1225e320871687330e645194891977a2efa447cbbd178122265de8bc2910b306460e48839832307a440cc19183521fe6208c4490fb3104623487b9882310a400c80118a921de4008c5690eb200462947ff8ffe347219ec33d1a891ff63fe8d6c8ff71fec6be47f98ff236123e4c7c91b551f3e3e78db28fef1fdc6e14871977a2f12430cbbd178d217660c8c2090a73064611485198323092427cc41189121366208c4a90973104626484990023162423c80118b521163ff8d1e90871ffc6904841867a351a41ec33d1a9120ee3fe8d6e90731fec6bf48378ff2361a41acbbd179120ce4008c5c90631fdc6e2402d805a2d22417c7c91b5920b63e78db4804b00945b1461b92d2186e4a587b08c23186c308c611068120ae088882b82320cea1f5c7c112190f9e1f383eb87d60cea414c705107d07f63b281fc904f101c413c3f9120d06ae4ac81ab8356209e2d88827880e241a2f0c9590bc3027c26145c98bc217262e48340904b21c44b447cb8f96254a411c86f1159207e4568968901b255c406c3ad101b) (ReplayFast.packedGroup 6 0xa64ab80298bae00a64a880298052038a0e8c3db025f09341ce40e392aa038e4a580e381c604be379812f825e07464b281d190da207a097c14d025f2544097c3f5025f0ce4097c309025f0154097c247025f0304097c033025f25cc097c069025f0d3c097c813025f20a4097c3790b71038e071812f829a04be19c812f88aa04be1bd812f86fe04be21c812f8fa604be262812f8fa204be030812f80d604be0eb87aa813b009c04ec4e7013b16ac04ec59f013b255404ec339013b16b404ec969013b252c04ec957013b175c04ec951013b00a404ec14d013b0274097c071025f01bc097c967025f038c097c56d025f2574097c615025f13b4097c6fd025f2594097c055025f0efc097c247025f0b2c097c033025f09c4097c3cb025f01a4097c3030655038e229897281830e04060c9b906fd02ee3dd832c813b00a404ec14d013b252c04ec5ab013b167c04ec955013b0ce404ec5ad013b088404ec0df013b012c04ec09d017720a405dc6f30177231c05dc965017721b445340298b3e00a64aa8029867200a62d680298f4e105a013c59f004f2554013c339004f16b4013c0e3004f0394013c6c7004f0744013c969004f255c013c071004f167c013c955004f175c013c951004f01bc013c967004f15b4013c5d9004f16ac013c14d004f139c013c339004f169c013c5ad004f1664013c455004f02ec013c6f3004f25cc013c44f004f114c013c95d004f2364013c55d004f13b4013c389004f0cec013c029004f0304013c027025f1314097c06b025f01a4087402792b6009e2068027829a009e1c08027891a009e1a78027825e009e19580278b6a009e01383f192960fc62c2881e8183114c060c95d018316ac060c14d0183167c060c95501830ce4060c5ad01831154060c8c301831f44060c64101831594060c7d30183159c060c0c107e3204c1f8c37907e316d41f8c78d07e30cb41f8c24507e323841f8c96507e31a441f8c8590123194428a4029805202463a9809181220fc64ad83f187020fc63e987d0817715b405dc33901771e6c05dc37b01770f2c05dc96501770c2c05dc30501771de405dc7650177257405dc8d90177184c05dc4ed0177216405dc51501770c4c05dc89900db132c39c4029805201b603680bb8ea602ee05d83f18fa2256a112c3f1044907462d681d18b3e07462d581d192aa074619c81d181c6074636381d180e2074607281d192d207464a581d192ae07462eb81d192a2074603781d192ce07462b681d183a21c661bd871985961c663ea871992ca1c6627686fd90da1bf63e386fd916e1d7a0e8c30b03a3074437ec8c109d907462b681d191b2074618d81d192ba07463c581d192ca074643681d18ef222e209bc965026f1f1c09bc965026f1bf409bc86d026f13444444125824a04de3f6833a825f01ac097c06103a101b6036812f824a04be19d812f826e04be097851e8e271c64389c71312ed236630a856c91af234c48548cf8c2a0d0244ec95d113b115444ec8c311392336122832a81c7167c071c95501c7255c071c5d701c72544071c5ab01c70ce4071c5ad01c72634071c0e3119b0534466c829119b0274466c095119b231c466c965119b25a4466c94b119b21b4466c0df119b1bcc45348c792aa231e19c88c785fa231e46389729197043419548c9819a0caa292c5250659067e0cf83f28e8b333c3a2c7451999231665688c59952231644088c4918f1d9c1c048c5998a231666088c599ba231666c88c5909a231642588c59a1a231668588c5910a231643088c59aba214a461c6b1101523064b488c190ae23063cf88b78622242245ac44f12e5034e069832a91671acc405489d8c821aaa448c1af0675223e02a895091131de439b484788a2204a416c45312e5015e02b882d913a2542414c0951053027419548138ece204e26283808fff254c3ffc4d90a8d13ee27d89768ffb32e466b47cb997233423e4cc8d193d11b66468ca4874311b41d0445d88ba0e82223cbeb105910be21784468f472fac223442d885a2f42241c48317051b8e5b48b828cab2da45c4463b96822d4a215cb4116b10e961d2842a87171f2c1c5c38b071b0e34236c46d0c6b1f24217c7a3085f1b8c217c42f0ad71954241c63b074718d41d1c56b07470e8c241445f90ca20a220bc59f082d0e8e1d1845e873f204c4af439987320e7a224c399089103661cc80d88ff70e6444447cb8732211a1c5c39907150e361cc838c88db0e6423647c987321ffa3d1c3990ff91b8e1cc87fa885f0e64217465587321f2a31dc3990f9118d61cc87a28ad70e6431d44838732120a22fc39908bd11ae1cc863487470e641d144698dc62392233c91d0ca90d8648e856a80eb0d8403a43f188d611a21f0c46b07c10e9e23383f081b303641d3488981b22b72224c449111118d631a8ad8873f0e7c56c4889873e2b7a1d1c39f074520c64188dca872b365c1ca48719b2a0e52305c60b1b19214e4298d8c8aab1554438485190a221c2442c5551aa9220e4288d548003338c000484f99c6213a440cce1109d21fe6588cc890fb32bc664483b9962332a005c00b192d128e41d84a2908b20ec42248399072211243dcbe117f518e65f08bfc87532e4c1d44025804a2dea232c02516f1112e2258464874f0e9c31c46358c6a2b221cfc39f159121de6e78dd2884f)))) (q (q (ReplayFast.packedGroup 6 0x91c1cec121073907f60fe895c8a8f02ac2a349ad82ce25724d5c6b10ded26a621f8906934f046411ec3bf04792696371842c9347026c2ea49a180c2075a26dc4db1343133c4cfc951133f08fc01742a7854a0a9e4da82a6933b25c44cec3390b21266e161899b866e0dea4ccc26f133319040da499792ba265e29086aa932720ac4c7c1a307e526361a289669317086c4b9424184822592209c41307e5262632588a2930f13fc4c3c5d707590ede1de83b6930b04540da498392aa260e27f857c93030f9c24e470d8e1a20fa496c6c3125925fe64d897f936e32624becc8712fb093c644497b92be25e6109823492df081411a496d95aa25b62b08ad286bf20f41afcb8706bf0d7c400492797aa2fba1afc92717dd0d766a5835d9a9a0d761af835d86ba0caa319cccf0c6726f466644a987760cea213c633084f12a4213496b92b225ae08b85d484eb321c13ac707191109ce1398275936a09d2433cccf10cf3334433c28f10cf0a0c4ba43b7876e0cea42dc85b10cf219c1a0496386221b0a12fcc9b04bf097c64c49618df21d624a3c4e30c2125163638945935203a2401c8030d8d20661da833a84d709ac40c493d8ef224f2146cccf051b0a34666494386e20f9a370c5630dc12506350862a927f09c449fc195067524f619b896692770a141a046e185461b862ac86e1870e0cb208dc11b0dc3045c370c6e10759117e003845e9273215c49cc8d3121d24de0e582a8926b01c41d646e189fe25422fbc2a30db117b628985ed91a61a32234c5f70bd90a26667828985123332212c6e1084b11a42124885969e221609c8b4c84cf32a4133ccc104cf337c133c84d04cf3434133c88504cf214c133cd5d04cf2184133cd0b04cf212c133ccd904cf336c133cccf04cf3334133ccbd04cf0a24133cca304cf0cac133cc9b04cf099c64c45ed8bda0d023dac7af0f6b1ed42a74185830a24d60bf86a492670614499c17f0b6d24c66c8893187ce363a497c955125f153c2c3492d84162572495c563125715641964929800e0f9a493c7cf17a92496643892584823222491c96912471e1c40f45e7843608d22f2c5e50bcf179c35e475792b61d5e4ae8757913a1d5e32087578ca21d5a490c3fb124307644ae491f92aa247e3b280e48c3f256c30fc78d0c3f0cb430fc64f0d1d08f611e839c8c3b187c30ec61d068109ee13d8964923b255448ec4ff0af924660798272922f136c2a2491584ee245606e827091f7259c47dc7e311f7141c47dc58911f70b943ad48e992ca23a627f88e98a0e23a64a888e992ce239602a83c8908f21bc42348e392e6238e10d849691bf1c5c46ec21b12e5236e5bf88db8c222df2467c07b119f02cc4ba415b930e056e08e815a82072564081c95b0207116c081c17f02071d1c081c1b50207100c081c40502071d4c081c1db02070fcc081c0470207040c19548c7846212f245bc955116f153c2c348a792aa229e2a786be911328b4444c057145d1d0e5e587438fb62f322cccccf0b3333342ccc5990e871d0c4bb48699b2221a634d8d8e908f2094423c86d108f0564423c05b12c91fb635a880a85832d3c160c135169909861a9826185820e0a121c4010487090c1ce425784ae0982069c96501a709cc069c27101a7096c06947d38a9602ae05a80ab81560caa3e8c6f3103d1e9e20385908e9718bc3a5c39b119d1b4645e86d190d6241a063cad5018f031c5694599999e16663a58ccc84c7326c131c263193106b63688966804f16ac013c5ad004f167c013c955004f0ce4013c1ad004f009c2ccc9590b330fe42ccc1b10b3316643d3c5d50f4f027c3d3c84712e51666013859992b2166608d85988daf025c36bc09f102506b64b481ad804e06b64ac81ad8b5606b62cf81ad92aa06b619c81ad8b5a06b64a581ad8b3206b608d81ad835a1b5e20386d7880a1b5e20b86d792ca1b5e06086d792e61b5e4ac86d792aa1b5e19c86d78ece1b5e3c886d781ca1b5e03581b4835b009c0d6c959035b16640d6c11b035b25a40d6c94b035b16ac0d6c59f035b25540d6c339035b16b40d6c1ad0daf175436bc09f0daf25cc36bc7670daf0dfc36bc0c10daf1bcc36bc9650daf21b4453442184ba1086129868c844b08942104599804e16664ac859992d2166636b859992a216662d685998b5616662cf859992aa166619c8599875a166603885998b32037a36bc59f0daf255436bc6d70f4f026c110479b8ede19923afc6f30ebf0b0c38cc81f0e3321b44b246fd8ea6074a25bc951096f12dc37ec9d3097106b64ac81ad835a255237dc78d0df7235434545b992ae16e630a862a8b6b0dec2dac37f0b6b043426241b192b206c64aa81b1812e06c607281b180d606c22d3c181036516664a585998de616664ab859987e2166640f859992ce16664368599858625922b2c8bd0acb21a42b2c6fb107d009e01385658b5615962cf856592aa159619c85658b5a15964ab856592d215964a585658c5e15961d6856580e2159606f85658faa159637985658f12159640f8565860e1596436856590c615961a0856592ca159613e85658586159621485658ede259a2aec75312b5139e48384e7861a243220bc7c70d990fc6281866481c7040c0ed409d877e02761dc833a80531e6c4b2402792d2009e0138029813a00a627380298b5a00a62d580298b3e) (q (ReplayFast.packedGroup 6 0xce42ba499992aa26661a389d88f7f254c3dfc7b30f7f14dc2a545ff892e17fe24c85ff883226622efc9b90f7d0e562ff8394805b00b45bb45db805a2dd206cc0d913c516b607d89528247177c091c9510247048c2d6c5db12b10d261a4897081f716b407dc0fb12bd1e6e3cd895680ff123403f410388b2040a4c6c98d12a91d2e3a58956842b08544aa4a598cd62562527ca4f12a9013602689508d3b1a744af46ed8dda257a512ca2512a5274e4e98954930f261c4ab48d991b2255a1f8c3f112ad1be645886f8934f0f6c4d34a5792ba295e1058a5788a607fa3bfc77f0a29295643a8a55802a2172520ccbd148332fc520ca411969294e6db8a539b8e20c216bc2d7121d26ce24c89b39366127a528c03b12e91fae13a87eb8fd6259a527c59f0af929364128a4d8876241a525c955149716842be4a4992be29262d58a4992be2926358863e948f16ac2a2494392861a6a10dc9730437086c2604a45979629160c58bcc8dfb1bf44ad4a43883a290e21c890c948332cc520c97f0f9128fe1a9897493fb27f451fc333147f0dec51fc37f147f0d2c2624a3d92b628f63c68688934301ac4d04a3b80e20eb251ccd0b0aa928de2208908946b12bc51ac555146b342c519c84b146712ac519c63319a928c6206844c945f091c19d4a2d89da1e6a4d2c167134928ae3c68686945314fc34546618bae1982513c951144f045c513c06f144f0154513c23f144f026c01746ed92961bb2512c59f0a892396472896494472554511c59f123924f64b4893d903e24f649e878480c30184195425385f2094e12983409443206c0944a1f8a96287e0f5854483db1cdc0f6c1ed0e7d06f60de8a1f8372127250ec7c112a5286e0388a1b80de286e1d68a1b8bba254206ac7fb01ab112406ac0d513750ff61fe8a1b860a286e1978a1984960b9a080c101143303e448e4a1795aa285e5698a1792da285e151895c934b236c4d2ca0709c5124e41e84938926269661489a58f46269650589a481ab2b5406ac0d515a527966ad89e58bfe364a00cc951003321d400cc01910b9122624489e4942b01dc0184a13849e2542505cb7f1417185c5be45559a1a15562aa8a0b90c2282a38dc71b1935264e4aa89938b422472026c04d1327003401a471b8e363262324c64908511476088851d823214760f1851d8a3a264a508c7c712a50c8e1918a1186960dfa4d1c9591347045c4d14a0f8ea625f60c083f284eb25f413ac27512a1283604c832a941735744294a09969e28262348b4c8e872f2c3a1cbcd0e871d0c504c64d12b9281e5bf8a0796fa281630b8a0582d62572501c95d14072354501c8d31407153c501c521138d2806246857493ff35744ffc39513ff356c2ff406580ca0fca347c95b0d1f190434747dd8a521f724fec2ff13fb0d3c1be49fb929625a24fcc4f10edd1e4e3088792866f0cdc36347dd8a761f763ee80aa90f321e44fcc7c7120d27de379896893eb25744f9c6b113e7256c4f9c40d12e527c62be89f193c2161a2c0c5430b0127be12889ef875a27be31789ef83ea25da492c0810a3923164aa88c5925e23163f2857c8eb710142f446f9904a1be621e890685cb259c172c77905cb1d6c172c75905cb0b9437cc6f9065922264b9888992e222262278889893a22260e3847c88ff25c423fc44f08ff0f6423f47858f0a22263c0837a8c6b0d2c1c0456b8de615ae3bd837a894b3624252c9251189099e49282679b12099a1c5c9250949047e08f838b91120e2a1c6c11f071b22241c6448f823e123e4448634875322241d4c11f0ad50e8e08f83a391120e8a012c02507510e66444839888932224224446b911211aa215c11f0855036606c848e8ff722243fd4851924a21422aac9250aa9182e6c4860a8c77047c31d48539b12214a2ffcd890bfd220e492888290c32494430433d924a0cf2241c8890907047c241442f823e10be444842e874322241d0c11f0741279608f8b4493c7047c5a3402d805a2d824d1c9a312b11eae4a487ab92961eae1c087ab8f5608d24f0c20f13c30b8419649df843625ca4eec40713bb11542ba49d992aa27662a7858293870b0c4e1c6f30e6d08963d9822591aa12d2111c9c312e101fe03f8223821a088e112822293af184c4ebc60912ed274e03789d3868a1b1a4c6c071131b140c4c6c98d0d8d273e20e849c939b1144240451d83c614724e5c72712c927264ac89c987f206ca2e9c5d30cd927164e28952938f25744e3c6a7138f276c35249c5899e15124d8c78d13630cb44d8c8d50c1d092612489b18dfe25920c7c973031f125c0c7c499031f063c4ccc44f06751f2e4cc87cb8c822562232c6f90f41112e424844b894e0eae31987ca84df126c4ab418b831609be137895c804b00b4012c465004b2d94012c02507572d341d5c9b1169d036644480d981b20eae57683ab95d60eae1d5844a8c673394319c63319cd24966968925861634ba016c02d023f249408fc951023f2cf408fc11f167524964ab8925967a24962ef8b3a804b2d7c012444b8ff6112a13ac92504eb09d44b245c78b8e27162e181b4934f100c4d349c387f216424dfc15f137f26540b049bd83020cea3e6c7c70f9b1f043e6c7cd137b266c4b249bb955e26ee0558ab0936f25c44dbc45508f922460ef8890936b04540db49af990e26be1248c88873b) (ReplayFast.packedGroup 6 0xc74067c951019f1b142bd405b91ba016e0d0805b80b6033e06780ef93161bda067c1ff019f1ac437b405b8dee016e021805b9316016e46e805b8d62016e0d0805b8db2016e4ae805b81de016e201805b924a016e1fc805b834e016e203805b819e016e4a9805b8f82016e483805b80b625a2067c953019f25cc067c403019f2494067c0cf01e30304078c2910161033e0d380cf880a033e20380cf869e033e3b380cf8eca033e06780f18d7e03c62c180f192ce03c61a380f1858603c61bd80f192d203c618580f18bbe016e02d858481df010c077c8dd01df0fe4077c1a101df1014077c40701df1bdc077c98b01df1ac4077c0f101df1b64077c97301df2574077c9cf01df1274077c49901df2434077c0ef02c71d9c0b1c30b02c71d940b1c0cf02c71afc0b1c58302c7259c0b1c347152103c64c580f1939e03c61f5895281630d1c058c339149d010e46e804387f2010e0d08043834e010e2018043880e010e07d8043845e010e46380439526010e4b28043808602c64df80b1816203c60ff80f1924a03c6078816382b2058e02a816392a6058e4a88163914a058e4ab816381f6058e2eb81638cda058e33786f681e32094078c9cf121d02c607d80b18d621bda047c6f91529010e549804392ca010e1fc804391ba010e0d08043834e010e20280438352010e2018043880e010e07d80438086023e35886f680f30d1c3a74043845e010e0ff80438db2010e01e804381f6010e463804392e6010e4b480438e42010e43780438dee010e24e80438436010e4878043924a010e04780438162010e338804380c2010e09e8043869e010e03c80438656010e03480438ba6010e4a8804380aa010e0b180438c7a010e01c804384d2010e02180f1809225d2030c13d00c303c40304a9387f22a4e2038a9392d22a4e50886cc91bb2374549c96515270fe4549c407152725a4549ca110d9923761fc88dd9526237646388dd845e237607d88dd834223760d388dd8806237620388dd91ba2a664ad8a99916a2a6654b8a9992d22a663908a998ea60fca46ec8c30ded231e07d88c6845f08bc46e4a978ea626fa549ca93152f254c54bc027152f277c37b4a9580b60562549c953152725a4549c3f91527009c549c6f7152725cc549c8b51527230c549c95b152711c4549c1a11527100c549c4071527105c549c96515271d4c549c3f315271d8c549c48501812a46161837a951f2434547c41d15152a361a783809517256c545c7d303ad198633089589513015450640298de600a63bd80298ef200a2543c123150f172c0da46c1943a1b0618586c187021b064a986c18ece1b063dd86c18f661b062a786c0950b254c542c7c70e9911a61a38469867211a62788469949e254a09cc46902712a0e1168a8393be105249ec971127b114449ec3250ae911064128441920e1106220893d878224f649e89648c7f1ecc4a9422f81f608be117863e931f24944c74a4792a6291e3e08a4689a7134c541c4dd15072544541c05512c9229626982c48e5f141c2be42a792b20a9e0bf82a7914a0a9e2f0872e83d3259c0f4c1cd03d307a415344fb861213ee4b284fb89b2254a27ac4f509f50d264a9834982520d263d0878c868f0d1c1a4c34912a92a064b48a818c5e2a063a58a5d90b22972009c01312e929fe07788ca900f201c1964a7d8a72256a53dc95314f71e342a54a798a6229e629586ba88d300242344a778a8615f253ac95714eb141c3324a73854225da538c347040313c4100c3390af9079610081e583ca1b620a6c1ff029b05341004a6f996a29be4bf8cb294db207c536c3070f1129ae4b88a6b866a1642534c97114d32774534c9c1136d1b9e07d86e78dce29964c5823494bb184c52ec9d714bb226452ec7730a2928361e081588e1f1c3c4a84777836e18a60508a0c8c1f255c307c9f9075903ee07d8952841b22c4106c20d0c1f257c307c26b12a516b62288972863f020c19d426b92e209ae2cf826b92aa09ae19c826b804e15d2106c971041b197c106c20d04d709ac4ee429189e2255a106c971041b197c106c20d04d7255c135c4f107590836106826b94ca09ae473826b91ea09ae52e826b92e209ae2d6826b917a09ae458826b8aea09ae4b4826b929209ae4b9826b88a609ae4ae826b846a09ae2f3826b92f209ae246826b8d8609ae135829186fe0a463798514841b2974106c5ad041b08d4106c971041b197c106c65d041b0834148c31d05232774148c98b052325cc148c3390523082c148c95505231ab4148c56f0c5108364c5820d85e2083645e820d8cba0836458820d841a0a464b9829194c2255a106ca65041b239c106c971041b1974106c969041b262c106c973041b0ce4106c335041b082c106c213041b183c106c955041b259c106c95d041b1aac106c5b7041b1a34106c1ef041b0a44106c31f041b1ddc106c20d14d31dc435e4a678dc208024c6c4ff131929962d68a6594ba29964b48a65917a299632f8a6592ae29963178a6594ca299e4ad8a6794ce29a64ae8a698a4229a64698a6990ae29a63cf8a698ca229a6361823494cf16b4533ca5d14cf1bbc4b94a658b5a299652e8a6592f225ca531c74b12b929864b88a6193ba29862ba8a5f88a6265a52ec8b114bb278c4a94a5b90da207a4f1c97113c7009c4f1c97113c7167c4f1c95513c7))) (q (ReplayFast.packedGroup 6 0x23e4af808f880a023e4b4808f904a023e0d0808f834e023e4f6808f90ae023e437808f90c6023e436808f92ca023e137808f811e0a160ac828580aa0a164a9828592a20a163d982858f760a1645282858a0227c2137c6bf04df08ac137c95704df141c137c57d04df18ac137c7e904df1844137c52104df299c4ae4269845e09a6021826987f209a62028269880e09a64af826992d209a64b9826992f209a6377826992b609a64ae826992ae09a628382698b7209a61d6826989da09a646982698d7e09a653882698d8212d2117c043045f0fe4117c407045f257c117c0fb045f25a4117c6e7045f255c117c507045f0eb4117c62b045f25cc117c65b045f1764117c979045f1bbc117c95b045f2574117c521045f215c117c8d3045f12d4117c90f045f254c0fcc8ed145107a618d81e986321aaa021c04303d3252c4b441458a861192078c45101e30c943a740ef863a1ab2067c7e90a9d016e4ad805b8ea60fca021c3f90087101c021c05b0087241c021c043019f21bc4b44043880e010e1fc804380b6010e48380438086033e4b280cf90da25a2021c043019f256c067c403019f0684067c407019f0fe4067c05b019f2434067c41d019f03bc067ca83019f0fcc067c753019f0024067c145019f033c078c4e701e3069c078c1a901e303c40f4c95703d313b40f4c5b302bf01c40afc98d02bf141c0afc95102bf174401740f1880e03c61fc80f1835203c602d80f181de03c60d080f1808603c648680f1883a03c654180f187e603c64ad80f1880603c63a980f1801203c6078815f82be07a603881e98b6607a62e3895682bf25540afc0cf02bf06a40afc3390d8d03c62bd896881df0fe4077c40701df016c077c4e701df1be4077c90701df010c077c95b01df069c077c1a901df100c077c15901df057c077c75301df0024077c0ef01e32594078c08f01e30154078c95301e32544078c4d301e3167c078c5c901e319b4078c95501e30884078c07101e312cc078c4b901e30bd449d40ef87f203be02d80ef880e03be48380ef90da25a2067c05b019f1be4067c1a7019f03ec067c8c7019f033c077c08f01df0564077ca8512c9033e20380cf87f2033e02d80cf920e033e437896880b725a402dc04300b7256c02dc8dd00b70fe402dc1a100b7069c02dc40500b706a402dc40300b7101c02dc95300b7105c02dc7b300b70c2c02dc7bb00b71f0402dc96500b707a402dc7dd00b703bc02dc05b019f03ec067c0cf01e303f4078c0f103f3259c0fcc2c503f30b0c0fcc33503f3136c0fcc38303f301c40fcc06103f322dc36c40cf918e033e20b80cf92ca033e4ad80cf952e033e06781f981fa2552067c0fb019f03f4067c0f1019f259c067c2c3019f0cd4067c3d9019f0e0c067c061019f1b64067c26f116d016e4a9805b8f82016e20b805b92ca016e185805b80b6033e2cf80cf897a033e11c80cf819e07e64ab81f9858607e64b381f993f20b2a077c3f901df25a4077c40701df010c077c95b01df06a407741e987f207a64b481e9880e07a602181e992b607a60d481e983d203be20b80ef92ca03be28780ef92ba03be35c80ef845e03be3e080ef861603be37b80ef8b3e03be4aa80ef844203be03880ee83d30fe40f4c96903d3101c0f4c41703d325940f4c04303d3256c0f4c8dd03d306840f4c1a703d3100c0f4c1db03d3075c0f4c41d03d31c840f4c90f03d3226c0f4c82503d3215c0f4c75303d300240f4c34103d307e40f4c15903d3134c0f4c05503d325440f4c5c903d31b140f4c66d03d307fc0f4c28503d312e40f4c4b703d3255c0f4c07103d311a40f441f9808607e64ad81f9880607e63a981f9801207e61fc81f992d207e620381f9882e07e64b281f991ba07e60d081f9880a07e646381f990ae07e63e081f98f7607e618581f98f6607e606781f9858607e64b381f981e207e619c81f9945a255a078c95501e3167c078c8a701e31afc078c95d01e31b8436c40cf918e033e1bd80cf8162033e27e89568087010c4b440c985d21ab2021c04301932594064c3f90193101c064c41712a5016e4aa805b8672016e072805b80c20e02021c04300b70fe402dc40500b706a402dc40700b7016c064c0cf019325a4064c953019316ac064c59f01932554064c33901930394064c1f901930c2c064c5df01930bf4064c78b0193139c064c86301930324078c95d01e31904078c6b101e107e62cf81f992aa07e611081f98b5607e603881f992aa07e619c81f985960dea078c61d0d59033e02d80cf8086033e46e80cf87f2033e0d080cf880a033e0d480cf880e033e06780f1950603c607881f983fe07e632081f992a607e62d581f98b3e07e64aa81f9867207e611081f981ca07e603881f982c607e618581f98bbe07e617e81f98f1607e627381f98a3607e606481f98d5a07e6290895682c70b2c1bd40cf92d2033e02d80cf8086033e0d480cf92a6033e2d580cf8b3e033e4aa80cf8442033e03880cf819e03ba078c6b101e3277c0ff40ef867203be165837a819f010c067c05b019f101c067c3f9019f254c067c59f019f06a4067c5ab019f2554067c339019f0394067c1a1019f069c067c405019f0c2c067c5df019f0bf4067c78b019f1be4067c86f019f07e4067c0c9019f0564067c641019f1ac4067c6ad019f16dc067c055019f) (q (ReplayFast.packedGroup 6 0x1272047c017011f010c047c1a9011f023c0a9c95502a728740a9c30b02a70ce40a9c95302a71b1c0a9c7c702a701c40a9c96502a7054c0b1c90102c5054e4b48153943a054e19c81538616054e1bd81538de6054e11a815392be054e40f81538a2a054e476815392e6054e34e815392f2054e4ae81538d86054e18a8750811f005c047c043011f0fe4047c1a9011f101c047c969011f255c047c4b5011f08bc047c973011f1a74047c95d011f023c0a9c5d902a7175c0a9c52102a725440a9c56d02a7274c0a9c9f912cd023e4aa808f8672023e49a86c6802f023c00bc967002f005c0a9c153034f254c0d0c7c103430c2c0d0c7c7034325940d0c3351521054e00b8153811e054e4b381538086054e1fc8153834e054e0d48153880e054e4b48153896a054e4b9815392be054e11781538d3a054e4bc815382a6068611a81a192ba06864ad81a1931606864ab81a191aa068633681a189da06862eb81a18c2a06864a881a18d5a068631581a18a9e068603881a18ade06862b981a18e9a06863d081a1849e00ba0a9c95f02a71a740a9c9790d05040622a810188a616da00bc08f002f259c00bc043002f068400bc1a7002f06a400bc101002f005c0a9c95702a7257c0a9c2e902a728440a9c96502a70b440a9c0f902a703ec0a9c28502a7161c0a9c15312e50ba63d98952850b01c4142c4ff04d3223c4cf415385c2054e2a78284802f040400bc347002f03ec00bc08f002f259c00bc043002f257c00bc3f9002f068400bc1a7002f101400bc1a9002f100c00bc407002f09a400bc22b002f25a400bc957002f12d400bc41d002f0ba400bc8d3002f25cc00bc31d002f054c00bc54b002f19d400bc67d002f19b400bc5d9002f13b400bc5d7002f002400bc951002f194c00bc2f5002f130400bc49d002f1d9c00bc177002f005c19d431d896a0c76469831d81f60c764b9831d8e9a0c762a5831d8cea0c7633e831d8cda0c76543831d8bb20c76276831d8bae0c760ae831d80120c76329831d810a0c7619d831d837a0bd622a8a5e85d325a4174c4b505d31074174c22b05d3256c174c3f305d31d4c174c3d905d325cc174c44f0e9d09a6021826992be09a60d08269834e09a60d48269880e09a611b826992ae09a613482e992e60ba607d82e984260ba610582e992b60ba64ae82e98c820ba63a682e98cda0ba6543815884d3023c134c96704d309a4174c95705d30f64174c04305d3101c174c1a705d3257c174c0fb05d308dc174c1a105d306a4174c40305d325cc174c21305d3082c174c95b05d32574174c64105d31d34174c66d05d32a1c174c5d705d30584174c65305d3066c391426992ae09a6080826981f609a6021826992be09a60d3826987f209a620382698e9a09a62a582698a8a09a613482e982b20ba630282e98b960ba648582e98cda0ba64b982e98cea0ba64ad82e9842608da134c34704d3010c134c95f04d30fe4134c40704d32094134c90b04d325cc134c23704d31d3c134c98b04d3084c134c20b04d31154134c95b04d3234c134c67504d3265c134c5d90cd904064b48101811e04064b38101808604064af8101834e04060d48101820209a617489568203101c080c3f9020306a4080c1a702030684080c0430203257c080c08f0203259c080c10104d3256c134c26905eb12d417ac8d505eb25cc17ac23705eb082c17ac95d05eb190417ac0fb05eb03e417ac57d05eb1d3417ac54505eb19b417ac9d905eb01c417ac4ad05eb1e8417aca13005d09a607d8269845609a64ab826985d209a625a826991aa09a64b9826981f209a64c1826992a209a63a682698afa09a62c1826980e209a60178269849e09a63d0826994f609a62a782698ac609a2174c0fb05d303e4174ca1105d3260c174c96505d32544174c05505d3267c174c0710af9040607d8101811e04064b38101808604064af810187f204060d08101834e0406202810183520406203810181f204062be810180e204064b4810185d20406115810192ae040608082f592a20bd617a831d94220c764b2831d80aa267a17ac95105eb254c17ac4b505eb1d3417ac54b05eb107417ac02f05eb1a1417ac24f05eb075c17ac7a10fb90ba64af82e9846e0ba61098972811f023c174c04305d3257c174c0f905d325a4174c2e905eb257417ac08f05eb010c17ac3f905eb101c17ac2f5063b12d418ec22f063b257418ec957063b141c18ec3ad063b2364276422f92be08be469822f845e25ca17ac2f5063b141c4ab42f592be0bd650e82f592ae0bd62dc82f586720bd618582f58c1e0bd611a82f586f60bd632d82f589da0bd64c582f590ae0bd63bf82f592e60bd618882f5862a0bd64bc868c85d3023c174c04305d3257c174c97305d303e434e429192a60a463d982918a960a4616d84b4850b0cb4142c559050b2574142c20b050b114c36c426990121b62117c97912b5023e134808f845e023e021808f87f2023e0d0808f880e023e04782858d7e0a1614282918afa0a463f482918fc60a464a9829185220ba63d982e98a860ba62a782e98ab20ba617482f5921e0bd63cf82f586221d42174c95d05d3257c174c8ed05d30ba417ac22b05eb1b6441642e9846e0ba61cf82e99316145a148c54b0523242c148c2db13c10a16283895684df082c4b9408f84d2023e117808f8086) (ReplayFast.packedGroup 6 0xe8625083a187260e864b783a1970e0e863e783a193a60e865f783a190020e8624a83a187220e864bf83a1995a0e8666283a1804a0e8625183a180160e8643f83a192a20e861cc83a1874a0e8631d83a189260e861c783a193620e8665483a199820e8666f83a180020e8645283a1997a0e8665183a188da0e8612c83a194aa0e82063c0c715a52386371842c9107209440f480992b620263c6880991c21a2a3c2c46d0f0b330c3c2c5590f0b33643c2ca330f0b33543c2c93b0f0b21243c2c8610f0b26bc3c2cd5d0f0b0cf43c2cd5b072b36641ca46e5875a1b9646c84ec84eb1b944ab426584ca1e120d3c275034d15661328a4089132024244449384ea124a133c55904cd047e13a811f9012047e132811e871b09d41c6c8090719123e13a848f9012123a1d4c80907510e8e40483a2874b20241d247c984ca1f22428c55910a111b6132846c90f7156444144839012120a217c809085f09d421743a184ea0e8640483a080170994005442d84ea10b2012c02510f709d443d463984ea18e6012863893a709d45ea49b184ca32424d7c5591a1100b60168b8e81b303645ae499f805a2e424c1c27517b1260613a8bdc92ff0994649496f84ca325249dc5591a1524de2ac8d0c919303645ad471f99361c7e38f8c988e3b330438ecca30d8b337c464406592b601961fa806587ee019637e80658ea60196032832a8acf03ec2b3c02704690f8608983e1823a0cea167c3e1059d031e56a80c7818e159a034c95100d301a438e4091861e0242183c789060f0c1c40f40bf92e602fe05f86c4860f0c1c3a8492d82de24b60b6892787ce14522aac5750aab05cc3a7402f92a200be123802f823a00ba252c5dd094b17141a042a58ab20a9665682a599520a9666382a599ba0a9642682a580020a962aa82a5894a0a9668582a594de0a9246ec75301c5165610f859481c7038c1f947bd8f7a1b32466cca3119332f4452c559114919263248958914f1694453c94f0ded112e3fe844a914b336c51a489b92ba226e0c4888f92ba223e05f86d886671e5c199c3330f291e5e1a787968fd71eb43f5c9bb12b5174e06c85d3804a174e01685d384ea174e13285d38ab2174e5c785d3888a174e5ee85d397ee174e31c85d3908a174e00585d396ca174e5ae85d396e2174e5c585d38ff2174e5ec85d397e6174e41b85d39086174e1c985d3992a174e43f85d38856174e5b685d3970e174e3e785d397aa174e5f785d39066174e42085d38722174e64985d3995a174e66285d38bb6174e41e85d3871e174e64885d39952174e66085d399be174e00085d38fd6174e65185d38c66174e65e85d28bb709d42ed47eb81b21fae01687eb804a1fae2ac87eb84ca1fae13a87eb90f61fae5c787eb888a1fae5ee87eb97ee1fae42287eb80161fae43e87eb96ca1fae5ae87eb96e21fae5c587eb8ff21fae5ec87eb97e61fae41b87eb90861fae1c987eb992a1fae65587eb998a1fae42787eb88561fae5b687eb970e1fae3e787eb97aa1fae5f787eb90661fae42087eb87221fae64987eb994e1fae66087eb99be1fae42687eb8aaa1fae68587eb90961fae66d87eb997a1fae65187eb99221fae1c787eb907a176e40085db888e176e5ff85db885a176e16085db8c761b8a139c27312c900960168025972a0092016c0d9005b00b42edcb5b0bb7176c3f5c2c112b5176e06c85db805a176e5ad85db8bb61d0e2f58b6484eb1d0c13aca4512b109963f5826592ca099613a826584ca259a443c5d9110f22f440748558ece0302416c159105b14b41db458f8b1e25c2163c2bf058f0b1c4ba40d981b2202658b880981f62c523c5c8cd005d1e162ac878592b21e163a1878597ca1e165c3878588861e165ec878597e61e16417878590821e161c8878599261e16252878599221e161c78785907a1e16371878590021e1621b892684cb09943c2c9af12a11d964ac87658c82228a3afc6750a951d2619c80e88e5f22c423e472392ba1c8e32087238a9e16da00dc8750037006c42e45678ace2572383ccad0e0f3314383ccc70e0f32cc383c97f194d05163a48145828a0cb2379c8610de70cf4379cd5d13c91b1606286c58ece1b1619586c18816130235cc88b110d02c627880b08d07149c3a4465b930225ca30ec7071425177e4ab85df87b2177e1d685df8a06259a2e9ccd90ba733542e9c4af0ba712ac51c45c989fe171e2ee83ac84ab0eb412ac2550c551566683855993ee34120b5c8b502d705ac0ff45178dd22322287c3bd0a1f256c287ca0f076d1406156885489bb22f441f44b7878212da26dc1b709b7005c0da43af87820eba269c3d9067512de25b89688973256c25cc8d509730ae425cc2b3145512de3c0896489671d7c4b444ad926e1cb2234c40708d327443a544078c56101e1d6840785f21482091c12312ad033e4aa80cf8afa033e06786be86bf15f41afc2d513e10c763bc831d8f0a0c7619a8966857b13744a942a599460a9642582a599863362127c347049f205c127c6f306f508be4b7895e8353084c49641a792ba069e61381a794160d7a047c955011f1f9c397404392ce010e3968043854a010e15e8a50802f005c021c9550087010c047c95f011f03e404741638426058e4d8895a81932574064c521019303244cb415392ba054e4b9815394ae054e2298153924a))))) (q (q (q (ReplayFast.packedGroup 6 0x26063e0898192e226064ac8981916226061fc89818806260641389818ec626063de898189ce2606431898192ca26064ab89818a42260637b898192e626064c58981893a26064c0898392861d824c0c967130314cc513497d92fa255a2acc74f0ab3071c24e446d88da15624bec3ad12fb18ac4bec2f70a4124ee093897c926f13442a2487b970e21ee32a887b940e21ee4428aa48b2b08142ca444584ae09da1d5c68f07570eac222485390360b12428c4190675182e428860a894f21ec4294445894e26ba016c02d088923264cf844481b303645b947f981b22dc2215c8c916e10e961d2842a895f12bc49b44ab895624ea222c4451301110e221898289131fe44c1446388c6122242ec8b114c105b60b6885c92ff1bdc11a446988d2255a2ffc5ff12e5131e263895282f305e44ad480985722022203c40712ad109e21389688cd719ac4ac496f956e254a48bc7c112a51e763ce8958866f0cdc4aa4887910e25620b4c169131d03c607889708fef25e44af47cf81f6245a331c1230cc515464588550859b27dc1664069809601a2383c9b312e5176e4588a4c8ba722c45344477868e11da213c863103d0e4e4b28393996a0e4e12f871c87230cac1c8c0eb0df9093e07d824e871f2d941c7c8c9071f2dc41c7c99f071f11141c7c981071f2fdc1c7cb57071f2db41c7cb8d071f1fe41c7c983071f2fcc1c7c837071f2e1c1c7c7cf071f274c1c7cbef071f20cc1c7c4a1071f0e4c1c7c96f071f0e641c7c3a5071f176c1c7c495071f0e441c7c97f071f32b41c7ccc5071f00941c7c4a3071f002c1c7c87f071f20f41c7c5d3071f0e3c213c25f084f26c4213c32b084f32a4213ca45084f001421346f3957e1faa30fccc50c3f1c1c65a4437886e274a1cbc6f3072f0e5c3fb442788ba109e1968427884e123a25cc4b90c3d21364268936905b0e4c4b745f5997a2902213c42712a114b64b4852d8f02296a0adc52d02b720b40adc3b702b517c65a785f1969a17c62f885f48827256c209c7530827104c19d48cd8a760cb2131ccad04c73314131c00104c724c4131c87104c732a4131c85d04c73304131c33b04c7337c131c26311992afe1bc8abd955e2af65588abd941e2af6294832c95771a0430344c7898e2aee292854c957304442d3446b958a11aa55bc59b156f14ac2a54a3392ae28ce3178a338e9628ca55ac33b156b269c4b34ab387b61ca2555caab12dd213e18889108c672564319c5cb101d00064278001800218ce3198cdc9427259c509cce7142523763e383ce8e5b01c439641fd92b607f60ff81fd83fa23760e688dc946718440ff4849878a259a379c46d0de71564379ccc30de7336c379ccd50de728cc379c8490de724ec379c9af0de514ce4ab85338c5614ce4e8862e8a4b14cc2924a8f894a0f12062c6d9018b03145474aad92622ab61b88868894b255c252c857094b218c252c4a50e9519264ac86498b861922555c843072527964f282a494ab0e64555444b88061752212ca33084b1f24212c93b084b112c52a413d884a1b72082c105027b04f4072435d853600c2147c967051f339c147c86705490a365a7828d82722d32141cccf05073334141c28d05070a3c141c2830249099e6738267909e099e498826790e2099e4b3826786ba099a31bc6370911284e14482a482f304640bcc82b02f31d4c0bcc41907e504b6096817884cf2174133c267067518ee509863a95532aa43c2416782ce0cea555c3a5155518d603b832a864f0c9c31a4aa995521172555c45d155718ec554c8e10f452a9e2448aa78c6e2a9e2318aa795da2a9e4b683989097212c49d4aa5874a18ea551c8c10e952a8602a83c6953f03ec54fc5ab04651b1665186c58d8a21c219bc0f9066d2a761c4874a8d8325cc360c4530d812a6e31289c6896f12dc4414a9992be2a662d586b690bb339c42ec96710bb05bc42ec28d10bb24c442e4a95892a28b2549c76707052a46126872c950f117452247178fba1c5a542c025150b1fec542c637150b1224542c0d9150b2dc4542c99f150b1114542c981150b2fdc542c845150b002c542ccad150b20ec542c399150b0e94542c42b150b2db4542c63b150b1954542c7cf150b274c542cbef150b2004542c83d150b0e3c542c9b1150b32a4542c2a5150b331c542cccf150b3334542ca45150b0a0c542c45d150b003c542c7a3150b0ea42164a6792ba299e53381fc95071174541c01b085d299e0c8832a94bf07dc2b649e590022792457cdc9115d29564d789ff90c227fe19e89fe810f07ec043c0870db11b3e08086ce94a332a4522487593a621d65ca87ce90bb0a944384565865615963b3856585fa0e0a00ac5d90ac9003e4a8800f90ba003e43a800f801e005600a8974948b11b4522ccc3148b1564520ccdf1481006e00d89508df7256c37dc6fb0659290600088a4947f0d3c51fc34b00c928e60408a39810607fa347c849135d0c5e3458317862e1a3a51ac841145b0e444bf4011802228b61ab8a3e94571f3c4e94a29871e28a665e8a299362328a509c399074926965bf89a5934a2df2507caaf141f14ec55849e5907a277e1c789b086a3135c1a843a191920e865b883a1933e0e8622283a193020e865fb83a1906a0e8622483a18c6e0e8624483a196ae0e865b683a1971a0e863fc83a193060e865f983a1905e) (ReplayFast.packedGroup 6 0xd76493849e859f27dc167c969059f1144167c0f1059f127c167c515059f024c167c92d059f0f9c166c371059b0224166c69b059b117c166c2cd059f0a7c1ae40e593ee039636380e581ca0b3e03582cf86560b3e22882cf81e20b3e24f82cf853e0b3e04982cf925a0b361ee82cd859e0b323d2c9590f4b25c43d2c1b50f4b0fe43d2c4050f4b22c43d2c0c50f4b0ce43d2c8270f4b1b343d2c9650f4b21543d2c06b0f4b1d243b0c07112f91c764b8871d818a1c7619c871d92a61c764b4871d92b21c761fc871d880a1c76458871d92961c7635b871d92ca1c76060871d92e61c7642a871d869e1c761a5871d92b21c760da871d820a1c763dc871d83121c762cf871d92b61c764d5895c8d6f252c36640e980ae2892034c06901d117b641884b0820b06d4082c0e5020b04143e145e190aa25ca2efc0c50bbf0ce42efc9590bbf1e442efc6190bbf2a343dc45a9883a16a64f9890889631f5c258459b90ee12c22cac85f11ad0a9e3fe82a789560a9e43082a79aba0a9e15383948a93254c2a4c7c70a91151e3e389648a4727dc1bd451196ae0362281c5bf0a0713ac281c51111ad133665584cd9082133641e84cd998a133651684cd93be133600084cd994e1c7222dc4510ae911664a48968818b031422cc94912d111164ad844585e217b2213cb7f084f2df4213ca0702cd104619d841187b221221f9c3470b210c061808410879f1fd44ac438592ae0e16283897c83fb25e44af41b192ae06c62e681fc818b25c4062c0c5036325740d8c1b1070b114c4b94345813a11120d8c97103630ce40d8c1b10ae9068e26081a3834612620d8c9590363254c0d8c0c5036325740d8c8b1036325c40d8c3f9036325cc0d8c1b1068b114c1a2c3eb068b10141a2c969068b1adc1a2c20b068b226c1a2c7670fdd06c607d81b18b561a72062c0c50363268c0d8c951036306c41a2c969068b255c1a2c77b068b140c1a2c427068b0f141a2c761068b215c40640c5818a0d161a2838581f60e164d5838581f2257a1a2c953068b22c41a2c959068b25c41a2c3f9068b1f041a2c827068b139c1a2c1b1068b0ce41a2c957068b1dbc4be41b192a606c606281b1949206c607c81b1818a06c64a981b192b206c64b881b192ae06c60d88345879e0d164d1834592a20d163e08345870a0d16091834583fa0d163d283458a8a0d164b78345899a0d121c2c959070b254c1c2c0c5070b255c1c2c1b1070b0f3c1c2c9a3070b25441c2c7c1070b17541c2c7a5070b15141c2c96f070b13341a241b192b206c64b881b192a606c606281b1879e06c64d181b192a206c64ab81b18f8206c607d81b18b5206c62cd81b183620e16091838583fa0e163d2834592d20d1629983458c2a0d164eb8345894a0d163ba881e836325640d8c9710363259c0d8c3cf03630d140d8c953036303140d8ca49036303ec0d8c52d036316ac0d8c3cd036306cc0d8c1bf036307840d8c5d50363027c0d8ca9f036305ec0d8c5a1036306c41c2c6e7070b15d41c2c591070b11541c2c1c9070b01fc1c2c973070b25941c2c967070b11441c2c32b070b12cc1c2c2fd07090f3e4a983cf92d20f3e4ac83cf92e20f3e4ab83cf8f820f3e41383cf90c60f3e1fc83cf91620f3e27383cf8a420f3e3de83cf92b20f3e4b383cf92ca0f3e2998a26866f046c4ab413f827e0aa2153cd5b054f0eac19e40c5818a0a9e4af82a781f20a9e4ad82a7818a0a9e3fb897283fb255c0fec98d0759065e2918806818b256c062c953018b25c4062c959018b16ac062c0c5032f065c0fec95d03fb116c0fec45903fb07f4153c111054f0464153c595054f256c153c753054f2564153c17f054f104c153c3f3054f038c153c763054f22c415341fd92b607f62ca8102832f25a40cbc959032f25c40cbc953032f03140cbc1fd032f255c0cbc117032f25440cbc123032f16ac0cbca99032f0fc40cbc6f7032f25cc0cbc967032f262c0cbc8b5032f28ec0cbc179032f046c0cbc197066d07f606281fd92a607f62d581fd92b207f63e081fd92e207f60fe83cf93460f3e2ea83cf92a20f3e04f83cf812e0f3e1e7854792ca151e4ab854792d2151e2d5854792b6151e3e085478dee151e4b985479316151e2d68547916a151e19585478fa6151e20d85478dfa151e4d3854792ce151e28185478b722a3a0fec0c503fb254c0fec95903fb25c40fec96903fb0fe40fec8b103fb1d8c0fec7c103fb209c0fec40503fb100c0fec7bd03fb25940fec86f03fb16ac0fec95b03fb1f040feca9903fb16b40fec8b503fb1d4c0feca9703fb16140fec05703fb08b40fec95b03fb151c37e40c592d203164a980c58b5603164ac80c592b603163e080c592e2031619c80c5818a07f608c81fd8bbe07f64ae81fd82fe07f62ca81fd905607f624081fd8bc207f2415c95b105716ac415c95910572574415c595105705fc415c97110570464415c405105707f43a745df92ae177e08b85df92a2177e08c85df8222177e09185df8dee177e31785df92e6177e4c585df8c2a177e25285df904e177e24085df8bbe20ae41589818f3e260620c865a818b254c062c5ab018b2564062c95b018b1f04062c971018b2604062c95d018b1e74062c17f018b1d1c062c09f018b22c4062c3f9018b1654062498192e2260619c89818aea26064a989818b56)) (q (ReplayFast.packedGroup 6 0x27e185809f92e2027e19c809f8702027e4ac809f92ae027e04f80e592b603964b980e5951a0396072810192ba04062298101820205e6202857482030ce4080c95902031d9c080c91f02030624080c11b036903964af80e58b1603964a58968813f256404fc0c5013f024c04fc30b013f25c404fc339013f0e0404fc09f01cb177c4b9409f8246027e19b880281371314226409392ae024e062809392e2024e19c809392b2024e049809b8136027e4af809f81f2027e4b4809f822e027e4a8809f8246027e08d809f8c1e027e49a809f92ce027e06f809f8586027e4a9809f93ee027e259809f92ca027e268809f93da027e4b9809f9386027e39c809f8a2a027e377809f8e0a027e1898a628137026c04fc94b12d1026e07e809b8126026e4ab809b92b2026e08b809b92a2026e091809b818a026e4b8809b8672026e1f8809b875a026e08d809b92ce026e038809b8966037a04bc95b012f08740bc409392ae024e062809392e2024e19c809392b2024e049809792a6025e04d809792be025e07c8097879a025e4d180978baa025e0d9809792d2025e4c5809792a2025e04f8097812e03960c580e581ca04064f6810192e604062ba81018dde04063c8810190aa040622a810186fe04064b2810193ee040626881018a2a040639b81018e72040638281018626265a072c95f01cb03e4072c96901cb1754072c97301cb2564072c09701cb027c072c0c501cb25c4072c33901cb1e44072c85501cb0dfc072c96501cb21b43e8409b813603964a589688137026c072c0f901cb03ec25e409b8126026e4a9809b813603964b980e592b2039604b80e5813e039606280e592e2039619c80e590aa03964b280e584d6237204dc5d50127255c049c0c5012725c4049c33901272564049c8b101271014049c3f901270404049c3430127257c049c0f901270f34049c73d012725a4049c98b01270554049c1490127055c049c17d012712d4049c86f01271074049c973012707f4049c95b01271654049c8d50127024c04dc0970137026c072c85501cb254c072c95101cb2594072c5cd01cb133c072cabb0a91024e4b9809392b2024e2028093836a024e04980e5869e03963b380e58696039624680e580d603963a480e580e20d52049c959012706d4049c9730127100c049c8b101270314049c33901270dfc049c0c101270e04049c9f701272594049c09301cb0b3c072c44f01cb122c072c95301cb03940d8c4d9036303740d8c73703630ecc0d8c33b036302240d8c1b106b3194c1acc63d06b31bfc4b3434382020d0e1a18359929625a21aac62b06ab0eb41aac5cf06ab14843c9434392b20d0e4b88343904e0d0e4378968820325cc080c959020304041a1c09b068725441a1c953068725c41a1c405068703141a1c09706870fe41a1c8b10687255c1a1c33906871e441a1c34306ab257c1aac0f906ab25a41aac85506ab0dfc1aac1fd06ab1bbc1aac5e706ab12d41aac13706ab25941aac95b06ab234c1aac96706ab21b41aac45f06ab13441aac54906ab08941aac52706ab270c1aac67506ab1c0c1aac0c906590d0e1a1835581f60d562a2835580ae0d561aa8359929625a21aac6f906ab231c0ac434392b20d0e062834382020d0e04b834392e20d0e1fc8343880a0d0e458834386720d0e42a834392ca0d0e35b8968859b1774386410182020b364b482cd81f20b3607d86ec82032d94080c71d020325cc080c959020325c4080c3f9020322c4080c969020312d4080c41d0203257c080c3cd0203262c080c0c502031cf4080c17b0203255c080c1b502033184080c40502030ce4080c1fd02031bbc080c2190203256c080cbff02032574080c8d302032354080c7a5020327b4080c101059b2594166c953059b0304166c855059b0d3c166c353059b0d64166c003059b01ac166c105059b1d24166c071059b24d4166c62b059b184c166c521059b1824166c5dd059b286c166c2fb059b2544166c967059b147c166c543059b0d0c166c759059b1df4166c771059b1af4166c977059b14ac166c59706a904064ae810192b204064b48101836a040620281018672040608082cd869e0b363b382cd820a0b3600182cd80d60b363a482cd80e20b3649a82cd8c560b3629082cd94360b3617d82cd92ce0b363bc82cd8a861d62080c95902030fe4080cdb7020312c4080cdc7020320c4080cc2702032f9c080cb9502032574080ca0b020300b4080cbf7020320d4080c843020320b4080c025020320e4080c00b02030314080c5fd0203262c080c17d020306d4080cd990203100c080c8b102030ce4080cd5902030dfc080c0c102030e04080ccb3020321fc080c95302031eb4080c2cf02030394080c0dd02032b14080cc9902031124080caa7020332ac080c7f902033314080cb8b02030004080c48902032fcc080c82f02032104080ca2d0203329c080ccc10203337c080c0930203113c080c48b02032214080cd8f02032d5c080c87102032db4080c8a50203069c514409393ee024e4b480938e9e024e24f809386ba024e28a80938126040649682cc81cb0314072c33901cb0dfc072c9f701cb0304072c95901cb062c072c96901cb1014072c40301cb0394080c32b0203000c080c06b02030634080c749020301c4080c35d02030bd4080c1010aef286c2bbc57705c9) (q (ReplayFast.packedGroup 6 0xce091803392e200ce19c803392b600ce20a80338066019e2ba80679162019e00b8067882e019e451806792ca019e060806780aa019e1a780678696019e414806780ce02fe37b80bf80de02fe2b680bf859602fe34980bf8d6e0cca037c07100df057c36340678126019e2eb806792a2019e41480679162019e4b880678672019e11080678916019e13580678196299a019c9530067024c019c9570067256c019c415006703f4019c5d700672544019c5d90067048c019c6db006725c4019c33900671154019c0270067113c019c45300671144019c6f7006712f4019c7390067177c019c8b300671fb4019c17d006700cc033c8b100cf005c033c41700cf228c033c96500cf0304033c34f00cf1214033c35700cf0d4c033c82900cf2484033c73300cf01bc033c067005d00ce07e803392e200ce25e80338e7200ce0bd8033812600ce4a880338bbe00ce228803388a600ce227803388aa00ce19c80338b2200ce037803382ea00ce1ed803382e200ce01980bf92ce02fe0ae80bf803e02fe38180bf92ca02fe06080bf869e02fe1ab80bf86a602fe41480bf8a3e00ba037c95d00df256c037c95300df1d4c037c15d00df1614037c7a900df1524037c81f00df0dfc037c37b00df0abc037c48500df0c2c037c6fd00df2484037c54b00df1514037c90700df2304037c53500df0824037c52100df101c037c97700df07cc352402992e600a6049802992e200a619c8029805201be36e806f8aea01be458806f802e01be1fb806f8ede01be451806f92ba01be24f80be8053024c014c0fd005325cc014c97100530ce4014c95b00531034014c41500531e2c014c45100531e44014c6e900532684014c749005301c4014c06f00530c1c014c02912cd1e464b8879186721e464fe879190261e46262879187ee1e462a4844c8f1725cc3c5c95b0f1710343c5c9710f171d3c3c5c5750f1712743c5c4c10f17071c51f4415843e105610984148edf22c43b7c01702091cf64b8873d87ea164239cc4bd0e7303f411c471d80ae0b12386c017114518ee562863b92a618ee400863b888e18ee600863b885a18ee3d6863b8c761b8a382c7d30df91c0e3bc8a5a8db725a436dc7030db721bc36dc94b0db71b6c382c9710e0b0ce4382c0930e0b254c382c9570e0b013c382c0fd0e0b15d4382c7df0e0b18bc382c0e50e0b1f34382c0270e0b1e7c382c1f50e0b1514382c6f70e0b0a74382c2af0e0b1fb440d470381261c0e2e589568dff133c37fc4d90dff254437fc9650dff01641e444a7805a129e31c84a79072129e00584a797ee129e41a84a79086129e41684a790fe129e3fd84a78c6e129e28884a79716129e24484a797e6129e41784a79082129e51684a7995a129e66284a78002129e5ab84a799ca129e4b384a7958a129e4a984a7994e129e66084a799be129e42684a7914a129e25386ff997a1bfe6ae86ff99461bfe43086ff93be1bfe42586ff907a1bfe66c86ff90021bfe3a286ff97de1bfe55e86ff94561bfe1cc86df970e1b7e5528b6e8db71b6c4b4404f9162013e00b804e8db7259c36dc9710db70ce436dc0930db7252c36dc86f0db7255c36dc5cb0db703f436dca750db7199436dc0710db71f4406f40bf812602fe05f86da8dbb009c36ec8c30ded1ade4ae86b78322223a0b3ca0502cd18fe4f9849c8c1f091417345df92a6177e3a685df80aa151a2c5c30b0b1713ec2a2458992a616262928589899604a22bbc9730aef103437a4549904a15264fb881e843b08744a944bf8ef21fca24fc21f093f082c20a448b8126122e2ec848b80e2122e135848b8ada122e185848b89ce14821f8c7c112a509ae049826b8bae09ae4a8826b80de09ae4b3826b80e209ae2b6826b81fa09ae13583f18ad60fc627683f190ae0fc648783f1862222e21d9c07107590d7618c84ec86b319b41acc6930c5d0d56128835592ba0d563ed83558cde0d5610883558dba0d56211835588ce1b7a1a1c82912a10b3e3e2895a84d71f54135c7f106f508762a5821d93aa0b1210dc9f3043506c63ed895c80d301a43c5417988aa1202082c641114504065228870818b12141c1409f880a15d2049c09f0127024c062c901018b0314080c0f9097d0316062810192e2040619c810192b204064ab8101812604061858101813e04064f4810192ca04064cd810192ce04063b78101920204064b4810186f604063c7810190c6040642b880c813f027c080c969020312ec07e409f818a027e049809f8616027e4b8809f8672027e4ac809f8702027e04f81018f2225ca04fc0c5013f024c04fc30b013f25c404fc339013f0dec04fc9f7013f25a404fc09f02031eac40f409f813e0406080810592b204161e6810593160416062810592e204164ab81058126041631f81058616041619c810586f604164fb81058702041640f81058aea04164b98105880a04160fe8105951a04163b38105841604164ad8105800604164ae810592a604163dd810583420416196810592ce04163b78105875a04160918105820a05e63e581798fc605e62a7817983f21622080c0c50203024c080c30b020325c4080c33902030dec080c9f7020325a4080c94b103d03964b480e59296208a04fc0c5013f024c04fc30b013f25c404fc339013f0e0404fc959013f027c072c79112e5027e062809f8126) (ReplayFast.packedGroup 6 0x1ae62cf86b98dee1ae628386b98d7e1ae634a862a8d6f01f435bc7a90d6f259435bc30911c919a64a98669804e19a64aa86698b3e19a625e866992e6187e4b8861f88a6187e53885748687255c1a1c4cf068725441a1c61f0687172c1a1c5c70687254c1a1c027068725541a1c59f068712f41a1c971068727241a1c2870687017c1a1c58b068729c41a1c0a1068715d41a1c591068707241a1c669068725741a1c973068724f41a1c32b06870d0c35bc40b0d6f113435bc1710d6f0cec35bc1810d6f25a435bc95b0d6f252c4d54669897a19a64b886698aea19a622989728cc71b84569463f866218fe192863f92e618fe3b3863f8d820caa310c8250c431ea4310c2af103d187e013861f92aa187e30f862194ea259a30fc61f0c430f04310c9650c43254c310c0270c432554310c59f0e4d187e4a9861f804e187e4aa861f8b3e187e30f862192a218862c586218e4e239230fc4cf12ad17de3ae847e8b930b142e4c5c90a89133e4a984cf804e133e4aa84cf8b3e133e51184cf89fe133e26785f7938a17de2c385f7858a172616885c88b8f045c2e3c9510b8f009c2e3c9550b8f048c2e345c985b227822e3c9570b8f13fc1d645ab9322130a29ac3d90a6b29d44b3451f8b92255a284c33512cd0d463c1835189f20d4227bc4cb09ef14d42a644bd87f225c224fc5f712b9122e3b3897288e70b644f844418b8e255a0a2c527028b14dc0a2441594121056160895a882313fc2c3440f843e18fa1e2ca05128d05a60f1816982d20cea1d7c61713590d66656861e86af0c94310434393960c061da830084e3009c4af426b824609ae483826b8df209ae301815884cb1904132c95b04cb084c207423b87f619a205ac3db016b259c037c70312d1009e4a98027804e01be4a6806f8f8201be03780b5847602d637c80b4847725a411dc971047701bc11dc0930477254c11dc027047716ac11dc7c10477152c11dca470477253411dc339047702d411dc74f0477155411dc23b04cb015c132c26504d7256c135c6f704d719bc1014265929a09964b8826592ae0996331826583fe09960ae82658266099609382658ea6099620882658012099642b84ec8477024c11dc06f047702d411dc9710477013c4ab42039162080e00b88a2816b25c405ac3390ae901be4b8806f80de02d646180b592a602d601380b5929a02d62d586f680df25a4037c26b00df0724037c97100df11cc037c23b00df256c037c26500df024c037c95300df009c037ca4700df015c037c5ab00df1f04037c54b00df2534037c20300df2094037c17100df0d5c037c22d00df08c4037c3af00df053c037c50900df1ea4037c44100df2304037c90900df255c037c96500df22f4037c41d00df1bdc037c80d00df1bf4037c5ad00df09c4037c9d100df01bc05ac0b506850d5e0e4835792b60d5e0b883578ea60d5e412835792a60d5e3e08357929a0d5e2d5835782c20d5e09183578dee0d5e25b8357843e0d5e3f6835791660d5e460835792120d5e483835785b60d5e09e8357917a2a8a101c05704070724101c455040707ac101c94d0407255c101c6f704071fb4101c8b3040709c4101c12304070574101c75304070f6c101c96704071dec101c3c504070c1c101c8570407080c1abc62506af13dc1abc4ed06af25dc1abc7410d7109c6459827192ae09c60f58271929a09c63178271875a09c6101827193de09c63ba8271903e09c6431827190ae09c6290880a84d708ec135c95b04d725c4135c09304d7254c135c02704d7291c135c05704d71f04135c94d04d716ac135c33904d72674135c59304d7005c135c6f904d71bdc135c8a304d7198c135c8b504d716b4135c15d04d71d4c135c3f504d71004135c76304d71f4c46f426592a6099601382658b5609964a684bc847725a411dc0930477254c11dc0270477291c11dc4d5047716ac11dc7c10477152c11dc1eb0477253411dc9710477255c11dc6f70477172c11dc8b3047727bc11dc775104508860c689b481fb0fd407ec01701fb22c407ec44f01fb114c07ec75301fb257407ec40f114502fe106866c804f009c05fc969129500a65528264804f024c013c971004f254c013c0bf004f255c013c1ff004f0ce4013c029004f03f4013c575004f009c110c95d0443114c4b940278126009e4b8802783fe009e2ba8027804e088637b82218c5e08861ac82218736088634982218c2a088645e82218fb208861a082218f36088646082218f9a259a014c093005325c4014c953005302fc014c957005307fc014c339005315d4014c969005300a4110c95d0443114c4b94029812600a64b8802983fe00a619c80298aea00a601380298dee00a62d680298c5e00a61d6802981fa00a634980298fb200a64b980298052088636b8221931a25420ffc8b103ff005c40741f392ca07ce18181f3858607ce11d8270817f00cc4b4406792ce019e47d81448067252c019c9730067255c019c0930067175c019c95100671764019c123006725c4019c3390067254c019c0fd006700a4019c03300cf1b74033c57500cf22c4033c01700cf1dbc033c41700cf24e4033c8a300cf2574033c96500cf191c033c49f00cf0304033c05500cf07fc033c34f00cf0d2c033c61100cf20a4033c06f0ad900ce4ab8033812600ce4a9803381fa00ce2eb803392a2)))) (q (q (ReplayFast.packedGroup 6 0x89c014c96900531abc014cc2700533004014cb950053256c014c2c10053055c014cb65005310ac014c8c90053255c014c95d0053282c014cb8b00531224014cbf9005320d4014c843005320b4014c639005320e4014c00b00531164014c0f900532bac014c955005325b4014c7fb005318dc014cb5700532db4014cb87005328ac014cbf5005320bc014c841005328b4014ccad005320ec014c14f005329ac014c171005324f4014c0f7005303ec014c97100530cd4014c4b1005317dc014cdc7005317f4014cd5900533664014c17d005305ec014c1470053339c014c2130053261c014c95100530404014c3b700530274014c33b005324c4014cdb700532594014ccb3005305dc014c419005320c4014c21d0053063c014c1d3005321c4014c35300530d9c014c0ab005302cc014c00f0053092c014c867005311ac014c2e7005104064a8810198020406215810191920406505810197160406244810197f2040641a81019086040641681018c72040641c8101801604063fd81018c6e04065ab810196da04065c38101945604065fa8101905e04064208101945a04066568101907604061ac8101896204066e3810192b60406109810186e2040600d810188d6040655281018dc60406216810197e204064008101907a04064ef8101995204061d0810197ca04061328101910e04063d181019b6e0406434810188ba040608088308743256c1d0c1810743038c3bb422792b6089e36b822792be089e109823683ef25540fbc32d03ef1f844ec4015802a07de4ad81f78dae07de4af81f7842607de0fb8227844e08d2132c95904cb23e4132c2651145089e4b8822792ae089e4b48227829e089e07d822781f2089e4aa822792a6089e2838227844e0e8612a83a18c3e0e861d683a194e20e864ae83a18bb20e862c883a18aea0e8646c83a186820e860b883a1889e138a113c955044f141c113c93d044f25c4113c959044f1754113c747044f2574113c0cf044f29c4113c387044f15d4113c629044f113c113c951044f027409b41f792b607de36b81f792be07de1098236802b256c00ac6d7002b257c00ac213002b25a400ac949002b371c00acd59002b12c400ac01503ef0f040fbcdb703ef20c40fbc23703ef0f040fbc95b03ef257c0fbc21303ef31840fbc2c103ef30040fbc14f03ef055c0fbc17b03ef05f40fbcb6503ef08d40fbc0fb03ef03e40fbc0f703ef07dc113c957044f2554113c507044f2b14113c953044f2bac113c969044f2e54113c5fd044f3664113c371044f261c113c56d044f187c113c3ad044f1afc113c57d044f0ebc113c95d044f1764113c557044f157c113c553044f1fa4113c543044f1724113cb7d044f25b4113c869044f1484113cabd044f0a44113c7b3044f21c4113c65f044f152c113cbe5044f07ac113c3a1044f32d4113c35114b900564ad80158dae00564b4801592be00561098015904a00564b280158ef2005611b8015829e005628a8015846a005607d80159422005607c8015802a07de2d38958802b255c00ac955002b254c00ac351002b141c00ac01503ef15b40fbc21d03ef15140fbc80d03ef1afc0fbc1f7044f07ac113c22711311b5e4a5896888cb22fc23246c7831606ca360c32b0d8318a40c6458d8b7216364ab858d89d616320c6c18d13091ae64b886b9880a1ae6198850a81d3009c074c0e912a9039607286b9855e1ec2285c50b12e11ade4b886b7918615d2122c2450d6f0c0c173466992a619a6279866994f228821e2c3af0789171e36e89528b0316044aa45b5889216d631b85b58ff216d65c585b5891216d65f985b5905e16d642085b5945a16d65ab85b596da16d65c385b5945616d65f785b5900216d641e85b593be16d665485b5805a16d65fb85b5906a16d642185b5905a16d601285b5908a16d600585b5995a16d641d85b586b216d600085b5872616d652285b5942e29521ddc3bb10310ac64ab810792a6041e013810792aa041e2cf8107820e0ac615885b58b6a171e4b485c786a2171e37b85c7843a171e2e38669899619a62a287c68b8f01f42e3c2a10b8f25a42e3c9ef0b8f1dcc52d45b5804e16d64aa85b592ca16d618485b5878216d647483ac8b03153c2c041078cd2041e4ae810792a6041e013810792aa041e2cf8107897a041e08385b592a216d627f85b5923a16d62c385b58b9216d626885b592ca16d618485b5878216d622685b593e616d64fd86f6820f041c158c9691295086e4b2821b92d2086e52e821b8c4a086e4eb821b92fa086e290821b8ee6086e17d821b8a2a086e158873e820f19a4083c95d020f0d0c083c5c7020f254c083c027020f2554083c59f020f12f4083c6f7020f26ac083c21f020f27cc083c973020f1adc083c6b9020f1134083c2ff020f0c2c083c309020f1514083c965020f015c083c159020f25a4083c8c7020f21b4083c5d5020f0264083c769020f145c083c81f020f14b4083c21b020f041c2dac9f70b691ae64b986b98a1e1ae60e786b98ed2175235bc6690d6f257435bc5c30d6f176435bc4bd0d6f254c35bc0270d6f255435bc59f0d6f171c35bc9690d6f1bdc35bc9730d6f26ac35bc95b0d6f27cc35bc21f0d6f1ae435bc9670d6f0ff435bc6b70d831a6c360c4970d831da4360c7670d83060c0db46b9804e1ae64aa86b992a6) (q (ReplayFast.packedGroup 6 0x17d665185f5998a17d22d3ccc30b4f33042d3ca6f194516664aa85998b0616663f281f689ef00544b944d38dea1e7a22dc34708b711542ba43af88b625c21d0c3db09a5005600a83a1929625a2132c75302b9005600a8968815f141c3ac401592b6005600a80af929202be4af80af842602be4ab80af846a02be56280af92a602be5ca80af81f602be6cc80af927a02be2fe80af896202be6ac80af9b8e02be4b880af93da02be1d780af95d602be4aa80af98c202be16080af980202be057826592b209965f382658236099601282658baa09963a3826583660996538826592ba099661382658302099602f82658aea09962c88265941609964b68265907209962278265805a09963fd8265801609965fb82658c6e099641a82658a2209965ab8265908609965c58265905a0996244826597e609964178265908209965168265995a09961ac8265907609961d0826584ca13de1ed84f792ce13de28384f78b7213de1d684f784aa13de06784f790d213de1a084f7870e13de50784f78e3e13de31484f7865613de1cc84f7994e13de4a884f7819a13de55284f78b9a13de5b784f796ca13de0d384f78dc613de4ef84f7885a13de3d184f788ba13de52284f790e213de41884f7946236da132c95704cb256c132c33b04cb0e24132c41904cb1484132c6fd04cb14cc132c95104cb18a4132c76904c90e864ad83a1800e0e8628f83a186760e864a883a188320e8631483a18ed20e8637e8265892e0996075826587ce09960148382815f256c057c95f015f084c057c957015f08d4057c0fb015f24f4057c971015f0ebc057c955015f261c057ca71015f2544057c575015f113c057c0af04cb001c132c5d904cb22f4132c88704cb1d4c132c66d04cb0cdc132c3a104cb214449040af92b602be00a80af92e202be4af80af842602be11b80af92ae02be11a80af81f602be1d780af92aa02be53880af8aea02be22780af930e02be4a880af8bbe02be2c880af8c3e02be4ae80af9b3202be49e80af93da02be0578265866e099613284f787b613de4b384f78a0e13de2dc84f7819e13de1d684f784aa13de1a084f7870e13de17484f791a213de32f84f78c5213de48584f7836e13de20684e38306026a132c95704cb256c132c75304cb0e84132c15d04cb0cec132c5cb153902be4ad80af92be02be10980af875e02be4aa80af930e02be4a880af8bbe02be4ae80af972a02be4ab80af82fa02be0bd80af929202be2fe80af896202be6ac80af9b8e02be4b880af98c202be27180af8a0e02be4b380af87b602be3a980af84ca02be6db80af906202be05784f7883213de1f084f782ba13de2e584f78c6613de39384f7885213de47b84f783e613de3e9865689c7309c271cc0109c72e54271c95709c72574271ca0b09c700b4271c95b09c70b04271caeb09c72554271c96d09c71fec271c63709c71444271cb8b09c71224271cbf909c720d4271c84309c720b4271c63909c720e4271c00b09c72f94271cbf309c720bc271c84109c728b4271ccad09c720ec271c95309c71924271c86909c72d5c271c98709c72544271c5df09c712c4271c94909c73564271c97109c709d4271c3ad09c718ac271c57d09c7161c271cb6509c7048c271c60909c71484271c2e109c71724271c55309c71a64271cb6d09c70574271c8a309c7069c271c75309c723e4271ca5309c723dc271c8bf09c7277c271c3db09c721c4271c54b09c7153c271c96709c73394271c52509c71c7c271c2a509c71664271c4a709c7135c65a44bb92ae12ee4ac84bb92aa12ee2eb84bb89fe12ee21484bb8c6212ee34c85868167175c21440af984e02be60080af97ca02be4ae80af941602be01680af97ee02be41a80af908602be41680af804a02be41c80af801602be4ad80af858202be57580af92aa02be4b680af8ff602be31b80af8a2202be5c580af891202be5f980af905e02be42080af945a02be65680af907602be1ac80af96ae02be4a980af958a02be32480af910e02be43480af90e202be25d80af96ca02be5b680af834e02be4ef80af995202be52280af88ba02be3d180af885a02be37180af954a02be1cc80af955e02be55880af941e02be3f580af815e02ce05984e38a52138e1bc84e3851e138e2a784e38a0e138e2a1857e8977256425dc1490977172c25dc9210851115e1a58456875f25a41d7c4bb0469089e03b81d6820313dc4a9401592b6005636b801592be00561098015802a08d2014c9f70a29005636b801598c200564af8015802a00a64b38029844e00a63578029984e00a66008029972a00a64ad8029858200a60ab802996ca00a62158029919200a64ab802992ba00a65058029971600a6244802997f200a641a8029908600a641680298c7200a641c8029801600a6258802988b200a62fb80299b8e00a62fe80299ab200a66cc8029829e00a607c802994d600a64aa802995d600a60b8802992da00a63fd80298c6e00a65ab802996da00a65c38029945600a65fa8029905e00a64208029945a00a6656802986b200a641d8029800200a6014810192b204065f38101836604060d38101830204064ef8101876e040604e8101867604064988101995204066db8101996604060ca810199820406418810199321b12014c6d700533184014c95f00530054014c9670053) (ReplayFast.packedGroup 6 0x4e62ec813992a204e602b813982ba04e64b981398dae04e62a58139883a04e6013813992a604e64b88139881a04e64ad813989ca04e629b81398e3e04e64b381398d5e04e64ae8139859e04e60e88138864f009c193c955064f25a4193c971064f255c193c22d064f08c4193c3bb064f0c9c254c6c109530ac4254c959090b25a4242c94b090b0b2c38c4327804e0c9e4aa832792d20c9e4b8832792ae0c9e0918327929e0c9e4538327903e0c9e3c4832794da0c9e412832785ee0c9e1508327901a0c9e283832792ce0c9e36a83278b960c9e2e1832789da0c9e34d832780120c9e4b98327864e121626f84858406121624284a98dea12a647884a988a612a607e8756890b25cc242c6d7090b1024242c9f3090b1214254c4a90e3b0d5438ec71d02b9137e26f844c8dab256436ac4bd0dab113436ac97309bf27cc26fc6af12b90eee01383bb92aa0eee36b83bb92e20eee09183bb93ee0eee18e83bb92ca0eee36083bb93d60eee26f83bb8ef60eee45383bb92b20eee4e483bb92ce0eee25e83bb92e60eee35783bb92ba0eee4d583bb93e60eee4ad83bb889a0eee44483bb83020eea360c9530d8302c41bd44ef94da2032254c97109532574254ca3909531abc254c3f506750c9e4b9832789320c9e471832788a627d2191c2af14e50b2e4ab82cb89660b2e27782ca861f0c8c3c54301860212a2070c30b135100ce1098033841600ca035ccdb075500e60388039836e00e603b803980d600e601c80e189fe0382019c033061f03e4187409181220d02019c033064f0c9c31743399292207a193c95b064f024c193c033064f2574193c641064f1f64193c3270673257419cc9570673148419cc027067325a419cc857067325c419cc0930673005c19cc95d067308d419cc7c506731e7c19cc5150673252419cc9f706730ce4360c9730d8328041bf432792b60c9e019832792ba0c9e0498327917a0c9e320866c817f02fc3ec40338daa00ce360803283d3256c0f4c95d03d319040f4c1e9064f1f14276403392ba00ce4b48033804e00ce4b8803380660c9e4f6832792e60c9e19c832781260c9e4ad832792e20c9e19387cd8c821f3611a87cd92ae1f362ec87cd84061f364b887cd81261f364ad87cd8c821f362ba87cd8a2a1f363e282f48dab1b0436ac0330dab29b436ac95b0dab257436ac3270dab024c36ac0330dab190436ac9570dab13b436ac1e90f111b0607c830e82572d34095c12b169d1ac617586b185e21052274cca90b4d0c9e3588a6480ff1804506406992a201a61938069867201a65468069905201a2019c271006725c4019c0f900670ce4019c95b00672574019c969006727dc019c093006701fc019c96700671dec019c03309d325cc04ac37f012b190404ac235012b123404ac2030ae901fe4b4807f92b601fe4ae807f812a01fe4f5807f804e01fe11a807f931601fe049807f846601fe0bd807f93ee01fe274807f8c8201fe101807f8daa01fe2ba807f87b201fe22a807e812b0254360c95d0d83256c360c0930d831904360c9570d83254c360c2030d831b043e6c2350f9b278c4d546c193161b062ec86c192ba1b064ad86c18c821b063cf86c18f8a1b0627686c18632265a26fc5d709bf254426fc3c11541118e3608958818f0ad4063442392a2108e4b2842380aa137a0c9c95b032725740c9c19308450e3e231838e84cf0d6413347cb94ba25a2135c8b104d51cfe36089588d871cfc4ac43518b3a0d4222bc45712e512fe25f8968888b0bac22245db856620222e4c5710b9111a645889b6879b0c2c52143338616176a187c02712bd031e15c80c684a70c541294095804e02564af809581f20252186c72902b902561878095804e02564b48095879a0256049809593ce02564b2809585ee02564fb809592b602564ae80958c8202564518095846a02561868095931602564ab809588d202564cb809592a202562e98095812a0cce4b9833392ce0cce3bd8332879b25741e6c95b079b024c1e6c641079b08d41e6c30d079b262c1e6c957079b25f41e6c4ed079b01c41e6c0ef079b25141e6c33912e10c3e4b4830f93ce0c3e4b2830f804e0c3e4af830f81f20c3e049830f92ba0c3e1e6830f861a0c3e049830f92ba0c3e4ab830f92fa0c3e2eb830f944e0c3e4b3830f93f225c2186c30f061b0c3436147c5862a258a3a1c7f90e871d0c28847c3937e1f0e0ac87c3810a0272173c2e707051e961fe87668f3713fc3cdc11712a11e5e4b2879792ce1e5e11f879791ca1e5e256809c84bb203c12ec25d114511863b384618656118623087ee818f031c3cbc65712a9118e22484638c6e118e23187978f2e2bb236fc82f0dbf20cc36fcc010dbf2fbc36fc5eb0dbf1b7c51547978cae0e623c9c9590f2725743c9c1870f270534360479183121d9a173c2e70ecd1e2e3cb832a8eef0b6c1af476d92be1db6109823689572abc255c8cf15610eae3fe83ab89560eae1d589fe8ec703ec4e240ef81de16da3aec8b10ebb12f4330463592e218d62c88635836e18d619f86348e5b161c396c6bf0e591d2635c895c8e83015c3a0c8250e8318140ac473f82221cfe0c081b48e7327c4162471f92aa1c7e2838a768db7021401a46d792a61b5e013876c8cc7198c56a46c597ce1b1600b8be48caf2b5432bc92b15a517d643885f59956))) (q (ReplayFast.packedGroup 6 0x7632c801d883a00762ba801d8d5e0076471801d918600764ae801d8d4a0076052801d8dfa00762af801d803a0d32049ca6d029901a64ab80698b9601a62ec80698bae01a64b88069824601a6049806980d2037e0dc895280d301c4034c95100d325a4034c94b00d3255c034c81f00d321b4034c97300d32594034c05500d3037c034c48500d326e4034c06912a9037e03880df92a2037e06f82078f32081e28382078ba20ec20dcc625037301c40dcc5d7037325a40dcc94b037325c40dcc123037327dc0dcc20703730dec0dcc0df03730c2c0dcc4f30373141c0dcc59f037323040dcc74d0373259c0dcc6f7037313b40dcc009037306e4107c8a9041f0c64107c907041f25cc107c8b1041f1964107c8bf041f15d4107c6af041f1fb4107c95d041f1a94107c323041f157c107c5250a9506e628381b992ce06e603881b992a206e64b481b98f3e06e63d481b980fa06e62c281b992ca06e624d80b1847e2aca049c9690127252c049c957012718ac049c307012727dc049c3cb01270dec049c30b01272304049c9530127009c049c6d701271d44049c52101271434049c9550127293c049c6f7012701f4049c95d0127161c049c54b01271514049c965012708a4049c2e10127083c049c209012707ac049c3030127108c049c2a301271384049c3610ad102064ab808192e20206058895280df0194037c97100df08b4037c23100df01bc040c0930103255c040c9550103254c040c59f14e101be4b4806f929601be040806f80de06e617781b985da06e617c81b985ee06e62bd81b9903e06e6185852280df024c037c95500df25a4037c94b00df25c4037c95700df048c037c1b900df259c037c50700df01bc167c965059f0304167c2cf064f0dec193c56b064f13bc3c742cf8c560b3e4b482cf92960b3e4ab82cf86160b3e18182cf91820b3e4a982cf8c220b3e29082cf92ba0b3e0e882cf8eaa122a0dcc9690373252c0dcc9710373048c0dcc4b303730f2c0dcc37f03730dec0dcc30b037323040dcc1b9059f2594167c715059f21b4167c8b1059f06ac167c1b3059f15d4167c0cd059f017c46541b992d206e64a581b9896606e61bd81b9861606e61bf81b9879606e64ac81b9824606e64a981b9934e06e618181b981d206e616781b992a206e2167c093059f2554167c59f059f255c167c4ff059f14cc167c3c5059f1484167c587059f2574167c2a3059f07ec0e8c6dd020506e64b481b9929606e625981b992ae06e609181b9847e06e60e881b993a206e20e8c96903a3255c0e8c25503a318ac0e8c80d03a30d040e8c3c503a314840e8c79f03a31ea40e8c07d03a300240e8c79303a316140e8c3d704ed06e611f81b980e206e61d8848a829b25a40a6c957029b048c0a6c81f029b1e240a6c825029b21b40a6c585029b20340a6c071029b27440a64081812602064aa808192d202064a5808192ae020604081b993ee06e640f81b98f1206e653681b985ee06e640681b98a0e06e62598966810325a4040c94b010314b4040c9650103024c040c95501032564040c9710103255c040c123010302040dcc81f03731e240dcca6d037320940dcc2f7037320340dcc071037327440dcc507037325440dcc967037301540dcc23f0373269c0dcc585029b12b4394408192d202064a580818a5a02064b28081812602064aa80818b4a02064ac808192e202064ab8081824602063bd808192ce02064d38081810205364a8814d89fe053628f814d8a6605361e2814d92e605360a681b9918a06e629081b98f5e23020a6c971029b25640a6c9a7029b252c0a6c95d029b295c0a6c187029b1abc0a6c453029b06740a6c8b1029b1d3c0a6ca1d029b06ac0a6c4b5029b0f640a6c0e9029b273c0a6c33b029b06e42c24081922e02064b480818ef602064b3808192960206296808192ca020611f808180aa02064b8808192b202064d38081812602064aa80818b4a0206091808192e602060e88081904a02062c28081878e020613b8081922a02060e08081859e02064588081880a02061e68081877602063a98081867602064ad80818e7e02060418081810205364d5814c859f2564167c5d5059f0ebc31441d192d207464a581d18a5a07464b281d192e207464ac81d18ef607464b381d1934e07463c381d18eea074604981d192aa074645381d18b4a07463cf81d1904e074648481d18542074635781d18d6e074623f81d1883a07464a981d18a9607462a281d192ba074637e81d183d6074616d81d18a52074635e859882730c44487406592e201964ab8065824601961168065804e019636b806592aa019619380658616019609c806583a201962e580658a8a019602b8065859e01961fa80658406019621d806582ba019617f806594e2019622b80658776019603284318ede10c63238152877725cc1ddc9710777113c2ac42cf91120b3e4b982cf8dae0b3e18582cf92a60b3e2a582cf8a8a0b3e0f582cf804e0b3e4aa82cf92d20b3e4b882cf860a0b3e18482cf927a0b3e53882cf8c3e0b3e4b282cf8aea0b3e2c882cf92ba0b3e1a882cf859e0eee00a83bb8a560eee10d889c859f1b5c167c5c7059f256c167c7d3059f02d437e41d18562256209cc13903a30ac44ac41398dae04e618581398a8a04e621a8139886204e64ab8139824604e62e581398bae) (q (ReplayFast.packedGroup 6 0x19340d8401f8c52007e195801f84420cea00ec01d003f25c400fc01f004713c4332401f8462007e116801f803a007e00f8023804600ae458802b92d200ae4a5802b92e200ae4a9802b804e00ae4aa802b94ea00ae4b3802b834200ae015806581020196436806590ae01964b28065901e0196032806f88de01ba040c8b10103209c407406f916201be1d6806f896601be24d806f86f601be4b2806f90da0382015c8b10057252c015c2310057146c015c2c9005703841bd402392d2008e4a5802392e2008e1d6802389e2008e2c880238aea008e0e48023804600ae53a802b89fe00ae27c802b92ce00ae4a8802b896600ae1ed802b879600ae1bf802b86f600ae086802b861600ae4a9802b8dae00ae36e802b92fe00ae4ad802b8fda00ae459802b8ea600ae015806992b201a6314896a80571b5c015c3ad005718bc015c1f5005725a4015c94b00571d34015c5450057152c015c1eb005725dc015c62100570394015c15d0057045c015c7d9005709f4015c69306a9008e0138954803f25c400fc01d003f007c011c023005700ac034c02f00d3259c034ca7500d3009c4aa402b804600ae4b4802b929e00ae00e802b845a00ae458802b805601a653a806992ce01a60ff806992b201a625e80698f7a01a64b28069943a01a64588069904e01a6273806990c601961d68065926a019651980658236019627f8065833a09a2015c02712a9008e00e802392d2008e4a78023903e008e536802390c6008e3a5880a803f25a400fc781003f259400fc77b003f259c00fc94f003f25c400fc01d003f08b400fc231003f009c00fc955003f169400fc8a7003f007c011c9590047269c011c02300572544015c0550057045c015c917005700ac032c02f00cb209c032c86300cb215c032c3ad00cb28cc032c19d02bd00be354897080572564015c1170057230c015c5ad005722d4015c1030057256c015c95d00571d4c015c585005706ac015c5a900570284382402392aa008e27f83ac803f007400fc027003f255400fc3ad003f13fc00fc951003f25a400fc94f003f007400fc027003f255400fc231003f0eb400fc4ff003f01c400fc8a7003f1e0400fc965003f1dec00fc967003f27dc00fc971003f08b400fc23f003f015400fc01f004714d4011c62f00470f6c011c9c1004700ac011c15f00470ec4011c0a500470c6c011c8a9004707fc011c5750047230c011c5ad0047256c011c7530047008c017c41d005f00bc032c27700cb16bc032c3c100cb0c2c484402f92d200be3c0802f92ca00be02a802f81e600be0dd802f8c5200be195802f867600be443802f819a00be1b8802f878e00be4a9802f868200be1e0802f8f822302011c8c30047067c011402b92ca00ae02a802b92e200ae08b802b828200ae0a7802b87c200ae13b802b837600ae0d7802b893a008e461802392421f6200fc781003f259400fc055003f1dec00fc967003f08fc00fc4ff003f01c400fc8a7003f169400fc9f7003f25c400fc627003f042400fc33f003f07fc00fc47d003f230c00fc8b5003f008c00fc02b003f050400fc1a5003f053c00fc3e1003f007c490402b92b600ae4b2802b80aa00ae11f802b876200ae01a802b847a00ae195802b8ea600ae48a802b81c600ae044809c8047256c011c96500470154011c23f004713fc011c07100472874011c285004700bc011c7d30047053c011c3e100471bf400fc1bb04ed0076116801d84620076091801d92ae00764b8801d80ca00764b4801d92960076037801d8b9600762eb801d92a200760be801d82f60076040801d80d20076296801d92ca007600e801f860e007e3bd801f92ce007e36b801f847e007e37b801f803e008e011802b943a2302011c9690047252c011c307004727dc011c62b0047255c011c5d700472544011c96500470154011c5d90047048c011c751004713b4011c52100471e7c011c7a900470024011c585004709dc011c75300470704011c95b00470cec011c8c31471007e4a8801f92ca007e3bd801f92ce007e11f801f93ee007e02a801f9296007e4b8801f877e007e1ed801f8486007e2aa801f9542007e0ae801f922a007e13b801f8b26007e155801f8056007e461801f8b5a007e1e6801f8a2e007e011801f8146007e4ba801f92b6007e195801f8ca6007e0538226803b255c00ec5cb003b175c00ec951003b25a400ec94b003b01a400ec52d003b259400ec055003b25c400ec123003b01c400ec093003b229c00ec507003b007400fc967003f27dc00fc549003f08fc00fca6d003f057400fc3b1003f00d400fc4ed003f25cc00fc01f010b0214056c009015b037c056c3db015b04bc056c555015b1704056c043015b080c056c8c3015b114c056c95b015b2574056c401015b0cac056c41b015b02b444b40df8ea6037e19d80df92b6037e46181bc8127009c4aa401d92ae0076312801d80e200762eb801d92a200764b4801d92960076034801d8a5a00764b2801d80aa00762e1801d8bb200764b8801d824600762d2801d914e0076283801d92ce00760d6801d847e00761ec801d87b60076154801d806a007601d801d81260076052801d87e20072052c969014b1e7c052c7a9014b1ca42c2401d9296007634d801d91520076483801d8ba600764b9801d92e20076091801d920e0076484801d9162) (ReplayFast.packedGroup 6 0x1bc4ab407f81f201fe03f80ad8b3e02b637b80ad879a02b64c380ad92a202b62ef80ad81f202b631780ad94ea02b64b380ad92ae02b60ff80ad815a03ce3ec80f3823603ce01780f382c203ce45a80f3918603ce4ad80f38ea603ce1ed8a6a815b1a4c056c95d015b1abc4b9407f81f201fe027807f92d201fe2cf807f8dee01fe4ab807f80fe02b645e80ad94ea02b64b380ad83fe02b601780ad8fda02b645980ad81f202b64b480ad90de02b62cf80ad87fe02b631780ad8f3e02b607282d880ff009c03fc0f900ff21bc03fc98b00ff167c03fc72100ff21e403fc90700ff243c03fc66d00ff03cc03fc30b00ff19c403fc21500ff248403fc14b11d1013e027807f824601fe03f80ad815a1f6203fc0f900ff013c03fc12300ff29d403fc96700ff154403fc59f00ff1bdc03fc98b00ff008c03fc98700ff18bc03fc95100ff1a4c03fc11d00ff044c03fc07f01fb104c07ec8c3005d01fe0b5895c809f03e4027c957009f167c027c6f7009f262c027c3cd009f0fc4027c1ff009f1d74027c04f00ff01fc07ec5d901fb254407eca8901fb259407ec09501fb19bc07ec95b01fb12f407ec8b101fb097407ec96901fb01f407ec2a101fb1a6c07ec97301fb0d5407ec0fd081d0ffe07c83ff804e0ffe4ab83ff89e60ffe52f858687e3255c1f8c3ff07e30fc44ae43ff81f20ffe01383ff8b3e0ffe37b83ff879a0ffe35a83ff8d660ffe4f983ff87ae0ffe2a283ff8a960ffe3a083ff83d60ffe40f83ff8f3e0ffe10483ff855e0ffe35e83ff8d76161a1f8c97307e303e41f8c95707e3167c30f43d786160f5e22683d78782151a1e6c0f9079b00742d142d98ca20b6640d860685a3009c168c2c505a30b64168c9f105a30b442be43cb804e11ca1e3c027078f015c1e3c953078f1eec1e3c7b30e7109c60138aea81f3255401340ab885602ae46480ab971602ae24480ab97f202ae5fa80ab906e02ae42180ab905a02ae31c80ab908a02ae00580ab90fa02ae5f780ab906602ae31d84cc804f009c4b94033815629f2013c271004f009c019c0f900650d864b28361996a0d8612f842486af22b44b4432f81ce125a193c20501010c8e4ab83238b860e6a18ac74b062b22f4336430f8fa6077201bc23f006d0c061ec848085ef190445142f3972a122216bc5291199065e4c58196859f2564167c747059f26441e742c988222552153c41d054f1034484429d92be0a761058236851f1224147c443051f2e5c147ca0b170d090e6cc824392d2090e17982438e36090e43485f4847308b4196423192ca08c61848231878223a2116c98912b108a616182298f2a08a6197830e844f0c044b2421986ae25c2107c363098101ae236806a81d303a40ac419b82b2066e0cd8160840f2db4103cb6f040f2d94103c5eb1549080644b82018c820ffa02dc02300b507d628a81f590ca1d2a0e0c66712b106e649e84c48363255c0d8c5bf073506be2fe81af9ab20a9a0d6c56f128101fe091807f843a01fe162807f80fe25920d2c953034b25640d2c8a3034b1c5c2a5419f883a067e20684b482bf100c0d9414d82f6053610b8236825f0d64097c967025f219c097ccdd025f2134097c399025f2a94097c6e3025f10b4097cbf1025f2004097c83d025f277c097cca9025f0a3c097c871025f1e14097ca83126104362a2810d8d060b12084c219021303dc04041038c821b1a040c081047103ce16b89068177254c05dc7bf0175037e3a980df92b6037e10f80df9186037e51c80de80ff015c03f40ad804e02b64aa80ad8236255a052c95f014b1b5c052c6ed12d10256458870c805700ac04ac4cb012b0254052c0a5015b0074056c0ad01e7135c079c0f302072574081c9730207113c081c1030213255c084c5d902132574084c455021325a4084c0a502131f1c084c81f02131e7c084c77302130424086c751021b13b4086c521021b13cc086c88d021b25dc086c6bd021b165c086c6a7021b09442a5410992ba042622a81098622042644a8109862a042648981098d7a04260d481098cb204262b381098d4a0426312858682071f1c081c02b0207255c081c09502070294081c97302070384081c96702070cd4081c9690207132c081c4d7020707fc081c5910207207c081c79f020718bc081c3ad020702d4081c77302071c94081c29d0207275c081c59702071374081caa30207152c081c52f020729e4081c55d0bf103ce2298972815b0294056c0f9015b00cc4b9409592aa0256138809581f2025600e8095806625ca015c09500570384015c967005725a4015c97100571f1c015c81f005714b4015c08500570cd4015c31d005700ac05640e18e0625a2056c095015b0294056c01d015b1f1c056c085015b25a4056c235015b15d4056c7d1015b0dfc056c48d12e502962d180a584e2255204ac095014b257c052c94b12d102564ab809588b202564b880958f8e025600e8095810a02564b4809592e60256377809592ba02560528095815a02564c58095842602564ad80958c82025605f809583d2025628a809593ee02563bc80958a120252056c7c7015b021411a40a7883a115a019c033046902963e3854481271eac2ba408581f61512040c01d046901be1a382008073026401c406592aa019635e80658d7e01962bf80658b2e13d200ec01d12ad00ae45880e08047)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ea253c271094d0cde19b80f88a4709c443d4385870a03e2286c27115490e9613883a48a1309c431b438f84e20e3a283c271150913fe39180f8850b0a1407c408f804e023a1afc02706bd033e01380ce89f3009c52544f594f203e2279c0271331035606a80f889df009c4c944e5940603e226fca1701f1135e01388c489ab009c4ec44cf804e15f2266c96d01f1046e08d80f8898b1b8407c44bd930e03e2254c027125d126e013891c891f179407c448b91d203e2242c7b501f1047e138811e871b09c41c6448384e2123a1d4c27107510e8e13883a2890309c4241442f84e210ba10ac027042911f640280f888e7126c07c44438a9e03e2151c2a301f110ee01386be886f009c2f144358d7a03e2218c6bb01f1109601385bc882713e407c441189e603e2207c7e901f10ffe013858287e3150c07c43cd804e15fa1e3c7e301f10d5628380f886871f9407c431f8fc203e216cc7e701f10ac627f80f88543167407c426b8b2e03e212ec5a101f1087e2bc80f8841f167c07c4073804e01ca0f2c56101f107462ad80f88337154c07c418d8ade03e20b8c56301f105ae2b980f8829715c407c413d8abe03e209cc55701f104760138586821b009c2be40fd92a603f63c682c481d31b1c4ac40e592a6039626c810c815f03e4057c0af12cd02b607c80ad92ae02b628383ac80ff28ac03fc43700ff2e5c03fca0b0dc5013e07c804f8b46013e027807f80fe02b64ac80ad868602b607c80ad804e02b603f80ad809e02b64ac80ad8b3e02b64b480ad8dee02b610f80ad815a039604080e592e203964ab80e5899e03964a880e581ca03a620180e9880a03a643780e9916203a639080e98f8e03a64b280e98f7603a63d980e98f8203a618580e98c3603a640f80e993ee03a64b980e988ae03a607980e9870603a62b280e981d203f63b480fd800603f60c680fd8a8603f619680fd8cb603f64b380fd85c203f623780fd847e1cb2079c471041d03a601380e981f203a603f80e992d203a607280e9916203a639080e9809e03a605680e98b3e03a637b80e992e203a610f80e990de03a648780e98c3603a622b80e992e603a640f80e993ee03a618880e9854203a64ac80e992ae03a626780e992a203a620180e9880a03a63e380e992ca03a63dd80e98f6603a63e080e9861603a61c180e98aca03a63b480e9831a03a632d80e98dba03a623780e98fda03a624d80e9902204f2072c0f901cb009c072c0ad01cb1f1c072c96501cb25a4072c07f01cb21bc072c7c101cb013c072c59f01cb1bdc072c30b01cb25c4072c95701cb133c072c81f01cb2544072c9f701cb25cc072c0e501d30d1c074c4f10af9039649e80e592b2039635b80e58706039630780e58aca03964ad80e58ed203960c184c281bf009c06fc7770a9502b603f80ad815a037e4378968815b03e4056c59f015b1bdc056c07f015b0394056c79f015b0a84056c545015b152c056c4d5015b1324056c60113dd01fe07c807f80fe02b64ab80ad8b3e02b637b80ad879a02b62d180ad809e02b64b880ad815a037e06f80e981e603a637c80e881e703e4079c21f01e70204079c97101e7167c079c08501e729c4079c05701e71644079c57501e70564079c16101e7066c079c17101e722d418f40df92b2037e0d980df904e037e3a08544815b03e4056c957015b013c056c11b12b101fe07c807f92ae01fe027807f92b201fe08d807f81f201fe3e3807f92ca01fe4ab807f879a01fe4df807f861601fe4b4807f92e201fe03f80ad80e202b627f80ad91d202b628380ad89e202b64a880ad904a02b64ca80ad92ce02b63e880ad847e02b636d879680ff009c03fc0f900ff25c403fc04f00ff256403fc0ad00ff100c03fc8b100ff167c03fc6f700ff087c03fc5a300ff01fc06fc08101bf1f1c06fc96501bf0f3406fc9bf01bf1eec06fc7b301bf0f1c06fc15901bf209406fc90f01bf107406fc0f301bf161c06fc8b701bf24ac06fc1e501bd03ce10f80f3810603ce04e80f3839e03ce1b183ba815b03e4056c027015b255c056c971015b013c056c7c7015b2594056c3cd015b26fc056c7bb015b1ecc056c30b015b167c056c6f7015b087c056c1b3015b29c4056c083015b15d4056c8b5015b0744056c09d015b2574056c8e9116d01fe027807f85622562027c971009f009c027c0f9009f01fc027c123009f013c056c3cd015b167c056c957015b1bdc056c5cb015b175c056c951015b177c056c0ad01e7259c079c6bf01e7141c079c57d01e715b4079c69501e71724079c95d01e70564079c74101e71ea4079c75101e70c44079c97301e7243c079c8b10c3d02b607c80ad8b3e02b602780ad80fe02b64ab80ad8bae02b64a880ad8b9602b62ef80ad824602b61e680ad82b202b641280ad815a03ce00480f3916a03ce1ec80f389da03ce39780f382721ea2056c0f9015b009c056c59f015b01fc056c5d7015b2544056c5cb015b177c056c123015b0f34056c159015b0584056c6f7015b02b4079c7c701e71eec079c7b301e72594079c23f01e71f0c079c3bf01e7037c079c8b701e701c401a40ad81f202b62cf80ad809e02b603f80ad8bae02b64a880ad8b9602b62ef80ad824602b61e680ad82c202b637b80ad815a03ce13580f3805e03ce2c880f3918603ce1ed855c815b03e4056c59f015b) (ReplayFast.packedGroup 6 0x9f6106827d8c5e09f6460827d8f3e09f618d827d868209f613e842883e316044af41ef90de25a20eac20d0cd904d6184813592ca04d609a81d590e625a209dc73702771cec09dc2ad027707c44eb413592ae04d6185813589f604d609481358b9604d6303813583de04d64a98135861204d64b281358b1604d62cc813592b604d609a813b817e04ee011813b854204ee135813b860a04ee21c813b827607560ea84dd92ba13763ee84dd9502137638084dc82770c2409dc965027725a409dc873027704ec30ec95f0c3b162c30ec0fb0c3b0c2c30ec4fb0c3b04a430ec3270c3b256c30ec9570b33172c2ccc599017d186e03b861b80be194a113c959044f0fe4113c5b1044f2724113c727044f18a4113c181044d16f64b285bd861216f2308c95f0c23084c11b45f5907617d643f85f594de32aa2f2c44302390bae17582428a6b14d443845e397fe069a2e8c56f023915de2e185768b9301840ee4583905e160e419858397fe160e5f885838582160a2e3cabd12a5090630e82408b8325a42e0c8570b83213c3cf45bd92ca16f61e088e48b6b055c472424984921c3a0e2cc01038b07145ff458d92ae16361aa858c8b5f16044af4465881e119209dc6d70b1504ae5a7812b969a04ae095813a8b5b03ec34e401f8c82007e00f866c81fb254c07ec0fd0b5b1eec2a245a9866a2a4a2d2c67f0439168e2fe89728b430ffc2d0c3470ab5167e31487b88b3b24ec4ad407f8caa01fa2cdc9590b37175c407432f92e60cbe3b3832f86560cbe19783828b3319cc303459791f212da1d4c3a307532e541d4c957075319541d4ca2b07532fbc1d4c801075320f41d4c9df075332a41d4ca45075311741d4c7a3075310b41d4c6e307530ea42cbc6b111b5161e3d185838a1a2382027c953009f27ec02745818b02160e4a589688b03013c4a943c3889e1d3a126c24d078515fe46a857f8f5e2422280c9570a0315d4280c4f10dc90e5e074839783660e5e0df868c871733541c5c68f07170e2c1cbcd5d072f182c1cbc871072f20c41cbc59b072f22bc1cbc5fd072d12de0278952890f0fc41e6445588aa25c2106c953003f083400fc501003f255c00fc971003f197c00fc01f090f0c2c243c7c7090f1f04243c06f090f2594243c3ad090f12f4243c2cb090f0d54243c55d090f2544243c383090f259c243c285090f1da44b9401f890e007e106801f8a02007e4ab801f803e12de45e84b78cbe12de45884b7921212de25b857f92e615fe2a8857f92ba15fe290862e896f215c4b444879162121e10684878a02121e4ab8487803e121e45e8487917e121e4758487890e12de32e84b782c612de46084b792ba12de29084b78d4a12de22184b785b6152a243c55112e5058e4b881639162058e2e9816388b6058e4b3816386aa0432083c13d020f04e4083c16312e5007e106801f92ae007e083801f803e121e4b8848780de121e23d8486876b256c1dac4f50d15041e4ab8107820e0ed64a983b5876a12de10684b78a0212de47e84b792e212de03784b788f612de11b84b7805608c21dac65f0759007e32f801f875a007e4ab801f8562007e4a8801f86aa007e4b3801f841a007e280801f91fa007e458801f92e2007e037801f803e0ed605e83b585fe0ed622683b592d20ed63e883b5896e0ed61c183b58f4a25ca00fc971003f255c00fc355003f259c00fc8b1003f083400fca6b003f01bc00fc47b003f0f6400fc3db003f0ac400fc951003f01c400fc01f076b25941dac8ff076b0d541dac967076b0ac41dac951076b0ff41dac971076b01bc1dac3b50aff0ac42bfc9510aff15142bfc2bd0aff046c01c43b586560ed649e8972803f259c00fc3fd003f0c2400fc2c3003f08fc00fc44d003f04fc00fc3b5003d04fe4b3813f865204fa2bec45b12e10886038822186aa0886158822192ce08864a88221805e0886227822188a2088631482218afa088619d8221844215fe1fe832a8afb25442bec6290afb04842bec3db0afb09342bec635006114064ab850192e2140647a850191ce140647b8501917a140647c8501841a140632f8501916214064b4850192e614062a8850180de14064ae85018afa140631785018d2a140630485018a42140608e850192d2140600a850192a614062a5850189ea140633d85019126140628085148afb25c42bec9dd0afb22c42bec20d0afb15442bec95d0afb19742bec5b70afb21742bec8bf0afb110c2bec8d10afb04f42bec20d0afb22c42bec8570afb25cc2bec57d0aff23dc2bfca7b002915f645f857d888615f61748908890b2524242c485121115e610980808ae725642b9c1b30ae7130c2b9c9910ae711f44a8457192b215c6138857188fa25422b7c2b112a115a622284ea8acf18942b1c6a1079909c645882718cba09c60748271831616aa0d6c139035b04f437d40ab84e202aa07cc1ad01f1009e013857c840f09c41034231846203e22b0c0270e3d01960138064825f09c409742c9804e0b22165c2cb01f1157e33180f88abb1e6c07c455b804e1cb22acc2710dbd155e013871e8aa724ac07c4145828a03e21a8c35101f1154630f80f88a9f187c07c451f8a3e03e22a4c66901f1151e01385808a87172407c449f893e03e20fbc02703ed14d607c853584e216d2297c65701f112ee01384ba80cf019c07c452984e2)) (q (ReplayFast.packedGroup 6 0x26e54d83cc806702c4019c03301370fe44b8403392a600ce4b98033816200ce4ab80338b0200ce10680338066026e07d809b84d6026e150809b8dce026e4bd809b8102026e34e809b92b6026e4ae809b852a026e320809b803e026e0f4809b8bb2026e04d81b7861606de18481b7836e088610d82218a4208862988316836f15b40dbc18d0d59026e4b4809b8b02026e07d809b8d3a026e4ae809b84ba026e04d81b7889a06de41281b7878206de28a81b792ca06de18e89708137255c04dc41d0137124404dc1a90137146404dc37d0137259c04dc9f701370d5404dc8d9013702442b6403392d200ce4ab80338066026e0378970806725cc019c0b1006700cc04dc40d0137256c04dc9570137026c0dbc95d036f007c0dbc641036f06dc110c96704430d54110c43b0443033c110c8d9044315b4110c6950443176c27641b792ae06de4b981b7816206de01981b7881a06de4ad81b7813606de4ae81b7803e06de2eb81b792a206de20581b7881206de2de81b792e206de11081b7851215b204dc9730137153c4ab403392ae00ce4b980338a9e00ce019809b897a2542019c957006702c4019c3d700672574019c9730067045c019c0330137259c04dc355013710ec04dc10d0137033c04dc971013711ec04dc93d013704f404dc40f01370e1c04dc44f013729ec04dc6290137256c04dc1b70137084c04dc1830137143c04d4033816200ce1eb80338a9600ce4ab8033816200ce2de803386a200ce1fe803387ae00ce4ae803392e600ce2c08033841a00ce01982cb852a0b2e32082cb803e0b2e2a282cb8a6e0b2e2ec82cb855a0b2e18282cb8c120b2e36482cb8ada0b2e35682cb86b60b2e0b582cb88860b2e2f782cb8f420b2e39282ca860b255c182c95d060b0d44182c20d060b0a54182c01f060b1764182c2ad060b0a5c182c773060b0c1418dc8590a290c164ab830592ba0c161a88305841a0c1614a8305803e0c162ec8305855a0c1629b83058a420c16165830587fe0c162be89c68597255c165c5d905971484165c20d0597110c165c56d059705ac165c51505971cac3d042ad855a0b2e1a082cb91160b2e4468296855b224c156c895052f14c414bc4f5052f10d408e403392b600ce3b68033842600ce4b8803388ae00ce01982978bf20a5e0eb8297828e138a14ac643052b170c336428992ae0a2630a828992a60a264b4828986a20a260868289823a0a261d6828983360a262a1828989da0a2626587ca84fb132c10d423b92a208ee666823b851208ee433823b852e08ee14a823b8c52107a058c953016325a4058c0b1047725c411dc0170477255c11dc5810477083411dc9730477005411dc225047708ec13ec30b04fb1eec13ec27d055b16b42a8427d92e209f600b827d92ba09f600f827d888609f613e82ad868e0ab627883cc84fb15d413ec09304fb115413ec0fb060908ee058823b841a08ee25a823b92e608ee4b8823b802e08ee4ab823b802a08ee469823b839208ee13e823b841608ee4ae823b8a0208ee00f823b8c8208ee22a823a84fb25c413ec1c904fb107413ec97304fb005c13ec95704fb020413ec0fb04fb0f4c13ec54f04fb152c13ec45504fb257413ec67504fb007c11dc5d9132d072637381c98cfa152a058c9710163005c058c95701630834058c953016325a4058c417016312f4058c11b01632594058c95101630b2c058c055016308ec058c081016303ec058c06f01630a44058c591016315d4058c1c9016309f4058c95d01630ab4058c9070163139c058c82501631614058c385016325f4058c967016301c405842ad92ba0ab622a82ad92ae0ab604082ad81f60ab603782ad802e0ab63dd82ad855a0c6e221831b803e0c1654d811c855b0204156c0fb055b2594156c055055b0c2c156c7c1055b1eec156c60f055b0e0c156c443055b10ec156c11d055b01c4156c039055b1e5c156ca7f0b3909f64b8827d802e09f64ab827d847609f6040827d81f609f62a88972847708ec13ec20b12e508ee4c5823b92e208ee4ab823b802e08ee4b4823b92a608ee106823b92ba08ee11d827d92b609f600f827d8c8209f649c827d8bb209f6280827d85ea25ca11dc21312e507c65c5848883df0b8408e41358886121a053c0a71215016e4ab805b8b96016e4b8805b80b604d6056813592ce04d60ff8a6a80b704d402dc27d00b725cc02dc95700b7172c02dc97100b70c2c02dc1ef00b707c402dc3ad00b70d5402dc96700b70f6402dc3db00b7016c11dc38904770cec11dc3050477256c11dc21304770ab411dc95d04770c5411dc90b0477107411dc59d04771d4c11d431591620052182c957060b172c182c3ad060b0d54182c967060b016c182c135060b25cc182c30b060b1654182c8b1060b0834182c6af060b29644ae405b92ae016e2e5805b875a016e1aa805b92ce016e4b9805b92e2016e02d8305860a0c564ae83158d5e0c564588315802e0f8a182c957060b172c182c6410629016e4b8805b92ae016e2e5805b875a016e1aa805b92ce016e1ed805b87b2016e09a805b92e6016e0f8805b83de016e185805b92b6016e109805b855a016e4ae805b8e96016e45e805b9216016e20e805b80b619b2156c971055b1abc156c8b1055b005c1f1427d92ae09f62e5827d83de09f609a827d861609f6483827d8da2) (q (ReplayFast.packedGroup 6 0x61627f818592ce061652b8185830a06f64ac81bd8b0206f64af81bd808a06f64ae81bd840a06f60bf81bd92e606f622981bd8db206f600281bd836a06f60d981bd81ae06f602581bd865606f620d8486830b255c0c2c123030b04640c2c117030b25440c2c62f030b0f140c2c6af030b22c422f417192ca05c6022817192ba05c64b9817189fe05c64b381718d5e05c64ac817192ae05c62c08171808a05c64ae817192e605c60c2817181f605c64af8171840a05c60bf817189fe05c64b3817192e205c6229817194ae05c62028171880605c636c817182e206f60b381bd883206f60de831a82e305c4175c00505d70b0c175c33505d718bc175c12305d706d4175c3ff05d7012c175c31f0ac90a3e4ac828f89860a3e0d9828f93220a3e2b783cc808b01144b9421f92ae087e4ac821f8986087e0d9821f8246087e045821f843e0eb2022c959008b1604022c045051f0614147c0fb051f038c147c951051f25c4147c453051f045c147c581051f257c147c005051f1244147c41b090d0616193895e808b25c4022c959008b1604022c1fd008b03ec022c0e3008b2544022c117008903d61ec83c281c7255c071c13d0591022e4c885d0808b371c022c959008b1604022c95f008b07f4022c0fb008b022c022cc61008b2f9c022cb95008b255c022ca0b008b00b4022cbf7008b0094022cc27008b2114022c00b008b084c022c13d008b36dc022c4ff008b339c022c967008b031c022c7fb008b1424022c2bb008b0ad4022c5a3008b0014022c2b9008b0114071c4d501c707dc071c4f301c70474071cac501c70b74071cd5901c70ac4071cccf01c72544071c62901c70264071c0a101c71da4071c41b01c726ec071c39901c70e94071c33901c70364071cb8d01c72e1c071c28f01c728ac071cbf301c72fbc071c83701c720cc071c84301c72104071c82d01c728b4071c5f501c70d64071ccdd01c72134071c4b101c7125c071c83101c7083c071c96501c732cc071c72701c72d94071c2c101c714a4071cd9901c720f4071c9df01c70a94071c4e901c732a4071c2eb01c71e14071c87101c71484071c45d01c73644071c00701c7120c071c01b07cd01166e38045800a01164ac80458b0201164af80458baa01162028045937601163dc8045883601162018045836a01160c08045830601160fe8045842601164ab8045852a011602280e381f6038e04580e398c2038e5f380e3972a038e50580e3805a038e5fb80e3804a038e61380e3908a038e00580e3827a038e6db80e389fe038e06380e38ff6038e28480e38962038e41880e381c603d623880f5889e03d609580f5867603d628880f596ae03d61c480f5971603d629080f5891203d628d80f597e603d641b80f5908603d641680f58bea03d607b80f5869e03d656280f58bfe03d616480f5873203d604680f587ce03d61f480f592d203d66cc80f5867203d600780f5970e03d624080f58f3e03d628a80f5945603d621680f5929203d64fb80f597de03d622380f59ab203d62b280f5906603d624a80f5907a03d665980f5945a03d64ef826681c71604071c48712bd022e2c0808b856a022e15c808b8116038e16f80e383fa038e07d84d481172564045c58101173184045cbe701172e54045c9570117282c045c02d01172fdc045c0250117309c045c8450117002c045c95f0117084c045c13d011736dc045c4ff0117339c045c9670117031c045c7fb01171424045c00501170ad4045c2b901170aec045c6a70117271c045c18501171a94045cc01011720d4045c843011720b4045c5f5011725c4045cdc7011707f4045c29501171b9c045c0450117143c045c0e9011706d4045c4050117100c045c9bb01171354045c1f7011713cc045c11d01172b14045c2dd01173564045c2b101170e64045cccf011703dc045c95101170e94045c33901172204045c49101170264045c0d901172e34045c1a701170a3c045c0e30117106c045c9df01172fcc045c08b01eb075c07ac82f01eb03ac07ac0f5071721041c5ca93071732641c5ca2d071736641c5c2c307170afc1c5cca70717328c1c5c359071713a41c5c965071732cc1c5c00f071732f41c5ccdd071733641c5c727071721341c5c84b07172d941c5c2c1071716741c5c38d071724c41c5450f824618ba280c5810a03081411b44ff8b0213fe4af84ff857213fe15d84ff87e213fe4ab84ff86aa13fe27d84ff92ba13fe2b084ff81f60c9a27dc13d0799139e20085e889c70ad4271c2b909c703ec26a4317827a0c5a26ec2b509bb0ae426a44918b3e2562243c973090f084c388437d846a0df607d810c86b725641adc3f9059d0ce65b783398582143218dc5c903450c5e1aa831785720c5e15d831787e20f32107c2c30ac9079e07d81e7841e08ca0eac64103ab075452c410792b6041e4c5810792b2041e3b28107820e079e45881e7917e079e2e981e78a6e079e01781e783ce13fa09ac355026b256c09ac959026b1d9409ac8bf026b041c09ac537026b149c09a410792b2041e4ad81078eca041e45f81078c82041e33581079316041e18b810789da041e1378107820e03ba184c355060b1efc06742cb92d20b2e40b8338852b160411b42898bc6277a110c5c3075907a65f381e9841a2f920dbc98b036f082c0dbc697036f16dc0dbc27112b1) (ReplayFast.packedGroup 6 0x128c04ac00b012b2d5c04acd59012b221c04ac649012b13fc04ac967012b0cd404acce7012b2d9404acb6d012b2e1c04aca2b012b2fbc04ac833012b14a404ac495012b128404aca2d012b20b404ac5f5012b025404dc3d901370f6c04dc9690137366404dc753013721a404dc973013712c404dc2130137026c051c59b0147203c051c1c101471d94051c9510147048c051c9210147067c051c30b01471f1c051c1a101470424051c14d01472594051c8e5014703ec051c0ff01472654051c261014707bc051c0710025026e09e809b8b46026e458809b91f2026e529809b802a026e357809b90e2026e335809b984e026e41e809b93be026e152809b999e026e16e809b85c6026a04ac045012b13fc04ac967012b0cd404ac593012b160404ac09501471fdc4b9409592a6025627f809592ce025619a8095808a025607d809583de0256239809592ca02563e38095810e025600e8095806602562cd809592a202563b280958382025615a809594d602563a7809592d202564b9809587aa02562278095833e02561fd8095834a02563a980958196025606b80958496139a043c58112bd007600e80878b02257a00ec01d010f2544043c2b1010f07bc043c95d010f0814043401d92ba0076102801d803a02561588095810e07ba00ec01d012b259404ac953012b257404ac971012b1f1c04ac581012b081404ac235012b03ec04ac21d012b25a404ac973012b13fc04ac967012b0cd404ac045012b114c04ac58f012b154404ac555012b0f6404ac8b1012b0254051c7530147067c051c67703b10076022801d92a600764ae801d92e20076102801d89fe00764b3801d810e00760f7801d803a028e3e380a3837a028e39880a38e6a028e4b480a38066028e19a80a388e6028e44380a387b6028e28a80a392e6028e4a180a388a6028e2a880a3893a028e458819e810f03ec040401d803a021e038808789fe021e4b38087847e021e10f808792ba021e4b880878b02021e1028087800a021e19a80878586021e2398087895a021e154808787b6021e04380a38152028e13c80a3831e028e05180d98226036611a80d9846e036602680d9806a036607f80d981ee0af2054c2fd01530c0c054c32b01530ee4054c3e10761021e102808789fe021e4b38087800a021e0f9808784ee021e48a80878656021e0c880878762021e3a9808787c2021e11a80878376021e07d830e803b13fc00ec967003b08fc00ec045003b254c00ecac5003b087c00ec971003b160400ecc61003b257400ec205003b30a400ec0c7003b1fec00ec509003b0c2c00ec1a1003b1f0400ec0fb003b356400ec033003b0cd400ec2c3003b0f2400ec0ff003b03dc00ecbe5003b221c00ecb95003b09e400ec383003b009400ec195003b02a400ec2d1003b150400ecab1003b0e6400ec3a5003b0ce400ec0d9003b2e3400ec2f3003b232400ecbf9003b2fcc00ec845003b20dc00ec00b003b210c00ec82d003b17d400ec1ef003b01c400ec473003b12b400ec969003b0f6c00ec12b003b0cec00ec9a5003b0dc400ec01b003b2e1c00ec869003b120400eca2b003b10b400ecbef003b111c00ec833003b20f400ec841003b277c00eca2d003b0074043c95d010f0ad4043c2b9010f0ffc043c553010f021c170c45312e500766cc801d803a0b866db82e189fe0b8667382e18b460b8616e82e19b8e0b8666782e1854a0b8643882e1906212c20f7c1ef0219004e4b380138586004e11f80138f2e004e0268013802600d2168c4ff05a3259c168c2c305a30cd4168c23f05a31604168c2d105c301c4170c47305c312b4170c3db05c30cec170c3e105c308dc170c04d05c300d415ec17b0025087e4ae821f80b2087e0de821f80aa25920dec953037b08140dec7c7037b15140dec0fb0101016615e805980b225920c7c279031f12b449f401d92ba007600e818f8a02063e2c0895e830b25c40c2c335030b0f6c39e401d92ba00764b8801d803a06162298972803b13fc00ec967003b16bc00ec95d003b25c400ec02f003b10f400ec3f5003b00740c2c22f030b03ec0c2c045030b06140c7c123031f175c0c7c5cb031f25440c7c5df031f05740c7c753031f0f640c7c3350e9d06164b8818589fe06164b38185805e06161fc81859162203a022c9710089022e4ab808b843e0a3a022c08b008b2574022c045030b25640c2c3f9030b16040c2c005030b25cc0c2c97b030b03ec0c2c0e3030b25440c2c185031f18a40c7c4c3031f1edc0c7c959031f022c0c7c95d031f01140c7c581031f25cc0c7c97b031f03ec0c7c0e3031f25440c7c4ff031f0ff44b3418592b206162c0818592be06164b98185842606160228185881a0616045818592ba061609e818587f2061627f818592ce06160de8185830a063e444818f87b6063e10f818f85fe063e1a7818f8302063e226818f8ed6063a0dec973037b022c0dec95d037b16040dec97b037b03ec0dec2b5037b0ae426a4185868e088a0b8c3f309f5022e022808b8b02022e4af808b92ae022e1ad808b864e022e4a8808b81f6022e158808b811605c6170810c81172564045c95701171604045c95f01170114045c3f901171d1c045c3cf01170c9c045c0fb011501164b8804592d201164ac80458b0201164af8045808a05c64ae817192e605c60b8818582fe)))) (q (q (ReplayFast.packedGroup 6 0x18e508806390da018e458806387f2241a021c009008725a4021ca11008721b4021c123035500761a184428013084c004c95700131764004c5c300130014004c9530013018c004c0fb0013010c004c40d001302a4004c009003b257400ec54b003b25a400ec01d01470f04051c3bd01472594051c0a3018f0d54063c465018f0c14063c2d7018f12fc063c6fd018f113c37a40a38086028e00e80a38782028e4b280a3904a028e4ab80a38bae028e4a880a380c6028e07d80a38bbe028e4a980a38bb2028e2e180a392ce028e19a80a38146031a00ec01d01b3048c06cc95701b3175c06cc95101b3018c06cc0fb01b3177c06cc0a901b3254c06cc54501b3152c06cc1eb01b3002406cc95d01b3176406cc5c301b3056406cc0df01b3028c06c40df92d2037e4ab80df86aa037e21d80df8336037e18380df8c56037e3b880df8efa275a06cc95701b3175c06cc04301b3254406cc5bd12cd031e00e80c78246031e02180c792d2031e4b380c780c6031e10980c792ae031e2eb80c792a2031e2ec80c782c2031e0ad80c7889e031e1ec80c78aee031e37880c793ee031e15580c78516031e14080c781fe031e07b87328013084c004c9570013175c004c9510013018c004c0fb0013177c004c4530013010c004c40d00131764004c5c3001325a4004c6f50013048c004c79f0013215c004c585001313b4004c009018f1d4c063c3f50aa102a602180a9881a02a64a980a9842602a64ab80a98bb202a62e180a985d202a61eb80a9802e02a605480c788a6031e4b480c78dea031e482879e8153254c054c40d01530f5c054c8b101530014054c95d01371eec11c404380c6010e07d804392a6010e00e804392ae010e2eb804392a2010e0918043800a010e2ef80438086026e185809b85d2026e3e3809b8f82026e3dd809b92ca026e196809b8066026e07f809b81ee026e037809b84c2026e043809b92ba026e116809b8886026e458809b8876026e08e809b92ce026e038809b847e026e2fb809b806a026e009809b82f61f0a043c7c1010f1f1c043c965010f0c2c043c06f010f0984043c033010f2544043c5df010f1604043c14d010f01ec043c1c1010f0854043c071010f0d540094043803a010e109804392ae010e2eb804392a2010e031804381f6010e2ef80438bb2010e2e180438246010e2a280438a96010e0f580438086021e229808792d2021e03d80878d9a021e48380878af6021e0cf8087921a021e4b280878b0a021e00480878dea021e34280878ea6021e3c48087848e021e4fb80878412021e211808789c2021e23380878aa2021e101808782e6021e10880878326021e34f85a080f722c42a8404380c6010e07d80438a96010e00e80438426010e4ab8043810e010e0bd804382fa010e4b4804392ba010e4ab80438bae010e4a8804381f6010e2ef80438bb2010e09180439182010e290804389da010e31580438012010e038804386aa010e4b380438136010e43680438b0a010e4b280438262010e3a98043847e010e1ed8043847a010e2008043934e010e01a80439162010e101804385ee010e0cf80438046010e44b80439516010e03d80438652010a04dc95d0137241c04dc9090137196404dc5d3013722fc04dc2db0137110c352408792d2021e4ae80878a96021e2eb808792a2021e2ef80878246021e0ac8087908e021e48380879212021e32c8087917e021e06f808785b6021e31280878886021e46080878f52021e1ae86a480c716043fb40458dd2011630d80458ca6011603181d6803b172c4ab400592ae0016002801d8b02257a002c973000b254c002c005003b259400ec045003b0074043c033010f221c043c0870137192404dc09b0147084c051ca11014725c4051c969014721b4051c2a7014700ac269409b8b021842002c0050137026c051c0a301530114054c01d015303ec054c4ff0153259c054c15701530554054c0e301532544054c05b01531c9c1e44005813600160518005845600164b880058b02001600e800581f6001627f800592ce001600280a981c602a64a880a9847e02a62ef80a9818e02a60b780a9822602a609380a982ba02a609580a9866a02a60f780a980e202a606c80a981520646130897282570ad4095c2b902570aec0fb40c78136031e07d80c7803a031e4b880c781c6031e4a880c78bbe031e27f80c792ce031e11f80c7818e04ae04d812b81f604ae00e812b89fe04ae4b3812b856a04ae15c812b83de04ae279812b80e204ae239812b858604ae256812b87b604ae04e8264818f0114063c09b018f03ec063c0a3018f08ac063c01d018f25c4063c0e3018f2544063c4ff018f259c063c23f018f04f4063c123018f045c063c141018f0cd4063c2c3018f156c063c429018f0f64063c3fb018f0f84063c41912e5028e14a80a3842625ca04dc09b014716044af409b92e6026e1098080810f021c4b840958b8616ca043c01d010f0ad4043c2b9010f0aec043c953010f021c04ac25d03ed021e0228087810e02560198095803a025604a809b8b96026e335809b83fe026e00a8972812b021c04ac581012b318404ac045012b00cc04acbe5012b007404aca0b012b254c04acb95012b00b404acbf7012b009404ac0c7012b1fec04ac509012b0b0404ac511012b2e2c04ac489012b2fcc04ac837012b) (q (ReplayFast.packedGroup 6 0x36607180d992b6036600280d981b2254a0adc97102b7203c0adc09b12e5042e137808081db25c4076c33501db0c2c076c15b01db042c076c96501db0b0c076c95301db1f04076c0ed0705056e4a8815b92e2056e19a815b8616056e04c815b8142056e4a9815b8f82056e3e3815b92ca056e161815b952625ca076c95101db045c076c97101db136c076c10b01db2594076c05501db186c076c23f01d9042e3e3895281db25c4076c95101db045c076c03301db1754076c40501db136c076c33501db0c2c076c2c301db0154076c37b01db194c076c0fb01db2844076c2e901db0224076c95701db2394076c27901db0274076c15901db03b4085c3d902172574085c32b021702a4085415992a2056608b815992e205664b281598586056619a81598706056611f815992e605663b4815989b605663ad8790826720944724131869e04c63b481318eb61cfa095c2b1025703ec095c49b02571efc095c2d50951044e15881138b02044e2f381138fee044e040811392d2044e0938113820a044e42b8113822604ae458812b820204ae16584ee8227256c089c8d30227215c089c2250227044c095c90b0257193c095c1a102571eec095c96702570c5c196412785621102089c95b02270894089c8570227234c089c9390227242c089c68b02270684089c7bb022707e4089c5270227151c4b341058562033a080c95b020325a4080c2b10203046c080c5330203147c080c255020306cc080c0e902031754080c61502031484080c05f0203234c080c39702031a2c080c091020317cc080c52b020327dc080c79902032594080c3510f95038e0828958813725a404dc7650137160404dc95f0137256404dc95b0137002404dc01501370f5404dc09b01c703ec071409b93da026e3b2809b92b6026e0e0809b92b2026e04d810192060406206810187ee0406100810188ae1f4a04dc95301371d9404dc95b0137001404dc9590137070404dc023013708b404dc2910137026c080c32d0203029c080c19f02030de454540e38eca038e2c080e38fee256a06cc7b30135033e290862a818b02a44b340b58562135a03ec34700fb13c41be406387f2018e458890c803b010c00ec965003b002400ec959003b160400ec1fd003b03ec00ec213003b048c00ec747003b175400ec1b3003b257400ec183003b060400ec063003b01f400ec01d016b259c05ac355016b033c05ac3af0b750076109801d801200764ac801d8b0200760fe801d81f60076021801d92ca0076091801d8baa00763a3801d92ba00760d9801d830600760c0801d80c6007603e801d816a0076086801d823a00761d7801d86560076107801d870e007205ac213016b002405ac959016b160405ac1fd016b03ec05ac043016b259405ac123016b175405ac747016b257405ac1b3016b060c05ac181016b018c05ac07d016b02d4062c071018b0d54062c2b1018b2544062c0c501b30ebc19540c782d6031e22d86a4818b2594062c25b018b0314063c9f7018f2594063c2fd0f2d03164b280c5903e031641280c58966031617e827a816b0ebc05ac32b016b0e1c05ac0a9016b028c4b340a986aa033a051c9a701470cec051c44f060101f60fe807d81f601f6002807d86f201f6050807d92a201f6164807d8b8a01f62ee807d898e01f60cd807d83a201f64b4807d8a6601f630a807d8a4201f6252807d871201f6536807d8f3e01f644c807d8dea01f63be807d889e2ad2031c00900c72564031c12300c706cc031c18300c71754031c74700c72574031c58100c7106c031c3af00c70cac031c96900c707f4031c0fb00c70014031c37900c70334031c0a100c72544031c2c900c71774031c4c700c7066c031c1d100c714cc031c61500c71484031c4a500c729b4031c79f00c727dc031c89900c715d4031c7870189010e508804392d2010e4368043854e010e004804392b2010e2c0804383fa010e07d804392d2010e508804381c2010e4b38043866a010e43680438246010e002804380c6010e0d980438a5a010e40f80438306010e4fb80438e4e010e021807d94f601f60e1807d8a8a01f61bc807d8a9601f602b807d952601f6342807d946e0572021c21300870024021c95900871604021c1fd008703ec021c04300fb25a403eca1100fb038403ec96700fb0cd403ec06300fb14b403ec86d00fb207c03ec78300fb27dc03ec07d01470abc051c123014706cc051c1810147060c051c74701472574051c0a90147028c05ac911016b031c05ac609016b189405ac11d016b10d405ac101016b188c05ac133016b11fc05ac1850675028e10980a38012028e4ac80a38b02028e0fe80a381f6028e02180a392d2028e50880a381c2028e4b380a3866a028e03180a38a5a028e43680a3903e028e4fb80a38246028e0d980a38302028e0c180a380fa028e06380a38c4a028e1be80a3814602d605a8476818f259c063c533018f18ac063c951018f01c4063c0a3018f02d454840a992d202a643680a9903e02a64fb80a98a5a02a603e80a992ba02a607080a992ce02a619a80a9862202a605180a9800e02a605a80a98a4202a640680a98a6602a603880a995222542051c4570147254c051c00501470f9c051c65b014717fc051c32f0147113c051c76901470de4051c6fd01472544051c2d7014713442a6406392d2) (ReplayFast.packedGroup 6 0x254c006c7ad001b0e64006c3a5001b081c006c403001b148c006ca2b001b12c4006c581001b3184006c011001b309c006ca0b001b1fe4006cb8b001b1224006c95f001b00cc006cbe7001b2fcc006c82f001b2104006ca2d001b234c006c41d001b0c2c006c1c9001b00b4006c639001b2fe4006c845001b002c006c837001b210c006c82d001b17d4006c14d001b0424006cdb7001b3664006c5fd001b0a54006c235001b115c006c17d001b03ec006c377001b0d9c006c085001b02a4006c54b001b3564006c7ef001b073c006c057001b259c006cce7001b14e4006c675001b1154006c885001b265c006cdc7001b049c006c831001b2544006c507001b04bc006c629001b21c4006c03f001b0104006c0dd001b24c4006c125001b0034024404792d2011e2c0804792be011e01980478366011e201804789b6011e18580478426011e0fe804786ce011e023807b883a12d2023c0cd008f01ec023c1cf008f011c046c75303b901ee22b807b839e01ee195807b8ea601ee07581dc80b701ec04d405392ba004201bc95b006f05fc01bc123006f025c01bca050c5d00c65f78031900200c641e803193be00c66518031958a00c66cc803192d200c60558031997a00c64388031875600c66c8803190d200c63e4803187da00c62ee803188ba00c60078031895610ba008c0110063013c018c07b006303ec377401192d200461858011896a004620e801188a600460528011809e00461058011898200461b386ee800f25a4003c30b000f1604003c95f000f00dc003c4b5000f1074003c00700232574008c20b0023114c008c4c100230d9c37740078616001e4b4800780b6001e4ac80078b02001e4af8007806e001e25a8007883a001e4378007800e00464ad801183fa0046109801181f600461b3801186da00461b980118ec600460d28011814e00460e7801192a600462a280118982004624b801192a2004606580118806004626c801180b20046237801181ce00460b7801192ca0046155801186760046448801192ce004611f801182ee09da003c05b000f2f9c003ca0b000f25a4003cb95000f00b4003cbf7000f1334003c7fb000f1424003c30b000f2564003c581000f257c003c86f000f00dc003c907000f2524003cd59000f36dc003cdc7000f12c4003c831000f12d4003cc61000f0094003cd99000f17f4003c5eb000f1654003c743000f2d5c003c58d000f2e2c003c967000f1224003cbf3000f20dc003c4a3000f002c003c0070023048c008c5cd0023173c008c5bf0023140c008c9510023033c008c869002301c4008c8710023254c008cac500231eb4008c3990023081c008c55900231284008c82d002317d4008c0c900232594008c2fd00230c0c008c23f00230044018cc2700632104018ca2d006300c4029c0a700a7284c029c213051100c617e803192a200c602d803192b200c6314826880232544008c5810023257c008c20b0023114c008c46100230a54008c7ef0023273c008c09900230ec4008c08d002300c4008c41f0023014c00840c992a6032618580c9806e03262c080c992be03262ca80c992d2032625a80c989b2032609480c98cea032633e80c985ea032606481938dde064e105819386ce1fba064c0ef019303240c9c18d0699001e1858007806e001e2ca80078e96001e4b480078616001e01b800780b6001e4ac80078b2a001e2c6800792ce001e6db80079b8e001e43780078962001e4188007920e001e4a48007896a001e0038193824e064e4a88193875a064e41f81938482064e0d5819392ca064e0c981b785fa06de49e81b78c5225aa0d5c953035713640d5cabb0251064e065819380e2064e4a8819380b6064e4ac81938b02064e630819397ce064e5058193972a064e016819397ee064e0128193899a064e3fd81938a12064e3a181939716064e244819397e6064e41b81938946064e005819392ce064e19a81938bd6064e5ab81939ab2064e4af81939b32064e2fe819392ca064e65a819385fa064e4dc819380aa064e239819392a6064e56281938552064e23781938f5a064e1cc8193840e064e2ac81938942064e41681938bea064e0c981ab86ce06ae07f81ab81ee06ae3f781ab842606ae10b81ab841606ae5ff81ab984e06ae0d381ab908206ae4ef81ab945a06ae13181ab822206ae39f81ab809a09fa0c9c965032725440c9c7990327045c1d8403780b600de2c0803792be00de4588037927a00de0c9803792b600de0d28037806e06ae4b281ab8dde06ae04081ab8bce06ae4ae81ab8ae206ae22281ab880e06ae23e81ab89e206ae4a881ab93ba06ae0db81ab831a1c9a01bc8b1006f069401bc05b006f24f401bc193006f0bf401bc303006f0cac01bc581006f22c401bc6ef006f179c01bc95d006f15cc01bc571006f111401bc05f006f01dc01bc407006f163401bc47d006f01c401bc967006f254401bc055006d069602d81a5927a069618581a581f606963b181a592a2069639381a592ca069617e80688327016c0c9c959032716040c9c1fd032703ec0c9c37703270db40c9c373032715cc0c9c183032706440c9c72712c906461818564830b0c944e640e792b6039e4ac80e78616039e0c080e78e7e039e0738a8a82df02a40b7c58d02df0e1c0b7c38902df118c19d409b8136203a071c51b103d))) (q (ReplayFast.packedGroup 6 0xe6c052c6150af5011e4a9804781f6011e4b48047808e014a046c953011b03ec046c969011b014c046c8b1011b0234052c95b008f0894023c0a9008d02364b4808d80a602362c0808d92be0236458808d801a02360cc808d880602366e3808d86ee02366ac808d958a02364a9808d86da023607d808d80220236613808d806602365f3808d800e0236630808d899a02363fd808d8a1202365ca808d941602365b2808d9b3202362fe808d86160236160808d842602360c0808d96ae0236498808d96da02365c3808d945602365f7808d8a52023641e808d93be0236052808d815202364b3808d808e023607a808d810a023604680a78ea6029e02b80a78b0a241a052c7fb014b1424052c7f9014b2e2c052c489014b2f9c052cbf3014b0b04052cb57014b2db4052cb87014b28ac052cbef014b20cc052c841014b28b4052cca9014b00b4052cbf9014b20dc052c843014b20b4052c359014b22c4052c639014b2114052c00b014b17d4052cdb7014b283c052c225014b0e64052cc01014b1434052c6e3014b10b4052c7a3014b1174052ca45014b21c4052c831096102364ad808d830602360c0808d802a023604680a58806214204bc6fd012f074c04bc1470499023600a808d81ea023622b808d819602362018390808f0ddc023cd59008f25a4023c053008f1604023c95f008f03fc023c0fb008f2b14023c953008f3184023c011008f309c023ca0b008f2e54023c02d008f001c023cb65008f1334023c7fb008f1424023c7f9008f2e2c023c489008f2fe4023c033008f2f9c023cbf3008f20dc023c843008f20b4023c14d008f0424023c5fd008f0c2c023c7ad008f12d4023c399008f0e94023c207008f2e1c023ca2b008f160c023c841008f28b4023c04700f712c403dcdb700f7371c03dc83100f7152c035c2b100d7254c035c7ad00d7339c035c96700d72b14035cd9900d725a4035c68500d71a04035cbff00d72d3c035c50700d721c4035cd9100d7363c035c89f00d7228427a404792d2011e003804780a6011e07d80478616011e25a804791a6011e2c0804792be011e07f804786ee011e019804797ce011e08480478022011e5b280478bfa011e1d680478082011e2ee810480831604020cc610083309c020ca0b00832e54020c4cd00831fec020c50900831fe4020cb8b00831224020cbf300832b14020c95300831eb4020c39900830e94020c20700832e1c020ca2b0083160c020c841008328b4020c4b10083257c020c14d008336dc020cc270083282c020c02d00831334020c7fb00831424020c7f900832e2c020c48900832fe4020cbf3008320dc020c843008320b4020c35900832b14020c95300831eb4020c39900830e94020c2070083339c020c96700833564020cd99008325a4020ca1f0083152c020c11d0083371c020c68500831a04020c83100832ffc020cb4f0083069c020c50d0083141c020c9df00831b8c020c871008313a4020c42d00833644020cd8f0083337c020c7a30083227c020c3ed00832284020c84d00831174020c00f008310d4020c46d0083047c020c3510083336c020ccb5035d003608d800d92a600364b4800d80a600362c0800d92be0036019800d8616003626d800d83660036023800d92b600365ff800d844a003625a800d91a600360068041822601064a880418ed20106020806b86aa01ae056806b815201ae1c2806b8c5601ae12e806b854201ae135806b819e01ae17d806b80d601ee1a3807b879a01ee3d0844280d70304035c37f00d7086c035c9f703d901064b4804180a601062c0804192be01060038041846601060be804192a601060198041822601064a8804198c201065ca8041802201065f38041899a01063fd80418a12010656280418f5a01061cc8041874a01061038041834e01064ef80418616010625a8041896201064698041880601060a68041821201066138041941601065b280419b3201064b38041866a010601f804186ea010622c804184ba01063de8041920e0106199804181ea01062a2804192ca010602b8041847e01062c280418ec21ca201fc02d007f1fec01fc509007f1fe401fcb8b007f122401fcbf9007f2fcc01fc837007f210c01fc82d007f20bc01fc841007f28b401fc359007f13a401fccdf007f339c01fc84d007f259c01fc335007f36dc01fc5fd007f356401fc0c1007f0dfc01fccb3007f0afc01fc00f007f371c01fc0f5007f20c401fc885007f141c01fc38d007f047c035400d800e00364a9800d89b60036029800d8b0200364af800d806600360d9800d801a00fe630803f802200fe613803f941600fe5ca803f805a00fe5b2803f899a00fe3fd803f8a1200fe3fc803f971600fe244803f97f200fe5f3803f97e600fe41b803f908600fe416803f905e00fe420803f945a00fe1ac803f958a00fe3d6803f873200fe1d2803f840e00fe0d3803f93be00fe274803f99be00fe654803f896200fe201803f8c7200fe422803f801600fe2fa803f821200fe6db803f8bfa00fe185803f81f600fe1bb803f81fe00fe042803f845600fe054803f8a9600fe6ac803f80ae00fe0b0803f92ce00fe673803f8d0200fe141803f909a00fe5a7803f854a00fe6e3803f8a1a00fe5548830801b014c006cb95001b001c006cb65001b1334006c7fb001b1424006cac5001b) (q (ReplayFast.packedGroup 6 0x11e4af8047808e01264ad8049800a012610980498092014e4ac805389ee014e04d80538012014e45f80538852014e32580538402014e19680538a76014e2a5805381f615e2024c5810093257c024c0470093256c024c2130093001c024c439009310fc024c2ff009300cc024c33700931754024c51708ad011e023804992b201260038049887e012619b8049836601262ea804980be06e2023c581008f257c023c30b008f00cc023c2f7008f19ac023c8bf008f011c024c05b0021011e2c0804792a6011e4af80478066011e07d800c802329ec008c1ef002304f4008c01109b900fe07d803f94f600fe271803f83de00fe09e801185be2a6a007c965001f32cc121400780a6001e003800f92a6003e04d800f9162003e4ac800f917e003e45e800f8022003e2c0800f92be003e185800f801a003e1b6800f801e00fe4ad803f802a00fe00e8aa2801f03ec007c959001f19ac007ca7b001f1904007c4e3001f07bc007c625018d0036040800d8af2003609a800d820e259a003c053000f1604003cc61000f257c003c4cd000f1fec003c509000f2e54003ca0b000f001c006cb65001b36dc006cd99001b17f4006c033001b0424006c14d001b0044006cbe7001b309c006c047001b15e4006c233001b256c006cbff001b05f4006cdc7001b0034007c93d001f0cdc007c1b3001f1754007c0cd001f017c007c32b001f0bf4007c0eb001f0374007c953001f2b14007c965001f32cc007caaf001f3264007c113001f0e64007c4b1001f0e94007c207001f20c4007c1a7001f277c007cca3001f32f4007c00f007f356401fc4590a59003e016800f8ff6003e284800f8ff2003e5c5800f8912003e5fc800f97e6003e41b800f9086003e416800f905e003e420800f945a003e1ac800f994e003e660800f99be003e66d800f895e003e31c800f908a003e005800f8bea003e000800f914a003e1d5800f90e2003e3e4800f9b22003e6c7800f88ba003e1f6800f8f46003e007803f885a00fe1d186e2801b100c006c8b1001b371c006c969001b014c006c581001b3184006c95f001b0044006cc27001b282c006cb95001b00b4006c007001b2d94006c4cd001b1fec006c509001b1fe4006cb8b001b1224006cbf9001b00cc006cbe7001b2fcc006c837001b210c006c82d001b011c006c579001b2ffc006c82f001b2104006ca2d001b0d64006c233001b05f4006c95b001b0204006c639001b2114006c00b001b17d4006c14d001b0424006cdb7001b3664006c5fd001b0c2c006c337001b0124006c949001b3564006c4b1001b254c006cac5001b003401fc831007f044c01fc7ad007f089401fc19d007f0e6401fc3a5007f081c01fc1a7007f277c01fc4e9007f32a401fccdf007f01dc01fc07f007f259c01fcce7007f00fc046c16d011b0cd4046c84d011b036c046c365011b0d4c046c885011b11e4046c23b011b003c046c507011b0e343c2407f92d201fe4a9807f92ca01fe1a8807f86aa01fe18b807f815a01fe054807f828a01fe315807f84d601fe13e812880ef25a403bc05300ef160403bc95f00ef011c03bc03300ef044c03bc95100ef062c03bc57900ef256c03bc22500ef179c03bc30b00ef26e403bc05500ef1e6403bc00300ef186c03bc07700ff259c03fc63d00ff0c5c03fc3f100ff092403fc7a10df50126029804992d2012619b8049916201261858049920e01262e0804990da01261c2804992fa01264b2804992ce01261428049833a0032023c377008f3564023cac5008f254c023c053008f1604023c95f008f03fc023c36d008f03ec023cc61008f282c023cb95008f00b4023c639008f001c023cb65008f1334023c7fb008f1424023c7f9008f2e2c023c489008f2fe4023c011008f309c023c845008f002c023c033008f2f9c023cbf3008f20dc023c843008f20b4023c5f5008f0534023c109008f36dc023cd99008f17f4023c30b008f371c023c08d008f15d4023c93d008f1644023c44f008f011c024c07f0093256c024cbff00931eb4024c7bf009304ac024c545009320bc024c54b00930e64024c0a900932544024c05700932104024c53900930d7c024c3a50093081c024c9670093339c024c117009325ac024c069009300e4024ca2d00932e1c024c1a700930f6c024c1b300930334024c2fd00930374024ca2b0093277c024c885009332cc024c4b1009320c4024c267009304bc024c0890093020c024407f80a601fe2c0807f92be01fe1b6807f811a01fe2c8807f927a01fe6e3807f86ee01fe6ac807f958a01fe4a9807f86e601fe07d807f98c201fe505807f972a01fe016807f8c7201fe003807f96ca01fe266807f8ff601fe284807f8ff201fe5c5807f891201fe5fc807f802201fe613807f908a01fe005807f806601fe5f3807f97e601fe41b807f908601fe416807f8bea01fe6db807f9b3201fe002807f858201fe379807f96ae01fe19b807f873201fe5b6807f836601fe2ea807f8a1a01fe0c0807f830601fe066807f8dc601fe03f80a58322029619580a5885a02965f780a58b06029665980a5870e029622380a59082029605480a5907a029651680a592ce02964ef80a587b6029613385ec808f25a4023c053008f1604023c95f008f0234023c36d008f0c2c023c047014b256c052c015014b0074052c62f014b) (ReplayFast.packedGroup 6 0x16e091805a810b32a4042c4e9010b337c042c84d0109028e41980a390ea2fba042c5fd010b11b4042ccd5010b1a3c042c5a7010b336c042c84b010b0cf4042cd5b010b2184042cd5d010b182c042c3950bd9020e322856080cf12341c1405b8d3218c201cc4a1105900460c580118d320a3a006c957001b254c006c973001b25a4006c05b001b25c4006c00d00232564008c3f90023004401cc0fb0073011c01cc3ad007313c401cc0930071016e01c805b92e2016e006805b92b2016e2c0805b92be016e091805b9392016e2d8805b80be016e1fc805b81d2016e008805b81f6016e34e805b92ba016e0fe805b92b6016e12e805b808e016e30c805b846a016e373805b91de016e481805b91f2016e049805b8842016e1cb805b8d16016e1a3805b8662016e278805b8a7a016e27d805b8656016e315805b8692016e2dc805b8dd6016e17d8090807325c401cc00d0073160401cc95f0073004401cc0fb0073011c01cc6e70073097401cc9590073160401cc69d0073257401cc619007307f401cc23500730fe401cc1010073254401cc0690073102c01cc6eb0073220c226401192e200460088039808e25ca008c011007308c401cc03900af0d1c267403992e600e64b88039801a00e64ac803987f200e6008803992ca00e61e08039889a00e62048039846200e608e8039821a00e602d80398072015e02b854280b7256402dc3f900b7272402dc12300b7044402dc0a300b702b44b340398072016e008805b92e6016e006805b92b2016e4b8805b87f2016e4b2805b8782016e226805b881a016e4ad805b8816016e204805b8236016e1e0805b801a016e4ac805b92e2016e1fc805b8b62016e0ae805b80be016e041805b875e016e051805b8656016e4b3805b8f7e016e0548748802325cc008c97100230034008c95900230fe4008c7c70023016c008c0850023015c008c54b00231344008c95100230044033c96b00cf017c033c0a100cf019c03bc96900ef21b403bc81f00ef038403bc52d00ef27dc03bc5a912cd019e4a88067801a019e4ac806792e2019e1fc806792d6019e3b480678022019e4b4806791f2019e4a48067802a019e49e80678f7e019e293806780d2019e2058067889a019e0338077868e01de19a807789e201de17283fe80cf2544033c11700cf11ec033c22300cf0e0c033c06700ef113c03bc29f00ef0a6c03bc3b700ef022401a405b92d2016e436805b863a016e037805b8126207a01cc58b007325c401cc00d0073256401cc5810073257c01cc3f9007311f401cc951007300e402dc95b00b701dc02dc0ad00b7259c02dc01100b7060c02dc97300b7084c02dc40d00b71e9402dc45700b700ac02d407792e201de006807792b201de2c0807792be01de1fc8077824601de143807792e601de3b48077842601de206807788ae016e226805b839e089a01cc9710073003401cc05b007325a401cc95900730fe401cc47d0073254401cc011007306c401cc06f0073162c01cc86f007300e403bc5cf00ef0a1c03bc72700ef1efc03bc97300ef017c03bc96500ef02a403bc96700ef08fc03bc2c300ef0b9c03bc7c100ef252403bc92300ef152c03bc2ad0f6100e6006803992b200e64b8803992d200e61fc803988fa00e64a8803980de00e62c58039815a00e61d6803992ce00e61fe803992e600e603b8039811a00e64818039929200e60498039927a00e63e780398e4e00e64b280398aba00e6161803980721592046c969011b21bc046c7b1011b0abc1ab407792e201de006807792b201de02d807788fa01de4a88077802201de31780778c1201de1d68077882601de2088077815a01de4b38077852e01de046807780ee0296479854a811b1b2c429407792e601de2098077831601de2c0807792be01de1da80778d2201de0c18077891e01de3d286ce80b725c402dc00d00b7257402dc05b00ef16c403bc9c900ef017c03bc97100ef003403bc95900ef160403bc95f00ef0fe403bc97300ef142c03bc20b0c7d016e006805b82362562029c12300a715741d6402b824600ae2ae83ac80232564008c3f9002316ac4e4400d80a60036458800d801a004607d8011802200ae4ae802b8aa225ca008c00d002303ec008c053002323fc008c953002325c4008c5970023257c008c54b002322fc008c8f9002301dc008c20d00230044015c95b00570014015c05b0057065c015c4bb00572544015c085005707ac015c06f005723f4015c8b100570a54015c575005700ac046c0df011b16f44b3405b92e2016e029805b841a016e006805b81f6016e02d8972802319ac008c011011b016c4b9407780a601de006807781f6058a006c053001b165c006c20d001b254c006c077001b2574006c95f001b00344b9407780a601de2cb80778dde25ca029c96900a7014c03bc95f00ef252c25b40538066014e029807792ba056a029c05300ef160403bc6ef12e5014e019805381f6014e0e08053901e014e01180538bae014e4a880538bbe014e40780538246014e4b8805380de014e1f1805392e6014e04d805387aa014e4ae80538b1e014e2a8805382e6014e21e80538866014e0a9815c809f12e4027c9db147901260c18572808f011c024c95d0093001c024c43f0093013c024c6ef009303ec2a84047800e011e21f804792a6011e18580478b02))))) (q (q (q (ReplayFast.packedGroup 6 0x32640184051818201460638051804a0146600805190720146005805196ca01464ad80518582014621580518192014641680518bea01465c58051891201465f98051905e01464208051945a01461ac805180020146002805192ce0146672805185b2014620780519ab201466e380518b8e0146042805187320292026c581009b029c026c0c1009b0034026c0b1009b25a4026c971009b2574026cc29009b2b14026c0ff009b03dc026c0c7009b03ec026cb95009b36dc026c953009b3664026cb65009b1eb4026c225009b1124026c509009b0334026cd59009b0374026c9ed009b371c026c973009b12c4026c831009b0534026c5fd009b082c026c453009b1ae4026c0df009b0384026c965009b32d4026c04d00a3015c028ca5700a306cc028c1b500a31b64028c40300a300f4028c04b00a30144039c25900e71d9c039c96700e71fbc039c1a300e70b34039c4b500e7109c039caad00e70a34039c7bb00e721c4039cb5700e714bc039c0ab00e72db4039c39900e7148c5154057814e015e0608057809a015e158805792a6015e4b4805781f6015e4ae805792e6015e35c805781be015e070805792ca015e4b8805788a6015e1058057808e015e2fe8057801a015e6db80578962015e6e380579062015e06680579ab2015e0638057804a015e6148057972a015e5b28057958a015e3d680578892015e28480578ff2015e464805797ee015e42280578016015e1128057830e015e0bf80578312015e5ff80578ece015e06480578fde015e0d180578932015e06d8057905a015e25a805799ca015e2fa80578f76015e29780578732015e1d2805796da015e5c6805785e6015e5f98057905e015e4208057945a015e039805780ae1552026c0a7009b0304026c969009b254c026c0fb009b2574026c973009b1ae4026c0df009b0384026c965009b25c4026c453009b082c026c047009b17f4026c00d009b36dc026c4b1009b371c026c831009b0334026cd59009b031c026c025009b30a4026cb95009b2d94026cac5009b1eb4026c449009b1424026c7f9009b2324026cbf7009b2114026c00b009b0894026c0b1009b03fc026c0f7009b2544026c159009b0154026cce5009b039c026c7ef009b1304026c1a3009b1264026c4b5009b1eec026c52f009b0e64026c3a5009b2db4026cb8d009b0bcc026cbf3009b20dc026c843009b20b4026c5f5009b013403ac18700eb071403ac82f00eb210403aca2d00eb01cc03ac3bf00eb100c03ac55500eb0e7403ac17500eb24f403ac06900eb0dbc48a4073818201ce6cc807396ca01ce2918073926201ce19d8073945601ce438807383be01ce5f78073999a2792026c581009b029c026c951009b0154026c95d009b114c026c20b009b0534026ca57009b06cc026c6d9009b078c026c403009b00f4026c4c5009b0cec026c925009b0ffc026c15d009b0d1c026c079009b0984026c383009b0f74026c975009b09b4026c3e5009b0134039c07500e503ae0c480eb813206d2070c0a701c325c4070c45301c3082c070c00d01c31f1c070c0e101d712d4075c95101d71fbc073c76701cf1da4073c18909b5037e07d80df92a6037e08b80df92a2037e07080df92ca037e05380df92a6037e07d80df822e037e4a880df81c2037e08c80df92d2037e4ae80df92e6037e35c80df819a037e00680df844a037e07f80df81ee037e4b880df80a2037e06f80e792ce039e3dd80e78e16039e20787a081c31f1c49b40df814e037e2c080df8182037e4a980df801a037e4b480df844a037e29780df822e037e4a880df9b32037e6db80df81ba037e25880df9b8e037e41880df8232037e4b980df8222037e49880df90e2037e4b880df92ba037e14e80df8282037e5a680df8246037e35c80df88a6037e10580df8bfa037e4f680df819a037e6ac80df8f5a037e61480df958a037e07f80df81ee037e06380df81f6037e5ca80df996a037e02880df92ce037e16680df8c5e037e4d280df878a037e3aa838e80a31604028c0a700a3011c028c14d00a3014406d40dd92e603762c080dd814e03764b480dd92e203764ae80dd829a03764a980dd801a037620b80dd844a037605880dd81fe037607b80dd81f6037606e80df8d72037e3b380df80a2037e0c480df8232057a028c0a700a31604028c35300a30d3c028c95d00a30a74028c45300a3082c028c04700a32594028c76700a3000c028c18900a31d54028c6d900a3127c028c03d00a3012c028c3ff00a325d4028c4db00a30fc4028c05101bf048c06fc14f01bf157406fc96701bf09cc06fc62d01bf095c0b340dd814e03764b480dd92e203764ae80dd8416037622980dd808e03764a980dd801a037620b80dd819a03763f780dd8932037648780dd904a037643180dd92d2037624580dd92ba037622980dd81f6037602b80dd8aaa03761c180dd92861e3a06dc33501b70b0c1c140cd814e03364b880cd801a03364a480cd86d603361f580cd92e6033613780cd88a61fba065c127020902564ab8095812a21a2064c8c901932fdc064c8350193210c064c4a1019330a4064c82f0193282c064c1f117e5028e42180a38942028e61480a39416028a063c0a7018f2f9c063c03317c9028e5c380a28183160463040a78b02257a052c58708b9016e4ac805b8316016e074805b8116) (ReplayFast.packedGroup 6 0x1064b4804192e201064b98041813601064a88041822e010600680418162010607d8041896a010620e8041808201364ad804d8eda0136109804d88ae0136248804d870e013605b804d869e0136054804d839e01364b3804d8fa6025a020c5810083029c020c0c1008325a4020c97100830084020c953008325cc020c09b00830034020c0b100832544020c4b500831074020c0230083309c020c11700830534020c5fd0083031c020cb950083282c020c02d00832fdc020cb6500831334020c7fb00831424020c7f900832e2c020c48900832fcc020c83700832b14020c0ff008303dc020c0fb00831eb4020c2250083234c020c399008302a4020c3a500832db4020cb870083028c020ca2b008320b4020c58300832104020ca2d00830134020c0510083040c020c1c900830bd4020c2ef00830bb4020c57b00832524020cd59008301ec02040518b020146053805181820146010805194160146063805192d201464b88051972a01465b28051899a01463fd80518a1201463fc805197160146244805197e60146562805192a601463d68051873201461d2805196da01465c38051945601462c1805192e6014604d8051801a0146058805192a2014625a8051883a01460118051984e01464208051945a0146016805197ee014641b805181460146416805181f601461128051815201464b38051829a014602380518bfa0146258805181fe014607b80519b6e01466e380519062014602880579292015e6ac80578082015e035854a80a30034028c95300a325a4028c41700a31be4472404d8b020136053804d818201364b4804d92e201364b9804d92a60136010804d813601364a8804d81f60136006804d844a0136054804d92ce013619a804d94160136063804d972a01365b2804d899a01363fd804d8a1201363fc804d97160136244804d97e60136562804d8f5a01361cc804d874a01365b6804d970e0136515804d8b060136058804d896a013620e804d80460136613804d90820136516804d805a01365fb804d906e0136051804d905a01360a6804d8bfa013607f804d81ee01362ba804d809a0146260805186d601466ac805180f60102026c0c1009b029c026c021009b282c026c0c7009b25a4026c971009b2e54026cb65009b1334026c7fb009b1424026c7f9009b2e2c026c489009b2fcc026cac5009b254c026c7ad009b0e64026c3a5009b2db4026cb87009b28ac026c583009b25cc026c09b009b0034026c0b1009b2544026c4b5009b1074026c023009b309c026c841009b28b4026c02d009b2fdc026c837009b028c026c82d009b03ec026c225009b02a4026c5fd009b12c4026c0ff009b03dc026c22b009b1604026c0a7009b0304026cc27009b2544026c117009b0534026c4cd009b2e54026c00d009b36dc026c969009b2d94026c54b009b1514026c741009b209c026c949009b3564026c041009b371c026c06b106100f62028a188047029c011c117004725cc011c20b0047114c011c0eb0047115c011c4c100470d3c011c767004710140344021814e008607f802181ee008607d802192d200864b88021801a00864a9802192ba0086010802392b2008e03780238cc2008e0e08023901e008e148802392a2008e011803d824600f62ef803d807a01364ad804d819a0136041804d92e60136023804d94ae013602680518ebe12d2026c967009b2544026c7c7009b0854026c965009b01c4026c261009b0b0c026c013009b05943cb403d814e00f607d803d804200f64ac803d8cc200f6407803d824600f64b4803d801a00f6148803d838200f64ae803d81fe00f607b803d807a01364b9804d814e0136011804d92a601364b4804d92e20136006804d810e013625a804d833e013633c83d0807b029c01ec021007b256401ec1c1007b008c01ec0fb007b25c401ec06f007b257401ec973007b114c01eca57007b163c01ec555007b07343a94021804225ca01bc00d006f16144874031868e00c6198803185460ffa010c0a700432574010c04d0043256c010c205004305fc010c00d004302c4010c9710043254c010c4530043295c010c6d900430084018c0a7006300f4018c95b00630814018c17f006303fc018c0f700630d4c018c7330063076c018c03700630184018c4050e8d00862c08021818200860538021896200864ae802192b600860bf802194ae0086102802188a6008636c8021807a00866008021972a0086063802196ca00861608021885600860648021905a00861cf802182f600860068021816200866148021958a008607d80219b6e00864b48021898200860d180218932008620e80218836008628e80218f3a00863a3802181ae0086025802181a20086201802181aa008626f8021893e00861958021884e00860b38021924a00860b480218a1200861ff8021828600865c580218c5e00860ed802186e200865ab8021999a0086244802196da00865f98021970e0086417802194560086420802197de008651680218a5200861ac8021907a008666e802193be0086274802199b20086257802180a200860108031929200c63e080628043029c010c0c10043011c010c5fd00430b04010c0ff004303dc010c0c700432e54010c00d004336dc010cb6500433564010c3830043036c010c2c7004332cc010cdc700430084018c8310063)) (q (ReplayFast.packedGroup 6 0x20bc007c841001f28b4007c359001f0094007c02d001f2fdc007c845001f002c007c5f5001f3664007c0fb001f0834007c0b3001f22fc007c00d001f1394007c06b001f0bc4007c6b1001f215c007c8c1001f2d5c007c949001f2db4007cd59001f12c4007c1a7001f294c007c9df001f21c4007c4e9001f32a4007c00f00e72914039c45d00e71e8c039c42d00e71b8c039c50d00e711ac039c01900e71e64039c22900e727dc039c96700e73394039c51500e70a94039c25300e71d14039ca3d12a501ae4ae806b8a4201ae203806b831a271a031c58100c703ec031c7f712e50186090844a80af21a44b4405192ce014619a86d2808336dc0064021814e00860108041808201462bc89728083254c020c02100830104028c05100af257402bc95b00af1d9402bc96900af003402bc4b500af234c02bc0cb00af254402bc11700af25cc02bc97100af011c02bc05700c3259c030c05d00c3241c030c417026501764a8805d866a017601e805d929201763d5805d8a3201761bd805d8e9e01763b4805d8ece017614f805d8536017650a84da80af25a402bc97100af254c02bc04100af256c02bc97300af011c02bc5fd00af008402bc05100af257402bc76500af003402bc4b500af234c02bc4b100af089402bc7ad00af2ffc02bca0b00af309c02bcb9500af36dc02bc35500af02a402bc0ad00af0e1402bc62b00af097402bc26b00af0a8402bc90700af184c02bc52100af371c02bcd5900af0bec02bc83100af2b1402bc07f00af015c02ec05d00c30dec030c09300c30b0c030c40500c302bc030c85500c3000c1f8405d868e017619a875880af030402bc0c700af366402bc96900af2d9402bc56b00af1de402bc8ab00af1dc402bc33100af364402bc5f10a690146026897280830084020c04100a32574028c973009b16043774041814e01064a98041804201064b88041834201064b3804186aa01063e080418f6601063dd804186160106221804181b2010618b8041879a01061968041868e01060408041800601061c0804192e601063b38041891a027a010c0a700431604010c0c10043254c010c041004303ec010c021009b0ac4026c1ef009b0b24026c973009b25a4026c14d009b17f4026c4b1009b031c026cb95009b282c026c02d009b2fdc026c025009b2d94026c4cd009b1fec026c509009b1fe4026cb8b009b1224026cbf3009b20dc026c4a3009b002c026cac5009b0034026cdb7009b3664026cdc7009b20c4026c04d00a31bcc028c39900a30e94028cb6d00a32e1c028c0a300a328ac028c82d00a32fbc028c58300a317d4028c05100af0c1402bc0ad00af023c02bc95b00af300402bc5c500af177402bcd5900af0b0402bc80100af21a402bc50d00af125402bc87100af1b8c02bc49300af14cc02bca2d00af10b402bc9df00af1a8c02bc35900af1e8c02bcca900af309c5434051818201462c08051814e0146010805194160146063805192d201464b88051972a01465b28051899a01463fd80518a1201463fc805197160146244805197e60146562805192a60146020805181f60146158805183de01464b98051813601460a68051809a01463798051873201461d2805196da01465c38051945601462c1805197de0146016805197ee014641b8051814601464168051801a01466db8051896201466e3805190620146037805189360146164805192ce014607a805180ae014653580518b1e01462018051984e01464428051908201462948051945a0146028805d8592017609c805d856201760f7805d801a01764ad805d8176017625a805d91a6032a02bc0a700af160402bc0c100af008402bc0fb00af25a402bc97100af254c02bc04100af01bc02bc97300af026c02bc96700af03d402bc0c700af2e5402bca0b00af00b402bcbf700af2d9402bc4cd00af1fec02bc50900af1fe402bcb8b00af122402bcbf300af20dc02bcac500af0ac402bc1ef00af053402bc04d00af1bcc02bc39900af0e9402bcb6d00af028c02bc82d00af2e1c02bca2b00af160c02bcbef00af003402bcdb700af12c402bcdc700af20c402bc2c900af04e402bc49b00af0f6c02bc88500af14a402bc49500af28b402bc05100af256c02bc0bb00af12d402bc8d3019501460538051818201460638051972a01465058051805a01465fb8051804a01465b28051899a01463fd80518a1201463fc805197160146244805197e6014641b80518946014600580518bea01460068051816201462fe805192d201463a98051819601462998051824e014619b80518712014642b80518c2e01463518051867601461658051984e014636180518302014608780519ab2014641e80518366014602e805193be01462028051841e0146274800e809b0b24026c1e5009b25a4026c971009b01bc026c973009b011c026c00d009b02e4026c0c3009b1144026c34b009b0c84026c0f1009b1554026c04d00a3259c028c29300a32a4c028c29101690136053804d83960136158804d92e601364b4804d860a013609b804d815a0136047804d853201364ad804d84c201362ee804d87ba0136109804d8e0e01364a1804d87be01360d1804d874e0fba020c021008325c4020c9730083026c020c0fb00830104026c0a7009b254c026c7b3009b03b406240418b02010605380418042) (q (ReplayFast.packedGroup 6 0x21c4018c0db0063068c018c49900630cec018c4270063078c018c1c70063129c018c1fb00631d3c018c25f006102560538095841625ca049c95301271eec049c5450127181403d4087814e021e0428087841625ca042c581010b029c042c957010b0134042c021010b00cc042c237010b08d4042c155010b0544042c157010b03ec042c1b3010b1c9c042c189010b25cc042c219010b011c042c453010b1ae4042c50b010b0f4c042c32b010b0dbc48c404d92e60136458804d809a255a041c96501070154041c06901070bf4041c9150107034c517406192b2018631480618e7e0186030833a801b00344874081801a242203fc00d120d01ee006890a809f013c4ad4079819e255a01ec33f0079007e00f866a80170304005c4a3001501d60608075908a002a039c7fb0a1100e6060803880d70304555406381822a5202bc0c1146900fe458803f800e1752009c95700270d5413a400f800e18ca004c0a7001311a4004c6e7132d001e4ab800792e6001e053800780e6001e007800792e2001e45f8007917a001e03180078026001e2e180078cb2001e004800792d2001e4ad8007800e00fe09e803f80ae00fe312803f938e00fe48d803f85be00fe276803f89ba00fe42b803f80d600fe536803f81f600fe01f8075861601d64fb84fc80af033c02bc1ef00af13ec02bc06b00af03ec02bc34700af0c7c02bc3c700af0c2c02bc37b00af12cc4b3403f801a00fe2bf803f8f3e00fe40f803f888600fe34d803f8d5a00fe4e3803f931600fe22a803f939e00fe03a8908800f029c003c971000f003c003c013000f0024003c95b000f01cc003c969000f22fc003c8bd000f0034003c007007f015c01fc03f00f315fc03cc2cb00f3207c03cc821086d015e412805790da015e42b80578916033a01fc0a7007f030401fcd59007f17f401fc971007f003401fc007007f22fc01fc5c7007f01cc01fcb95007f003c01fc013007f002401fcbff007f07a401fc4cd007f1fec01fc509007f172c01fcb65007f1fe401fc0c9007f20b401fc063007f309c01fca0b007f2e2c01fc489007f2fcc01fc82f007f210401fca2d007f0d6401fc025007f00b401fcbf7007f211401fc00b007f17d401fcd99007f256c01fc8bd007f170c01fc057007f175c01fc951007f25a401fc079007f01c401fc355007f13c401fc81f007f27dc01fc4b1007f00fc03dcac500f7294c03dca1100f70e6403dc87100f71e5c03dc3a500f7081c03dc01b075101e60068079800e01e64ad8079819e01e6035807992a601e63d98079884a01e62f28079849e207a009c01300f301cc03cc00f00f322f403cc3ad00f30d5403cc4bd00f3254403cc74b00f301c403cc97100f3014403cc96500f3003403cca111181004e053801392e2004e0398013801e004e45e8013801a004e10680138766004e1918013875a004e3a580138c5e004e25e801392d2004e1aa80138712004e53680139182004e42b80138c2e004e4a8801392ce004e4fb80138616004e47580138f3e004e4e0801387b2004e34d80138ca2004e1f080138352004e03a801389fa004e1c1801381f6004e508801381fe004e07b801386a6004e2ef801392ca004e3358013802601e64ad807982f604b203ac00d00eb121403ac81500eb20741ff407392ba018e4588063809a25ca007c8b1001f003c031c95d00c725cc026c551009b03ec026400f92e2003e0078063929225a2007c0c1001f07a4007ca0b001f2e54007c02d001f2fdc007c4cd001f1fec007c509001f23dc007c8bf001f22f4007c00d001f0094007c8b1001f3564007c00f00c7259c031cce700c70cd4031c07500c725a4031cd9900c70f6c031c3d900c70c8c031c97300c712c4031c86900c7001c031c5fd00c71abc031ca5300c7309c031c87100c72114031c00b00c7018c039c5cb00e72d94039c01500e72214039c7f900e72d5c039cb8b00e72db4039c48900e72e1c039cbf300e728ac039c83700e72fbc039c84300e720cc039c82d00e72104039c5f500e728b4039c03f00e70a4c039cccd00e70a94039c9df00e714a441e403f807e0dea031c97300c7075418a400f86aa003e1d6800f86aa003e47b800f9162003e2e5800f8cb2003e5b2800f8c56003e4b9800f802a003e03c800f81f6003e026800f80e6003e1a3800f8ace003e031800e80e70304039c5cb00e725a4039c97300e722f4039c8e700e70d54039c22100e71964039c8b100e70054039c07900e703ec039c04d00e7309c039c00d00e7001c039c8f700e70254039cd9900e712c4039ca5300e721c4039c5fd00e718ac039cb9500e7282c039c4cd00e71fec039c50900e72364039c41500e72d5c039cb6500e72db4039cb8700e728ac039c34100e73564039c8f500e722fc039c1e900e715ac039c51500e70244039c31300e7326c039c95300e702ac039c26b00e70a84039c31700e728f4039c073196901e61aa830480eb22c45354073800a01ce2c487ca80db184c036c60900db25a4036c96500db086c036c71300db0c74036406b801a01ae42b806b91a62422007c0c1001f22f4007c969001f2574007c323001f21a4007c0bf001f17f4007cb95001f1334007c7fb001f1424007c95b001f1d0c007c1e9001f2ffc007c0c9001f20b4007cc27001f282c007cb8b001f1224007cbf3001f) (ReplayFast.packedGroup 6 0x173c014c2870053040c014c1b300530264014c0a1005306fc014c1810053012c014c3a1005303ec014c389005321bc014c07900530d04014c973005303f4014c4c90053013c014c67f00531b24014c6cb0053152c014c43100530c2c014c7c10053222c014c0291525013e17a802e80270134009c9570027000c009c0ad0027004c027c123009f013c029c35500a706cc029c1bf00a7012c029c0fb0609013e001804f92ae013e026804f815a013e2c6804f8246013e081804f8612013e0518444809b00344ae40038006255a022c86f12d1000e02980039162000e1f18003801a000e4ae80038126000e027800392e6000e023800380f6000e0018045880a0116026804588de011619b804588fa01164a88045816a01164b3804592d2011602e804581f6011602280b192b602c653d80b1817e02c646a80b1827a02c605b80b1816203062db80c19316021205fc6750a9502de16f84d48163256c058c157016316d4058c6ff01631ffc058c681016319d4058c67d0163181c058c0ef0ad101164b98045883a01160028045816201160438045816e011653d804582aa011602280bf88ae0caa05ac58d016b234c05ac8d1016b256c05ac0a9016b03ec057404f8006013e029804f9162013e1f1804f801a013e4ae804f809a013e3d9804f91da013e23e804f817e013e05a804f8bf6013e4b3804f862e013e054804f809e030607d80c1815e25ca001c053000722c4001c3e300070034001c95d0007024c001c40500070134001c4750007209c001c7c700072594001c7c100071ecc001c00d00072574001c3e3000711f4001c0b50007259c001c317000702a4001c32d000703ec001c0030bc102fe1d680bf86aa02fe05a8966812721ac049c85f0127180c3a540539162014e4ab8020809b0134029c8b100a7014c049c02112ad014e4378968809b0134029c00d12b9013602680538f76014e458805392ae014e01080538c66014e23e8053904e014e4a8805380f6014e4b9805380a6024e04980bf810e02fe4ad80bf91a602fe2c680bf92ce02fe4b480bf808e02fe08b805c80a71eec029c8b100a7255c029c02100a701ec029c41d00a718cc029c97300a711f4029c95100a7209c029c01700a711bc029c17300a711d4029c4c100a71274029c3bb00a725a4029c94900a7011c029c45700a70d3c029c053017f259c05fc0bf01830da402540bf8f7602fe1bc80bf86f602fe07d80bf8f9e02fe39380bf80c202fe0bb83c880a7011c029c2b300a702fc029c0a900a7250c029c0fb00a71dfc1bd404d8f7601361bc804d8566013615b804d916201364ab804d80420136319804d809a014e0f38053802e014e41380538f9e014e2ab805392e6014e4b3805392d2014e4a4805388fa014e023805392a2014e393805392ca014e02980c181b603063b380c18ed2030630d81b4817f103c05fc8b1017f1c2405fc7a10f7502e6494869a814f061c053c115036501f62c0807c8087010c05340b7890e029a05ac0ed014d02ce2c0837c803b007405340338066029a058c5810ed902be2c081fc815703044ef40a58b021fda051c6e7014d01060208830813f030422e409b82f6029a04bc0ff014d025607b80a6812708ac05340878426029a042c581046d01362c082328097160411a4037866200de202824480632564018c00707c5008e3d9802391aa0202006c957001b0034011c9590047001c011c3e3004100364b4800d814e00364a9800d809a00364ab800d80420036011800d80620036437800d801a00de03f803792e600de20e803784de00de08580378f8200de3dd803788a600de260803786c600de2aa80378d72012a018c5810063029c018c95b00630e7c018c17f00630554018c14900630544018c96900630f44018c41d006d008e2c08023814e008e4a9802392ae008e02680238042008e22c8023804600c64ad8031980200c61608031840a00c61cf803182fe00c61178031810a00c60aa8031829200c60a8803181f600c62028031880600c64b4803187a200c62c280318e4e00c620e8031812600c603d80318f6600c2011c5810047029c011c4590047254c011c95700470134011c021004700cc011c08700471014011c40300470254011c235004703ec011c04b00471eec011c09300471d8c011c41d0047008c4a8404b8b02012e053804b92a6012e026804b92ae012e010804b846e012e4b4804b8292012e0aa804b82a2012e2c2804b8096025e0ab8097846a025e07d809792e6025e0708097808e025e245809788a6025e2f580978062025e5ff8097800a025e0bf809781fa025e19680978bca025e30080978006025e52b80978c5e025e3b380978346059a025c7b30097235403d40318b0200c60538031996a00c64b2803192ae00c60268031804200c611b803182ae00c64b98031808e00c6245803188a600c64b48031829200c60aa803182a200c62c280319b3200c611a803181f600c60198031972a00c62f280318062012e52b804b836a012e36c804b898a012e025809787fe025e3b38097868e025e06d80978346025e24c80978706025e4b3809782ce025e3bf80978c5a025e2e7894280630104018c0c1006330a4018c55f006312c4018cdc7006320c4018c9730063114c018c5fd00633564018c0c70063061c018c189006324c4018c7670063)))) (q (q (ReplayFast.packedGroup 6 0x4f4013c19b004f1894013c023004f275c013ca81004f1dcc013c0e3004f22ec013ca7b09ed008e002802392ae008e0108023800e008e4ac80238006008e006802392ba008e4b380239382008e4ee80238052008e3e3802389961512009c9670027103c4b0400f95722562002c005001f2564007c00f12ad004600f862a800b255c002c04d000b0014008c98b0023004c008c95b0023028c008c47d00232544008c003002325a4008c01100472524011c033004725cc011c049004724f4011c07d00471c9c011c965004700ac011c03700471244011c20f00470e1c062401192d200464ab8011809a00460228011800a00464c58011802600464ad80118146004623e801192a200460d88011800600463d880118066004640f80118ae600464fb8011830600460c0801180fa0046393801192ca004601b801192e600460238011817200463b380119526004647180118f820a9a002c013000b000c002c005002300544b94005802600164ad800580060016002801188b60046008802382d6008e49980238066022a008c34700230134008c957002311f4008c9510023004c008c95b0023000c008c62b00230eb4008c6150023048c008c5cb002313ac008c1b300230e24008c181002324cc008c3a10023052c008c967002302a4008c387002325cc008c3af09210016009800592b600160028011804e004607d8011815e25ca002c04d000b255c002c013000b256c002c003000b0d54002c967000b0014008c957002311f4008c95100230bb4008c2f10023008c008c74b0023048c008c5cb002303a4008c2cf132d00164ab800586aa00164b3800587b600161ec800592d20016026800583620016009800592b60016001800590b600160028011824600462e5801189d600460d98011871226f2002c81f000b1e7c002c2af000b255c002c355000b259c002c411000b0134002c47d000b2544002c013000b256c002c0050023000c008c62f00231824008c03300230b3c008c011005f00bc029c19b00a7206c029c18d069900be2db802f88aa00ba027c18b009f1a64045402981f600a60c68029809e012a011c455005d007e051801f8d2a0472009cb9500270134009c9570027282c009c02d00271334009c07300271d0c009cb8b00271224009cbf9002718e4009c02900272ffc009c8350027002c009c5eb00272d5c009c7ad00272b14009c3990027081c009cb87002728ac009cbf5002720bc009c039002717d4009c013003f259c00fc969003f11f400fc951003f06c400fc9c1003f339c00fc003003f21bc00fc01f0047048c011c5cb0047173c011cbe7004721a4011c973004712c4011cbef00472004011c063004700f4011c79f00470234011c02300a7014c02ec06700bb18ac02ec07900bb185402ec8d300bb0174040c08101271eec049c53f0795019e4ab80678c4a019e27a806780ba019e18c80678a16271a02ec5cf00bb13ac02ec51300bb234c02ec68900bb276c3434053912a014e4468340804721bc011c02300a7255c029c19b00a7110c029c7bb00a70204029c8d300a701e4029c34100a722342a4403d97ce00f66cc803d92d200f64e0803d929200f66ac803d9b8e00f6357803d808e00f62fe803d808200f60d3803d807a014e43880538156014e1528053999a014e14980539526014e04c85d4803f013400fc957003f004c00fc967003f25a400fc47d003f254400fc9c1003f0ecc00fc3ad003f18bc00fc411003f182400fc053003f024c00fc01f00bb04f402ec19b00bb0d3402ec72700bb206c02ec05900bb019c046401f809a007e029801f8126007e00f805d8006017602e80a78316022a049c0fb009501764ab805d809a0176009805d92ce01764b4805d8c5e0176304805d875a0176209805d8766017623e805d92a201764e0805d8e4e01764b2805d80aa0176033805d811a017602e8093852e0b12033c95100cf259c033c96500cf08fc033c94900cf25cc033c04700cf0b0c033c03700cf1574033c3b115250176026805d92ae0176009805d92ce01764b4805d88fa01764a8805d90de0176393805d92ca017602a805d847e0176001805d8c5e017602e80678c12019e1d680678826019e20880678766019e00f806787b6019e4e08067915a019e046806793ee019e14b80679036019e2a580678d96019e18580678b6e019e053818e80bb11540174053809a014e00f80538026014e4b380538006014e029805d809e017622a802e80a7255c029c04d00a7004c029c96700a725a4029c62f00a71824029c3ad00a72704029c00300a70634029c13d00a7066c029c13900a71c9c029c0bb00a71524029c96500a725cc029c08d00a72524029c02f00a70b0c029c04700cd013e4c5804f8116013e0c5804f83c216da014c3370053004c014c967005325a4014c04d0053255c014c1b1005300a4027c62f009f1854027c85b009f000c027c47d009f2544027c01f009f0014027c9c1009f06cc027c5d5009f060c027c1bf009f0604027c0a1009f012c027c3a1009f03ec027c389009f0394027c521009f2594027c973009f013c029ca7b00a7152c029c8bb00a71a1403d404f8616013e3e0804f85862a4a014c00500530134014c9570053004c014c967005325a4014c47d00532544014c1b100532704014c0030053048c014c5cb0053) (q (ReplayFast.packedGroup 6 0x1f1c00cc07b003302d400cc9670033099c00cc0db1965004e4b4801390de004e00280139ab2004e2fe801392ae004e6cc801389d2004e654801388da004e66f8013948a004e66d801390e2004e2578013955a004e1b080138b9e004e3e3801389b2004e303801380f6004e3408128801f22c4007c957001f0f8c007c95b001f25a4007c47d001f2544007c86f001f0014007cd59001f17f4007cd99001f1b14007cb95001f282c007c02d001f2fdc007c025001f2ffc007c835001f002c007c4cd001f01cc007c743001f2e2c007c489001f2fcc007c82f001f00e4007c5f5001f17ac007cb57001f1eb4007c403001f1014007c017001f0cac007c00d001f309c007c057001f0d64007c019001f003c009c463002711ac009c42d002724c4009c20700271e8c009c8710027069c009c09f002702ac528400f8032003e5628480800b1f04002c94900fd000e0018005800a003e006800f92ba003e4ab800f8042003e003800f8056003e009800f803e003e007801d8d560076356801d93ba007607c806e801f000c007c005001f255c007c021001f001c007c013001f008c007c01f001f00ac007c00d001f2574007c3ad001f101c007c2f9001f25cc007c00f003b259c00ec027003b029400ec087003b03ec00ec07d003b02a400ec305003b1ecc00ec0150039009e30a80278c12009e306802792d2009e4ad802791a6009e2ed80278d16009e34680278152009e29380278a62009e04880278542009e1f880278ee20192007c005001f255c007c00d001f2574007c021001f101c007c973001f011c007c007001f2564007c337001f00fc007c003001f06cc007c05f001f0e24007c013001f007c007c965001f00ac007c9c1001f0b0c007c3a1001f2774007c00f004f16dc013c1ad004f0de4013c2d5004f13e4549402392ca008e4ac802380e2008e158802386aa008e4a8802392ce008e19b802380aa008e11f802387b2008e1ed80238586008e0d98023806a008e0448023813a0c3200fc965003f001c00fc959003f003400fc95d003f255c00fc98b003f028c00fc04b003f021400fc06f003f0cdc00fc095003f025c00fc09b003f00fc00fc1b3003f017c00fc023003f007c013c071004f0ac4013c355004f2544013c967004f0154013c23f004f0f64013c2c3004f15d4013c035004f04fc013c089004f0274041402392ca008e4ab80238c56008e299802380e2008e1aa802392a2008e4b3802380aa008e11f802387b2008e1618023806a008e15480238112008e01d8023868a0e82009c00d00272574009c0230027004c013c01f0c55004e01180138c56004e01180138006004e006801392ba004e009802788b6158a009c00500270034009c95d0027255c009c023002725a4009c351002721b4009c7c70027000c009c0210027001c009c02b002716dc009c19b0027009c009c0fb00270974009c3ad0027048c009c407002700fc009c1b3002725cc009c05f0027011c009c0a500270c74009c06d002706b4009c2290025009e0028027801a009e4ae80278006009e4ab80278042009e00380278056009e2db80278046009e267802785aa009e0d68027827a009e3e3802794f6009e4b98027802a009e02183ac80470014011c957004725a4011c35100471f1c011c00300470084011c007004700ac011c95900470034011c95d00470d54011c4f100472774011c0290047009c011c023005f2574017c5b7005f066c017c13d005f1aac017c609005f25a4017c86d005f10d4017c773005f1f2c017c81f005f265c017c973005f0054017c8bb14f5009e0018027800a009e006802792ba009e4ab80278042009e003802792b2009e278802793ba009e014802786aa009e0158027804e00be600802f8b4a2ffa015c9590057255c015c00d00572574015c05b005709c42b74027800a009e4ab80278042009e003802792b2009e158802792a2009e0018027801a009e4ae802792d2009e4b380279382009e4ee80278052009e6138027818e009e5ca802796ca009e266802780e6009e3fc80279416009e5c580278912009e5f9802787b2009e1ed8027910a009e5ab802796da009e5c380279456009e5f780279066009e02b802799ce009e1a88027804a009e464802797ee009e03a8027906e009e03580278bea009e013802b805600be352802f8c4a00be011802f805e00de128821c805f2564017c117005f0034017c95d005f255c017cb95005f25a4017c9d7005f1f2c017ca81005f1dcc017c1f5005f038c017c973005f12c4017c89f005f363c01e402b800a00ae4ab802b804200ae003802b92b200ae006802b984e00ae5b2802b92ba00ae505802b899a00ae5ca802b818e00ae4b3802b87b200ae1ed802b910a00ae039802b96ae00ae5b6802b970e00ae515802b97de00ae001802b856200ae4a8802b92d600ae04c802b814200ae08b802b8ff200ae5c5802b891200ae5f9802b906600ae02b802b99ce00ae012802b919200ae5fb802b80ea00ae41b802b80d600ae2fa802b8d2a00ae317802b85f200ae1ed802b92b200ae4b4802b92e600ae258802b808e00ae556802b807a01da013c005004f255c013c021004f001c013c959004f000c013c00d004f2574013c969004f259c013c9c1004f2774013c029004f0d44013c7c7004f16dc013c6ab004f) (ReplayFast.packedGroup 5 0x2e3e3800b8002002e001800b801a002e4b4800b92ae002e1a8800b8042002e234800b8056002e005800f81f6003e135800f8052003e1d6800f8146003e17c800f8d56003e4cb800f80da003e023897280170004005c9570017000c005c06f0b2100264368968800b002c002c25d000b0024002c951000b0004002c003000b255c002c08f000b0014277400b8016003e4ac800f801e255a005c00900172544005c957001711f4005c02100170004005c2b1001700cc005c003001711dc005c49b001702cc005c0fb0017028c005c019001704044b94009800600264ab80098016002601080098012004e3d3801389e20eb2004c00b0013000c004c95700130084004c47700130be4004c00900270974009c08f002713e4009c07100a10026009800980160026000800992ae00260108009805600264b9800980020026009800992b20026001800988d200264b58009801a00260238009830a00263b4800980d2002606d8009870e00264b380098152002607d80098012005e0518017814a005e01386aa8017255c005c01300170004005c0030017005c005c00b0023255c008c3ad002318ac008c615002313ac008c9590023004400dc04f0037111400cc0b30033021c4b94017868e1642009c957001f001c007c021001f00cc018400b89e211ca002c50512cd00064ab8001800200164588020800325cc000c001000b21bc4b4400192ae0006458800180020016057800581f6001600780058016001603d8005816a00164b38005916200161f1800580f6001620e8005815e001607d8005810e00162018005880a001600b80058006001602380058ec6001607980058a8a00164a8800589b2001602c80058dfe00164b280058586001611f80058556001613c8005832a00160098005800a25a2009c23f0027083c009c0db002702f4009c13100270184009c8910027113c24e400f8006003e3e3800f8f66003e3dd800f92ca003e2f2800f80de11ca005c00301e10006001800181e2000625880018002002e6e380408003003c000c8b10003255c000c3e3000325a4000c86f00030014000c34f000302f4000c95b000311f4000cd59000317f4000c04700033664000c6c500032e54000ca0b000300b4000cbf700030094000cbff000320d4000c00b00031334000c07300031d0c000cb8b00031224000cbf3000320bc000c039000317d4000c5eb00032d5c000c7ad0003100c000c40500030034000cc270003015c000c35900030004009cac500270e64009c2070027069c009c0ab002732a4009c0130033027c00cc7a3003310b400cc4810033006c00cc931003321c400cc3930033))) (q (ReplayFast.packedGroup 2 0x2594001c72700070014001c9650007002c001c4d9000700cc001c7c700070004001c003001f0044007c00f02510046014801189e205e2007c26b001f2594007c351001f1364007c009001f1f1c007c171001f0eb4007c62b001f0044007c21b001f04ec007c2d30a49002e002800b92ca002e004800b8066) (q (ReplayFast.packedGroup 1 0x6002800192ca000600480018f8e000600080038006001e4ac8007800e002e3b2800b80fe002e00a8972800725a4001c9570007002c001c0050007) (ReplayFast.packedGroup 0 0x254c000c97100030004001c00d12b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5200100000000000110100000010000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5200100000000000110100000010000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x5200100000000000110100000010000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 148, 176, 184, 188, 236, 249, 252, 254] 0x5200100000000000110100000010000100010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
