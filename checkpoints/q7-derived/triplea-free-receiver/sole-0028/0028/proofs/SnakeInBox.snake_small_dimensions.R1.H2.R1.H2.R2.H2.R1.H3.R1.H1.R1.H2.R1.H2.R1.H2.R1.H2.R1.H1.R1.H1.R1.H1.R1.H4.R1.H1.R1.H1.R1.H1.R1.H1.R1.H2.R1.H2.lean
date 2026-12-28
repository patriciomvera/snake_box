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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5651b83d594720f5651683d5945e0f5650f83d594160f5650283d59316281a1e4c3c907ab0f3c1eac3d307ab00841eac3d107ab0f341eacae907ab2b141eacacf07ab29841eaca7307ab2a0c1eaca9307ab2aa41eacabf07ab2a6c551402180420f561e88a94804300841eac3cd150900861e98021804229d21e9c3cf07a70f4c53243cf879e0f561cc8a4e879f0f2c1e7c3cf14790f2e1cb83cb879628821cbca19072f0e5c50d43c987920f565628ad087930f241eac3d307ab00841eac3d107ab0f341eac39907ab2b041eacac307ab2ac41eac3d507af293c1ebca6507af29d41ebca8507af2a541ebca9b154d0f561e783d587960f5651d83d5947a0f5651783d594420f560b98a1a87930f241eac3d107ab0f341eac02107ab0f4c1eac39907ab0f3c1eac3cb07ab0f1c1eacaab07ab2ab41eaca9907ab2a541eaca8507ab29d41eaca6307ab29941eaca5707ab293c1eaca3b07ab28f41eaca2d07ab288c1eac02507ab281450543d387320f4e1e98a50873329141ccc399148d0f261e883c987922a5a1e8ca8907a3000c54543c9879a0f261e48a86879b29e41e6c39b14f50f2601083c9879229da010c3d700430f4c010ca67004329a4010ca5700432944010ca450043008452343c987920f361eb8a6a87930f341e4c3c914a90f361e883cd879a290a1e8c3d507a30f4451543d587c20f561ea8a1687c3379c1f0cde514050f5e1e483d787a6294a1e4c3cd07930f2452043cd87a20f361e68a2887a30f541e8c3d114290f566f283d59bc628021e9c3c907a70f3c51f43c9879a0f261e48a26879b0f441e6c3cd14250f466f183d19bc227fa1e7c3c9079f0f2c51243c9879a0f261e48a10879b37841e6cddf13f90f2e1e483cb878e283a1e4cddf079337744fd43c79bba0f1e6ed89f887870f0c6d243c59b460f0e4b58da08017002c64243bb8016320a1d8c00b19010ebe0058c7e875b002c63e43ab98f6002e4b08c7880130024005c9cd00150ea600483a99396002a003c009000f27240054005800a001e4e38006874f00141d3c9c5000d0e9600283a59386001a1d1c009074726bc0054003800a000e4d2800680030004001c9a100050e8600083a1933e000a1cfc001073f2674001439b80020e6e4cd8002873300041ccc99700050e5e00083979326000a1cac96d072b258c4bf439392d60e4e4b0897c8723258c1c8c96d12f50e3e4b0838f92d625e21c6c88500150e2e441800a87132204005438790fe002a1bac87d00150dae43d800a86cb21440054361909e002a1afc84d00150d76425800a86af21240054343908e002a196c84300150c7e420800a863b20f4005431b9076002a18cc83900150c5e41b800a862b20d400543139066002a188c00b062320c4004430f80160c3e4178008861b002c186c82d00110c1e00583079056002217dc00b05f720a400442f980160be6413800885ef1f7c00342f58fba001a179c7d9000d0bc63eb800685df1f5400342ed8fa6001a175c7d1000d0ba63e7800685cb1eb400342e38f56001a170c7a9000d0b7e3d3800685bb1e9400342db8f46001a16cc79f000d0b5e3ce800685ab1e6c00342d38f32001a168c797000d0b3e00382cf8f2a0012166c007059b1e4400242c7800e0b1e3c780048573001c15cc78d00090ade00382b78f16001215ac76f00050ace3b6800285631dac00142af8ed2000a156c76700050a863b28002853f18f4001429d8c72000a14dc63700050a5e31a8002852716f4005428b8b76002a140c5b9001509f62db800a84df16d4005426d8b66002a134c5b10015099e2d7800a84b3164c00142278b22000a104c58f0005081e2c6800283ef162c00141f58a3e001a0f9c51d000d07be28d800683c7146400341cf8a2e001a0e6c5110005072e28680028393142c00141c589de000a0e0c4eb000506be27480028337139c001419789ca000a0cac4c50005063e261800282ef13040014175897a000a0b9c4bb000505c61eb800882df0f54004416d87a600220b2c3d10011058e1e5800882a70f240044143878e0022086c3b10011042e1d7800882130eb4004410787560022082c3a70011040e1d2800881eb0e8c00440f387360022078c399001103be1cb800881db0e5400440eb8726002206ec00901bb0e4400540db8012036e1c6800a81a70024069c38b0015034600480d18712002a066c009019b0e1c00540cb863e0012061c31d000902f618d800481770c6400240b3862e0012058c315000902be1898004815b0c3c00240a985f60012049c2f90009024617b8004811f0bd4002408d85e60012045c2f1000902261778004810f0bb4002408585d60012041c2e900090206172800480ff0b8c002407d85c2001203dc2df000901e616e800480ef001403bc2db000d01d6002807585b2001a039c00500e70b5c003406d800a01b616a800680cf0014033c2d1000d019615b800080c70acc000406182ea000202fc17100010176086800880a70424004404f820e0022025c105001101260818008808f03d4000404581de0002021c0ed000101060498004807f0244002403d8116001201dc089000900de04380048063020c002402d81020012014c07d0001009e03280008047018c000402180c2000200fc05f00010076023800080370114000401780860002008c03f0001) (ReplayFast.packedGroup 6 0x1c864ae87218326075a38fc95b0e3f00dc38fc02d03ad1c762e586268e3707f44ae471780e21aca38ac9410e2b233438ac6bf12711c2e19c84768e13259c384c2c30dfb08fc15146f590da241a379c0df12a91ba62e486e98c9219b2367c95b0d9f1904367c6cf0d1909c613889648dcb2554372c5830dcb275c2c346e391221b8e444839483ab07544ad46e191461b8645283948bc7154c2f1c55b12ed16062f185808dbf13cc36fc4f912ed11ee4b8847b87f211ea36ec95f0dbb253c37646c992e21b2622986c788fa1b1e4e0847a8d7b069435ec5db0cd51aee10582348d6b225c35ac88f07291ace31389568d53069c354c8c10cc1074e0e9895a8d3b24fc1ff468392a21a0e4c7803288ff11fc4b8403380662542329c6531a4d193e3278d748cfb194c69446798ca634aa33bc64f1aed194e6918653874e3492327cd710c9f0ea46b9463d92b618f610981d28c7725c431dc45b08f516ce30a85b28c730d2c31cc325070116ee2dd8d3a8c6f16ec69e46358b7634fa314cd4b0c530d646a6461983562562307c3a7071d0e76003839c8c171adc37946018d5225720edc1db12b50d1e3f5834792e20d1e1a389668bff189c4ab45fd92b217f61fc81aa8bf71e242fdc78104f309e44b240d58ac2035606a895c8bf3257c2fcc59f0dd917d646085f188ee25c22f7c45308f109de13b89648bd3189c4ab427584ea25922eac6b10de5174e43785d390e205722e8c4e70ba3241c2e8c32d0ba3218c1ca45c188f625c22dec62b12ad16ee69b85bb800a34e22dcc7e30b731fa41c845b7822616de09381608b6b24e42dac9370b6b0a742dac2b512ed16ce30683948b63242c2d8c9f1120d16be00385ae85e324cc178c2f11271041e08383928b5f1c3441f45a390c625a207dc0fb0b47168c4aa459585c60e422c9c7f30721164644489688b1f256c2c7c6430b1f17b4346450f8a1e163e0d286608b1b256c2c6c7bb0b1b1ecc2c5c3910b1719142c5c5270d1516062f483948aef08142bbc21f086d15b6307856d8c320e522b2c45308f514f64b4853d90ea14f63c088ac8a3f0d1c23b451d86f6146e19c851b866a146e4aa85198a0e259a28bc5d90a2f170c1ca45138b9e144e2df83948a230cdc1bf450f8bb6255a286c9530a1b149c2a5450b87520e4a284c3050a130bfc1c7450592d21416448850590ae22d227ec1b112b1016e4a9805b80b61512277c95b09df178c277c6430d1913b64ad84ed8266076221dc95f087710ec37640fd81f203f607e84eb8dda257a274c94b09d303e44af44e7921a139e4f6890a84f709ec4b244079182101e203895889cb37646f443e987d2340a271c3e91a0113161f48cfe89870fa467e43d587aa2eea260c3d5177112fe1ea8bb6897b0f545da44bb87aa2eca256c3d51761036606c8b4a87930f2459b449f87922cd224ec3c91665126e1e48b3089330f24597439f873e2c4224bc39f161d12461cf8b0c89170e7c5854485873e2c22010c02115fd120e0108afc87a70f4c571447587a62b821e7c3cf157511ce1e78ab888db2a6c54f446595362a721e8c3d1151d118e1e88a8c879b0f3453f4461879a29f21e5c3cb14dd0f861f08a5c88bf0f8452d43998732292a22ac39914910e5e1cb8a1e88970e5c50e43c7878e2832224c3c71415111e6ed89f6888b25b4329444392d61192211c96b084510864b5842084a3258412841b5836a256221dc5ad12a510de379895e807300e44a844358c8210d62188433881a256a218c64108631934217c1d912b5109e4ac84258b96198220ec953083b13642a24417840a0762207c86b121d10263b98409913222da1ffc8cd12110fee11a895e81070dec041c08306fd0fde4b283f7847e0fde161827087e325941f8c77b07e31e241f8c96707e308fc13843ef92d20fbe3bd88ac87db001c1f6c3db07db100c1ce43e999f20fa60008cfa87ab2eb41eac3a1175d00861e9802195ce008601083d487a70f3c1e9c3d307d100861e9802180422afa1e7ca9b079f0f3c55043d3879e0f4e1e98aa487d32af41f4cac515990f3e1e783e987a22a421e7c3cf07d30f3454043cf87960f3e1e78a7087970f841e5c3cb14bd0f8652b83e194b201c603883e192aa0f86284895680e301c41f0c95107c314144ab40d98792036606c8b3887932cac1e4c3a31659036601080d987a6036656280d981b20f2656783c9957e0f2654d8aa281b30e7c06cc3c901b30f2c06cc3cf01b30f3406cc3d301b30f4406ccb2701b32b1406ccb2901b32c4406cc3e501b32bf406ccae501b303641f0ca5f07c329c41f0c3e107d32a041f4ca9115490f9658b83e5962a0f9657583e5935a2bb21f0c3cb07c30f3c1f0c3cd07c30f441f0cae507c32b9c1f0cacd07c32af41f0c0d907c3297c1f0ca7107c32a041f0ca9107c32a6c55040d995aa036656980d9962e036658a80d994ae036652c80d981b20f862b7895487930e7c1e4c3c916250e7e582839f873e2c1a1e4c3c907c30f4c1f0c02107c32c041f0cb0307c32bac1f0caed07c32a6c1f0caa307c32afc1f0c3d507c32b941ebcad307af26a456a43d5958a2b3a010c3d30043008455443d387a60f561e88a9287a70f4c1eac3cd15050f4e1e783d387a629ca1e4c3cb07910f3e1e583cf879e29821e5c3cb07ab0e6452643cb87960f561cb83d5878e)) (q (ReplayFast.packedGroup 6 0x220e102823691030904151420d840a0836106888192b62206466893690ff09bc1ca487d88b20e4a43dc38707291996321866490ef256443bc6450ccd21d64678875891224ea3f8c4870fe308543f84861839e21860f1860090ab255c42ac5cd10ab13fc224476d812e0e3a335c6410cd51d462438751919e1d4610a89368e7b1dec39ec7510e0708fc4b346278aae189e2af8390896f12dc4a8428780e20a1e27f82878a0e0a1e3848950842b0854143c6db12b509fe13f8287850e25d22a7c66b12b115264a88549805e15264c18034890714f44b244498c4e255a1f2c95707cb183431743c992a60f262a283c98a9e0f263d983c98f760f221f0c95307c325941f0c4d107c31cf41f0c54907c31c0c1e4c1cf07210f1e4aa83c78eda0f1e072839f81920e3a1cccac51595036606c8021879200860108399879e0e66236839987a20e661e6839987960e661f0839987320e7e1cb839f94660e7e517839f873e0f1e4a883c780ae28b21cfc021073f0f3c1cfc46d073f0f441cfc3cd073f0f2c1cfc3e1073f0e641cfc397073f28cc1cfca2f073f254c1cfc4d314590086010839f87a60e7e5628aca804300841cfcb25073f125c1cfcb23073f0f9457c4397872e0e7e1e3839f888e0e7e4fa839f93e60e7e224839f940a0e7e4c28a0680430e7c010c021090711d4241cad509072b4c241c48310ab2bac42ac9a915d91b5636a885592ba215642a886192be21866288861841a313a36acc510dab1b54627485598a221563608c4e90a73464429c3a51a350cf6429833d92aa0cf66a1833d867a3502429cd4310a70d1c6a048519ad221460038d6a909f35ec427c969109f21c46bc484d9b0221360048d8290973704425c45d1b7d20de41b8970909305fc0d84177835e05de0bb89768dff1ffc4ae4477880e11da06fc95501bf038c06fc0df0dff268c37fc37b0dff0dfc37fc0830dff01ec09bc0bb071d04be09b812f825e25d203bcc8700ef1bfc6444075919a2432036c07700db01d4036c06d0fa1211e3bf815a83a3256c0e8c08f03a302340e8468b8d16256a422c71d12ad210e1c78843811a1132420c0050721191e32388418326256a41ec66b12b120ee1c3883b92d220ee39387a4907336bc41cc8cf1b6120de6d38837880e36a20ffc1ff12b920d601f838e825315244a9412582520496092897484c309844ba4139825604e609c83928e4f0b2439348338fae20ce1858906905f2564417c34d105f20c4417c09f105d20c64ac8831835620c60da8831880a20c60c1838e905f025c417c7b7105f0e3c417c34d126906b604b81ad81ca06b601f81ac905b256c416c8eb105b14fc345482b92d220ae43787da90532abc414c53915610b9e05082e68bd72d342f5c5eb169d209e4b4882790e21f6a411c33512e11d764b3875d8eba208e4f1875a90330c9c40cc333071d201e1a887c8896712cc4a84805813620164a9880592a220162988805898e15223ffc20b0fff08143ffc20d0fff256c3fec8cd12711fc646789388fd709cc3f5c98904f5097612a825d84ba25d23efc39907c11f760c481ac8fb722d44b447d991e224e23ebc30906f51f5664387d58e1e32223a5c74b12d107e64aa81f992ba07e63c781f98fa207e622d81f88fa705fc0da47d192aa1f463c787d1871e1f4604b80e48f9f1f143e7c3250f9f0cc43e7c7950f9f0e3c3e4c2fd06f91f161bf87c586f61f1618187948f5b1eb43d247c382fe08023dbc0970f6f027c3ca47b192aa1ec637987b181c61ec604f878e8f5b0b2c3d6c9690f5b1d2c4b247ab8a4e1eae29b83908f530bf43d4c3030f1d1e9e49a87a793ba24ea3d2c8b112d11e8e3ae89668f3f1bcc3cec09b12a11db64aa876d812e1db606080e48a8f151c4a946c18eda1b023cdc59f12a90aae4b382ab854e0aae4c782aa8f331adc3ccc6bf0f3325743ccc17f12b51e5e050879781321e561a58795869e0e3a3c9c68d12b506ce0d989588f23101c3c8c43d0b611e3e05f878f818a0e3a3c6c7c10f1b233c486478b8ef622c23c4c7790f13216445c478792ba1e1e0fd8787807e07fa3bfc1330eff049c1c947778c561dde3138777870e145a23cc47912e11dbe0bf876f832619aa3a3c9590e8f05fc0d947418e821d1e3a389768edb087c3b6c6b912b91dae2a2876b80b61dae26e89648443167c110c3390de5086e10d822184421dae4af86c18d82256a3b4c93f0ed3232c48847678f621d9e3dc839081ab257c06ac0f90465033e06780d581aa0e3a00fc967003f0a8c00fc01f05551d960968765826225d23b1c6b70de11d864a8876189721d864e784b483b3256c0ecc19303b11d5e4b487578dc622c23a8c77b0ea31e243a7c2a312cd1d364a8874d806a1d3613b874d809e043608683928e9722d43a5c9e7116110962128958827704ec1c945878b0e25523a1c9530e8713643a1c7c70a89117648c845d92e2117622e895c8e6721bc399c8cf121d0a9615289668e5f233c397c40d121d039e0738954815f259c057c0af0e5f0c8c397c2a70e5f1c24397c0b10e5f2594397c78106fd0b162a78952815f1e14057c2c512c901f603e80af815e1cbe018838e8e5b256c396c1d70e5b1934396c19312b91ca63e486f48e470d3c391c37d0e471c8c393c77f12cd1c8e164837c83af075c4ad47218d7e1c8635b872192b6) (q (ReplayFast.packedGroup 6 0x32721d5c3ab191d23d61d58c8a801731dc00548ef98ea002a1ddcc73077523b663883ba876331b41d843af98d20eba1d6c8ed07590f3663283ac87570f341d548ed879a319a25fcc3f097d239e61e84be897b30ec25e48e5987212f225dcc370975238e61a84ba895b30cc25648df986212b224cc8df093112166168498879b0f3424248df879a30ba46ecc171241236e60a892091af304c49e48d1982224f2463cc0f12c123066068960916b302c4bf4853981225fa428c851130111b66028980879b0f342364851980e0f361e68be8909f2fb41e6c3cd179d21361e68bd287ab2eac1ea4465974e1192231cba508c520e65d1846288c32e7c230445f9072117a22acb9b08bd0f361e6845490732e741e6c3cd170120de5c283cd879a2d9a3efcb6b079b0f345a846d596aa0f361e68b3e8cfb0f345a1449f9642127a24ecb1f0939126e33e849a88972c6c24d43cd879a112a33ec3cd1639125e57d84968cf32be424b449195ee124233bcaf50921122e33b848a87a32bc424543cd879a0f4233bcaf3079b0f3456b43cf879a2b6a1ccc3cf073111ce2398398879b2b1c1e6c3cd15650e5e1cb87de8ca7262c3ef44e59bae1392223c9f3088d193e4fa844687870f0c45a43c5878a20e21e1c3c311810f161e288368c6f18dc46b46358c6a213231bc63711b518d631a884e8c6f18dc33b46358c6a193a31bcd6711b918d66b288508b7718d446f44c18b76238a19ec4c1067918d633c86348b77194c31b44c1898216ea33cc6791a69194e3298d3289831304698467990a619e2329c6d50cf91306260865290a7345c47246d59a2a239a260cd1310a50eae63183aa897f23d446344bd920623b225dc91911dd12b64bc896e893325ec36a448592da1216615897288db300c4be43d587aa2342232c4c112c5118e25f896a88c312f44c1445f8976261222ac98908ab2e64256444b963212621e8caef09090f2e1e5846c879b0f3423243cb87960f421e6c44b08c50f2e1e583cc88971184225ca6d0897117c225ca3108a9111e2258447888e2822185c30b13531f2c4b249a5880e25c24d1cdd51347375c272482f86a220ba252c5dd094908862d682208ed71dac4a947778eee255a45bc8ad12d11076080841c85cf0e94173479f8a0e1e7a452c84912b10836105820c8f2322944b4470b8e1625c23b1c76312bd1e2e43887908e431e2c4b444098d821c821f8c40912d10a5e3c083f082ef0a5c0bb487588ba21d20d8c1b112b11bc645b89688d071aec4af43218d0600e215dc0050641000600082ba840308044ae41fb83f62572087c3a3021d1ab6356895c8c7f1bc44af43a1874218fa317c62f12ad18b631689568c5718ac4ab46ef8dde257a352c6a512b91a9e353895c84e709cc4b245838b06255201ac03512a11a1e343895a8d571aac4ae468f8d1e256a346c68d12b51a26344895a8cd319a44ac49a18cce25622bfc57f12a9108646784208eb71d6c4b348878012221a290c0030a411cee39d89648847233c211475f8ebe259a39fc73f12c920fe003883e896b12d44a84237846e257a4cfc23312bd08d611a895e88fb11f44b846318c62255a2bec57d12a916162c28954897312e44a840e381c625522a2c54512a515362a689528cc7198c4ac48b38cc22562072c0e512a90a9e153896685530aa44b340e181c225522a5c54b12a500be01789508a2b22cc4b4439b8736145239cc73912c91cde39b896490ff0e1c43f42c992d20b26164899f8586267e456899f90ca2592328c1850ca319444ad481f92d2207e489881f903e22b24cec4d312a5266e45e899b90c6243a449c29d1127224c4bb47598eb2259a3d0c3a50f41265e056899781620aaa4c9c8991327226c4bb487f86be21fa442c57d110b161c442c2d1110b0bbc44243b387520eca0bcc3a102f1263e320872c854701c4151c50305450e5e1cb8a3493170e5c5194989977a2efa4c2cbbd1781260e5de8bc29303306460e497f9832307a4becc19183525ee6208c4492f3310462349739882310a36ac6d518a925be36a8c5692db1b54629485390a6347219ec33d1a8921464288d6c909f213c6be484d909a361241bc8371b5520e641c8db29097212c6e1496b977a2f124b1cbbd178d258660c8c20927b306461149219832309248ccc411891240e6208c4a91eb310462648ef8daa3162476c6d518b5239e4298d1e91cb214c69048e3867a351a46fc33d1a9123764288d6e91b7213c6bf48d7909a361a468cbbd1791231e36a8c5c918b212c6e2402180422d22460c8371b5922d641c8db481b303645b1461b92d2186e4a5882a8c23186c308c61107290d6649c835986b224f2458c111116304641c943eb8f8224321f3c3e707d70fac1c944a58e0a20fa251c4a50947128c4bb41fd8f1e07f2457c407115f0fe448341ab92b206ae0d588af8bfa22be203890691572564455c09f09f9178616d85e185ba24da2e4c5e10b9317241ca487190e225a23e5c7cb12a5229643788ac9147233448748a1915a25a244fc957113f112444fc62b113f09a443d42cb8596227e4b4889f92ae227e456889f8f5a227e42b87768f3f25543cfc0710f3f140c3cf4897822e254244ac6e31055223e2678950911b1354446c4c912ed1cf6038873d89fe1cf639e8950882f105c4ad441188221132442c1f30721) (ReplayFast.packedGroup 6 0x278e2d689e392ae278e4b489e39296278e31789e38892278e03889e381be278e41d89e38e4e278e3d289e39142278e18f89e390da278e43189e3872a278e4b289e38502278e16189e38a9e278e3cf8966896b1c3c25a49e19a9627864bf8d4c8dc33644370c6e11b1d275e3bf895a939f0e544e7c649139f183435549cd920e2736196890c93930e544e4c6e31391272e3e386f49393232449c49bf850218ba4c1c5030d6525fe40089be893702a40ed446b877e11ae1dc839288bf12d422fc70f13910f3e6c883cf913a363a1cbc46b072f0e5c1e7c677079f12741e7cb45079f0f3c22fc44b08bf2db422fc62308bf118422fc97f08bf127c22fcb4708bf2d6c22fcb7308bf008422fc49708bf2d8422fcb7508bf0f5422fcb8f08bf119422fc98308bf126c22fcb8b08bf20e422f491d80ae2476268827488bf2f7c22fcbdb08bf117c48ecbf7123b2fcc48ecbef123b239c48ec8d7123b231c48ec67d123b237448ec8e5123b238c48ec8df123b261448ec8ed123b0ec448ec3af123b325448ecc93123b324448eccab123b329c48ecca3123b331448eccc1123b32f448ec963123b337c48eccdb123927263b089c98972272602b8270938f1f5c4b249bb871e26ee28489bb86a20e021aec7a906b9240e1c0890393720dfa45cc24704e1169e3dd83908b3322842ccc72706f50d763d6837a825f167c097c955025f0ce4097c5ad025f26ec097c0e5025f1bcc097c12f06bb25a41aec95706bb01c41aec59f06bb25541aec5d706bb25441aec06f06bb259c1aec5d906bb170c1aec5ab06bb169c1aec5ad06bb16641aec35d11731c9c39c478990fe145239cc9450e731b8c3d2435d8b7a0d7619c835d8fae0d761bd835d81060d764b2835d86160d76182835d8ef20d763c7835d92ba0d764e2835d8c260d7628b835d90b20d7628a835d86ba1ce6449871989961ce21e9c87f0f2508961e98224825f16b4097c59f025f16ac097c955025f0ce4097c9bb025f1bcc097c071025f0394097c969025f252c097c957025f175c097c951025f01bc097c967025f16f4097c12f0e330dec38cc2cb0e3320ec38cc9650e33145c38cc86d0e331f1c38cc9030f1104be185812f825e1c6648c8516825f16f4097c9c5025f0e1c097c95d025f1ea4097c965025f21b4097c77911710496092812f825e0e4a389c7190e271c4c4bb49c58c2a16f24e1c615072926fe3fd83909377167c4ddc9551377255c4ddc5d7137725444ddc5ab13770ce44ddc5ad137726344ddc0e31377032c4ddc09d137717644ddc5c3137726ec4dfc965137f25a44dfc94b137f21b44dfc0df137f1c9c45b49bb92aa26ee19c89bb85fa26ee4b489bb929626ee3ab89bb8e4e0dea4d9c0b3071d149603d838e86b714941c8435586aa0d6e1ad8974833f067c2174745999e1d163a28ccc92f332b44bccca912f3262c4bc49af8a6a25da4d6c857135b2324487499d90ae2676464891292f333144bcccc112f333744bcccd9123b258448ec93d123b343448ecd0b123b26b448ec973123b35744b6491992d2246642b89198fb6240e1ab890891eb116445ac6b712b9229e43688a78e96229e4948908910701fc1c7485188a621463718938909f01544a8483788a220da02bc057109f26744a8409d812a027604e838e906f1e5441bc509070113ee27d89768fdf32e466b47df9972334236acc8d193d12166468ca4879b12141e6467d97d622d2236cbeb08d9115622a8bd088bf117c5eb465596d22e0a311cb69171115ae5a08b5288972d045ac43d187a2112a24cc83709331fbc1d5c7df07570eac1d6c3ad09331264252c6d5094b19f424dc65508bf117c245c623091715ac235c49b08d7122c1e7c3cf08d511a643284a4879f0f3c23446539106257a1cbc39712f10f2e32983ca88e7194c23943998ca60e62426c65312f120de32989188fdf194c48147df8ca623d21d5c65307550eb632983ac8933194c24c46d58ca6214233ec653109d1956329884c88bf194c22f46238ca620da2b5c6530fbd126e32986d48917194c33e446b8ca6126a234c65309150f3e32983ce88cf229c311442d923a1fba214c91d0ca90fce48e856a845308a4216413f87e604fa129c42904a50f4e23584688173119c05c439987320f4a4bcc39915b911ce239897887970f2c56c497987962b7a1e7c3cb079d23164628dca878736541e146378c6e36324b6c96d1b1916ee2dd897892d725ac4bc49ad8b7635524d4c96b1aa90fa667183e892c7338c4b1498b99c2258a4c4ccb1199126166578cc891df32c4665400b8016325a46ec8ef192d12fe46e84be91cf237447348db91b6239a4c1cbe317f526065f08bfa8cf32f845fe43d597260f5206cc0d916f5125e06c8b7888eb11d424b43d387a619e24bfc4750cf10f2e1e58ac892fb373c6e94447940a111a4bdca07088d193e502864e92df281c32746358c6a362a260c4c112dd25e62608d5692e713046a8433d867a353a4b7c33d1aa50f2e1e58ab487330f2c1cc48c59b7a2312425cdbb10950f0e6ce83c2878b366c1e246379ac618da4b6cd610c6d16ee68885ba92d7343c2dd43e999ee0fa24b1ccf507d1138e67984e292c333c427144c599de131249ecced0989130e67584c2924333a426149199232334a481c903197524664818cb691eb23d4650490391ea)))) (q (q (ReplayFast.packedGroup 6 0x93c6444a4b92be29261098234948f081411a49bd95aa26f62b08ad28fd7237c3f5cb870fd7214c3f5c7eb17dd193e667864f937a3332254c64f095312a42234a4592b2291608b86189487321c521c70719110a3e139828f936a09d2128c96704a32544128c70f04a10a0e6678283999a0a0e1478283850625d21dbc3b7072529065208934939f273c4ae4a4186ae24da51fc41503ad216e42d8a3f90ce0e5251ec3570d9d097e64d825f84be3262255c64f095712ac22349998f1e266251dc6f90eb128e628586109333039c4ccc99901c928de37187da946b062427e432b865628d61a0838e851b333c146c28d199928ce3668a33919a1a32510c563144128c6350862a81eb09c407ac0f5072528be466890e945b0a4c1ca4a2b944628ae0378a2b8bae2542510c0cf14431564510c3a70721046e08d8a21822e2886510844888d3001c2344a2990ae28a6469890e8ff3352c3fcc7f91a99289e0bf81fe944b054c1544a2380e21122510c4ff12a1287e42f8908943b232c3134a1b819e1c6a50cc5811433234c34647b5919224422fbc5f70f690a2666782898512333250bc08d03ad28563008a158d4e285614089c894272d3c509c1391699110e17984429423352c508cd4d14230d34508c351071d1ed62f683948f5f1ebc3dac7b50c4d06160c28a1182fe1a92507c185141f05fc30043e79b220f9e1f38d8e8bc3232c2f0c5e1121928364aa8a0d8c4e161a505c20b12b927962b189e58ab20e423f5c46117a91f8e34387e383c61a3230fc3c31189179e64385e78482322210dc21b046917964ad85e591aa17961718686847b179411ec5e70bc5076621881d983b22572022c23d0739005e20b801783ae005e00b8045808a25d230ec61f0c3b18741ca45858fd625922aec9550abb13fc2be455592aa155627a85558b0a15562aa855d8aba0e42042c277010b0214138458992ce16263f185898a0e16262c489e585ea1d724e1c965138713fc4e1c507138725444e1c967137701541fb482f90de20ba4c3cb7f130f18445be4847930e211e08e884681532564054c95b0153116c054c17f01531d1c054c1b50153100c054c40501531dfc016c1db005b10bc016c02d015302a41c748b780ae22de267815a911f08c4275488392aa220e31385869077255441dc6270dc920de516883780ae28ba296cbcb0a5b191c5e645238a4614b62968390905f21c4417c86d105f0564417c05b12c91f465a787d1826a2d323dbc3530f6f0b041c1426188020986121839c84af095c130471592ca1c56139871584e21c5612d88828b271fd42c940b58a9602ae05a80ab81560e3a37ec7271141166620385f087c318bc1f0c3e513850d8645e836190d6241a170c4f705c315b431642638136098e4478544818f2b54063c0c715a5074664d81d184c632620d6c6fd12cd04be4b4812f928a04be2d5812f92d204be2d6812f8b3e04be4aa812f867204be0d6812f825e07464ac81d187f207464f981d190d2074639381d192ae074622e81d18b32074630c81d18366074604d81d1813e07460e882e192a20b8641b82e18f320b864f282e18b8a0b862ee82e1940e0b8649a82e192720b86170836193760d86002836188b60d86059836192ba0d861c083618ca20d8618583618d560d86300836190760d861f0836186c20e522ccc12f0b3325642ccc11b13c9074618481d1920607461e081d18166210a0d6c969035b04bc0d6c959035b16ac0d6c59f035b25540d6c339035b16b40d6c94b035b27940d6c957035b046c0d6c1ad03a3101c0e8c40303a310140e8c9cb03a325940e8c90303a31edc0e8c1d10b3322242ccc8910b33281c2ccc9510b33026c2ccc6f30b3301c42ccc62b0b33227c2ccc2690b330c5c2ccc5d10b330c2c2cc41d192b207464aa81d18672074622e81d18e2a07464ad81d183a21f46417893483a3256c0e8c0b303a323d40e8c6b703a31e640e8c77f03a325740e8c7d103a315dc0e847b792b21ede4aa87b786721ede3ca87b78f6e22de07288b7807e06d20d6c12f035b25640d6c9e5035b046c0d6c969035b255c0d6c94b035b16ac0d6c59f035b25540d6c339035b16b40d6c45d035b06b445bc619116f026c45bc09f116f254445bc5c5116f177445bc8b714171b8c505c7151417256c505c74714172574505c1b314171adc505c651141724e4505c6ab141723244e148b78f2a22de1bf88b7920622de39388b792ca22de43688b6941309b4504c2690d55281e2e28a078bba1b8a44ac5cf112b16fc44a459584da1656133868c8887073c2ca4225844a110a4f2c12f13cb25644f2c96913cb281c4f2c95113cb16b44f2c5ab13cb167c4f2c95513cb0ce44f2c44913cb01c44f2c9e501bd281e2cf8a0792aa281e38b8a0781360882502c79f0d65280e3938a03858628064508a0190da25924ffc86d0d3909f613e868693fb1dfc0e949d392a2274e25b89d393a612e24fdc8cd0d1506b64ac81ad835a25524fcc7ab13f3235434549f792ae27de30a862a93eb03944fac1ed036121a61bd886986fe21a6059850890bb2174434c869072927ce4ac89f392aa27ce04b89f381ca27ce01f81b093cf0a2c1ca49e59296279639389e592ae27964c189e5914227964b389e390da278e16189649087027c421412f825e278e2d589e38b3e278e4aa89e38672) (ReplayFast.packedGroup 6 0x1a22573cd0b0b752b961db844c9483264c3a5427d92b609f6466827d84fa27ea0faca4103eb24dc0fac5b303eb232c0fa439f88822422060c0c1073d2b8e2718ae38b762b8e6858ae1927a2b862628ae18c9e3352137c2470725099e133826f84de18ba56fc5171409142e0b3850a894f1714253c4a708bd2a7e4658a9f8f6624321a8c351153d27ee4fd895a953f0d3454fc97f153f000c1c741f58d4e07d60fa8a9e95bb254456ec96515bb09ec56ec27315bb090456ec4d3096519862eb866095b70c4456dc30715b7256c56dc8cd15b717dc3c9406f92a201be08b806f80de2b6e02a8adb847e2b6e04d802e942f023c50b46ed92961bb256cc59f0a8926ee4dd896495af255456bc59f0ab92b4601d838e959f0c6c567c26707292b362a58acd82e615124e4c93f1391285650a893e95971f044a94ac9894a25a21fec07107fb01bc1fec44907fb17744a8424b87fa092e182824b865e092e12582e682030404564c0f90ab929d656a8a7595a629d64de8a75819e2572285c9870a172ae428544ad91be12b62568a75985229d62368a75957a29d2552cd5b0c6b18d46c9401992a200664bd8019803225ba24ec49d154915d62ba86a6866f01c419bc0fb066f15bc19bc33712a92b1e1278950957b2dfc55ec61716f916ee68685bb8b762af64b98abc95872554561c5a10ab901360268ac3801a00d2560c6490a9d0d2e3e3895286470c8c1a5c34b06fd29ce4ac8a73822e29ca526c181085d179e52685e78bce254255fc099071d2af66ae896c95772d3c55dc5f7169919a64ac86698cd20e52296cbcb0a5b2f34296c52d157719344ae4ab996fe2ae65be89dd8c2e27760b5895c8cd3145c334c6490cd11a3e4ad868f8d1e27764ee8688947f02ac51f4ab394822ace43d89348f972a9c3e5c9530f9713643e5c9710f970ce43e5cab90f9703e43e5c37b0f971f2c559cabb156703e45594abb8b96255a55cc78112d12ace2248ab394462aca55bc95b156f19043474ab592a62ad62d085449567037c559c57b0a891bae55386eb92a61bae3a186eb81f61bae2d586eb8dd62ace2cf8ab392aa2ace4b88ab386722ace0978ab381be2ace2e08ab380e22ace2038ab390f22ace23d8ab3908a2562420c52910810cce19980e6866f0cdc06f4aad929625a219dcaa706770dec19dc51d06770ce419dc33b0af92aae28d879e9553155c554c55f0ecd0cce199878e908314ec420c841015521e643c8aa98f8e241a553c72712d1205e40b837a948715f4521caa10b0d25e61138979889225e63178979832e25da083c049020d20de4388837887a241a3c2c9710f0b113c3c2c3d908fd13063c284c18f020dea252c727094b1dec1bd43979b120e5e5218978823f047c1cbca43072f20dc1cbcd89072d127e52184c0893320dc24cc11f09310eae08f83ab906e0eaa1d6c11f075b20dc1d6448b823e122e41b84a487ab20dc1eac11f0915036606c83d4879720dc1e54473906e11ca225c11f08950e661cc849e909b20dc426496b948625aa2ddca430b7518de6c486368ad7047c2b5496d9b1225b231acd890c6926a652189a892e7290c4b9433d94860cf2552c11f16892a8e08f8b46804300845b04a7394e62562550c1cf153f0bbc1c84a9d8d7e2a7635b8a9d92b62a762bb895c9537062c54dc1df14d12a662038a9988ba1702277c95b09df23342774a9186620e3a46ac95511ab189c2c142258f66089646a84e684472a444b84047808e088e0598223844a088a54bc613152f18244bb4a6180e229862818a6194c21bca54ac18b0c01276e228848093632334499410782ca041a3efc9590fbf0fe40d946f98df2254a3a4c95d0e931a9c3a4c9db0d491be626785448ca3333c328c7491999125e37c87a088eb193c3ef43d7850e255a0c5c18b07af19444ae40d98042036624b80d996ca036606c83d7969a0f5e4d88b4e873320dc1ccc39907af2bb41ebcaeb07af0f5c23a464f99ca193e3278ce6948734b4521c30b1a5d0086010811f9486047e4a8811f967a047e08f8b3a9487255c521cb3d1487177c59d40d996be036223ac84d08e9179e2f38a43948625922e3c5c7152b170c0da4a77880629da549c2d509652a461fc85f0951f23342734a8d82be2a364ca816095171adc37b4a89919624221f5c8cd07d52a1e0c083928f9b1f1c3e6c7c10f9b1f34543ca6f12c92a165578a8581562ac2541c45d08f92a0608a81b694ff113453fc301071d0e76643839d84923222090c247024304841ce41fd83fa257253ec16712b905b60b682aa94f71ac437b4a79887e241a53bc119008b0efc0224a758caa1152539c09b0c310a1614282a489b7136c539c4cf136b25444dac23f005d0a9e15282a7936a0a9a538c97114e30ce42f84a6f858629be19b837a854709041514a6d922229b649386f094d7224449c41f58d4e07d60f986aa83df07bc0fac1f50c0129a64ae8a698b661aaa533c5f70d1929964878a6593d22432082c105085d298e22e87f094c30d144b34a5f8482259252ec413085d296e399842e94b3192c4d0413f89fe04fe2eb84488217042c458413d827e04f21dbc3bd076d295e08a81b494ab255452ac4ff0af923ce12b8274901b2034479c93311e5294e124827494a3090441f4a4f8382264a505c6cf141526de64d89b7936e3262526cc87149b)) (q (ReplayFast.packedGroup 6 0x23e05d808f811e2b425a5c871121d223e07d888e96931dfc54640ab81562d264a98b49825e2d2654e86f6968f016c0ac40ab92a602ae09780ab8dee02ae0558b4792ba1ada055c3f9015704bc055c6f701571afc055c1a10157069c055c4050157100c055c40701571164055c45b015725a4055c95b01571dfc055c42f0157076c055c8cf015702ac5a3c90f168f174c5a3c4d305892d16161837a968724345a1c8cf16311b6e46686db9282243210fc21f0db7256c36d4b1992b62c6605a81d68cc319844ac476380aa2c62393c7270ec71dec3b1c779138d18fe4a9863f8f8e1daa117c22f0c7f03ec31fc9410c7f1d8c31fc63f168725745a1c6db1687087c4ad4b41868e2d0619c8b418a362d065808952967f255c59fc51b0bd10ef61de8138886f08b421bca9d086d2cf64b88b3d88a22cf619285c08c7f03ec31fc22f0c7d0416083810495ef254c57bc7c115ed134e2698b3d89ba2cf64a88b3d80aa259259dc4d305892ce6283857c966f25a459bc6e313df218c450461f92fa187e1e7861e92632564498c17f126322943b6c8ab0ed90a9e4b382a782c60a9e0b882a689f70c2427dc96509f713644a944f589ea13ea1a4c937069327bc4984347868e0d261a48954966b25a459ac62f166b0f84449c85911252cce0098974966302344d94b2b92a62cae3d5854a964314c4590c52b0dbd0ef600485f68677255c19dc11b067705d419dc957067723e419dc8fd0677197c19dc9a506772cc419dc33b077b2cb44b3433b8dee0cee54e833b92e20cee275833b877a0cee118833b86762c860ae8b2196422cae4b28b2b94ee2cae4b28b2b92d22cae4508b2b94462cae09f8b2b8e4e2cae4a88b2b847e2cae3a68b2a964325a4590c97116432284590c13f16431e04590caa716432544590cb2516431e64590c5c10a7b2c84434433b92e20cee220833b87820cee4b2833b91420cee29e833a877b05641dec161077b0ef4599cb2b16671dfc599c95b0d7d2cc60ba8b3191fe1daa597c5b90af92cb64ab8b2d8a0e1aca595c971165723d4595c47d16571adc595c7991657058c0ff4b298382161a593c29f12ed299e533895a964b0d1c591c51b16470ce42be416f840205be0b7871a933307fc4ccc0cb04011ec665a87b1936e32ca1a0c8a106830c7c3d2432b8f560cae4ad832b90820cae3bf81da812f255404bc7b1012f0cac04bc341012f025c4cc4b21813206da58fc971163f0cd42f84b1d92e22c7654c8b1d93822a0a373c0fb0dcf1b9c58dc2150469224e3098893952e224e4498b1b8ee6145240cc8190f61163e4ad858f8d16163e2c78b1b8f562c6e37182f096330f040ac4b13836e2afe0508abe94c3255c530caab089103ee07d895282eb26940bac17514c3257c530c7f712a5277e22987fc916b116c45a49d980960e4a3fbc9710fef167c3fbc9550fef0ce43fbc12f0b8105d60ba87f792d224fa347c95d0d1f16cc347c6270d1f1ab4347c9df0d4916b65108200866f13fc53041cb9326072e4bb81cb8fee24ca0bac5ad02eb2c4c0bac96902eb22f40bac65f02eb255c0bac62f02eb2c640bac95b02eb05d40e5c95d039716cc0e5c8d30397215c0e5c7db039721fc0e5c6cf046905d658c81758cbe05d63178175889205d60cb8175839605d62d68175962605d619b81758cba05d6341817592b605d64a9817593b205d62cd8175963605d629881758d1e05d60ba8128963725a458dc99316371e9458dc7751637203c58dc97716371b5c4d84b198cbe2c662d68b1996262c6645e8b198a0a2c661f08b1992ba2c6610282348dff0e2c37f4337866e2c664b38b1992e22c662d68b198cbe2c664ab8b19955611224f1c45314d10cde32f833792e20cde5898337866a0cde54c833792a60cde4b483378b5a0cde22483378c5e0cde11a8337842a0cde58c8337866e278e4f186fc96332c4c58cc5ad163322f458cc65d1633180458cc2351633083458cc20516331ffc58cc92707a52c4e4d28b13940a254a551c86d114128164b88a05825e28164b88a058b3e28164aa8a0586721702421c95510870d1c46a481b92a6206e3d9881b8a6e152a0fac1f512b9129e28184a6901b206c4064833812e210a2efc9b9106500860108b768bb700845ba439987322a8a2d6c0fb12a5048e2ef812392a2048e09185ad8bb625621a4c34912e103ee2d680fb81f6257a246ca0512ad117e22f8950808f123402340a988b202a2530ca6112a90f861f0895685c30b844ab47398e7225a2442c88512a92c065808954809b01344a846bb8d76257a376c6ed12bd2b6656c8952962313644a94a339466256a09fc13f12ad267649f899c938b27144ab49839306255a41bc9a5106d29de1ed8a76895712ac4a8445788ae1202587c64703fd2c3645f8b0d8f762c3649f8b0d90de2c36466891296172574585c20b1617114c0ff4b098a2a2c264f788a0960f21bc2d84aef997a2bbe65f8aef95de32d2582c8cb12252c0e16e890e8047008c4ba40778bce01de03b89669603167c2be4aff82662bfe1dc815c95fb255457ec5a10af92bee4af8afb8b562bee4af8afb8d6218fa57cc33d1abd2bde2d58544956b254c55ac4d915692bd6184896495e72f2c579c18b179926664cc895493fb27f44ad4af1919e2bc621c890c95df32cc577c9b70da92ba64ad8ae98f56) (q (ReplayFast.packedGroup 6 0x2ac24bc95f092f101424bc969092f21c424bc1a1092f069c24bc9ed092f215c24bc86f092f218c24bc86d092f259424bc49709a72d1c269c15909a70154269c95309a72544269c7b309a71eec269cb3b09a7140452144978dca125e115849792ae125e28384978afa125e31584978fd2125e30884978b66125e2d6895c878f0f5c1e3c0ab078f0fe41e3c407078f25a41e3c4d3078f125c1e3c857078f255c1e3c507078d134e4b4893e892f25a424bc907092f0c2c24bc957092f2c9424bc4a511410f5e05583d792ae0f5a21bc387086f0dac35543d792d20f5e49f83d78a0e0f5e07d83d78a0a0f1e4af83c7846a0f1e22483c78c560f1e3bb83c78bb20f1e28b83c78b661bfa055c0ab078f252c4b443158b72125a117c451045f0c9423c422187161ab20fcc7e90c4d057e4ad815f8efe10ba055c3f90157101c055c0ab02bf241c0afc15f03f321bc4b4415f880e057e1fc815f8156057e483815f82be07e64b281f990da25a20afc1f902bf256c0afc40302bf06840afc40702bf0fe40afc0ab02bf24340afc8cf02bf057c110c437044310bc110c77f04430024110c145044308bc110c9cd0443069c110c1a90443088418ac957062b145c18ac5ff052701c4149c3370527141c149c95105271c0c0174221880e08861fc822183520886055822182be08860d0822183f208864868221919e088621b8221885e08864ad8221880608863bf822180120886110829385260c5603883158bfe0c562e3895685272554149c22f052706a4149c3390de508862e8896882bf0fe40afc40702bf02ac0afc9cd02bf20dc0afc90702bf07e40afc95b02bf069c0afc1a902bf100c0afc15902bf057c110c77f04430024110c29304432594110cb4704430154110c95304432544110c4d30443167c110c5c9044319b4110c9550443088418ac071062b12cc18ac4b9062b0c54516429387f20a4e0558293880e0a4e483829390da25a2117c0ab045f20dc117c1a7045f03ec117c88f045f08bc149cb4705270564149c63f12c908be203822f87f208be055822f920e08be4378968815725a4055c1f90157256c055c0ab045f0fe4117c1a1045f069c117c405045f06a4117c403045f101c117c953045f272c117c7b3045f0c2c117c7bb045f1f04117c965045f0a4c117c841045f08bc1e3c3c707af03ec1ebc3d709b703f426dc61d09b7259c26dc2c509b70b0c26dc33509b7136c2efc3830bbf01c42efc08f0bbf220c38d43d7911e0f5e4e583d792ca0f5e4ad83d796920f5e1eb85df81fa25521ebc0fb07af03f41ebc61d07af259c1ebc2c307af0cd41ebc3d907af0e0c1ebc08f07af1c6c1ebc3d711050f1e4a983c78f820f1e4e583c792ca0f1e18583c7878e177e2cf85df89d6177e11c85df8bbe1ae64ab86b985861ae64b386b995560b2a117c3f9045f25a4117c407045f07e4117c95b045f06a4117429387f20a4e4b48293880e0a4e0fc829392b60a4e0d48293852608be4e5822f92ca08be2bb822f92ba08be35c822f845e1ba63e086e986161ba637b86e98b3e1ba64aa86e984421ba60388b5885270fe4149c9690527101c149c9cb05272594149c1f90527256c149c0ab05270684149c1a70527100c149c1db0527075c149c8cf05271ccc149c90f0527266c149c8710527215c149c77f05270024149c39505271ea4149c1590527134c149c05505272544149c5c905271ba4149c66d052707fc149c293107712e441dc9d31077255c41dc07110772d0415347a983f21ea64ad87a988061ea63bf87a980121ea61fc87a992d21ea620387a993961ea64b287a981561ea60d087a9880a1ea644787a990ae1ea63e087a98f761ea618587a98f661ea62ef87a985861ea64b387a98c3a1ea619c87a995be255a30ec9550c3b167c30ec83b0c3b1b9430ec95d0c3b288438d45df911e177e1bd85df96a6177e28e895683f325a40fcc1f90bbf25942efc3f90bbf101c2efc9cb12a50f1e4aa83c786720f1e07283c7811e0e020fccad103f30fe40fcc40503f306a40fcc40703f32d540fcc1f9078f25a41e3c953078f16ac1e3c59f078f25541e3c339078f03941e3cb61078f0c2c1e3c5df078f0bf41e3c7a9078f27341e3c863078f0f1c30ec95d0c3b190430ec6b10c392d862cf8b6192aa2d861108b618b562d860388b6192aa2d8619c8b6185960dea30ec61d0d592a76437890e83f32d540fccad103f302ac0fcc3f903f306840fcc40503f306a40fcc40703f307e454ec437153b2a745b0c1ff16c319045b0c95316c316ac5b0c59f16c325545b0c33916c308845b0c0e516c301c45b0cb5f16c30c2c5b0c5df16c30bf45b0c7a916c327345b0c5a316c30f1c5b0c6ad16c316cc4ab4b5f85960dea0fcc96903f32d540fccad103f306a40fcc95303f316ac0fcc59f03f325540fcc22103f301c40fcc1f916b12a763588a9d953a07fa5acc33916b30b2c1bd41f995a207e65aa81f9880e07e61fc81f992a607e62cf81f9835207e62d581f992aa07e619c81f981ca07e60d081f9834e07e620281f9861607e62ef81f985fa07e63d481f9906e07e643781f983f22d661e38b5982b22d663208b598d622d663568b598c022d6602a8b5987162d664a88b598dd217425aac6f70d7d2d4e1a38b5386722c025a3c837168d2d461a3847895a303ec568c6bf0ded) (ReplayFast.packedGroup 6 0x337c555c961155716ec555cd0b155724f4555ccdb155732f4555cca315573244555c3af1557237c2f3c8530bcf19f42f3cbff0bcf11542f3c7d10bcf15ac32a428f851e25922edc7db0bb709a437140d9804203665ca80d880430e64010c0210bb72d6c2edc5db0bcf1f444ad45db8732176e01085db96b6176e2ed852d8bd62d921cec52d073b2bcc4ac407780ee0e764b2839d8bce0e761ce8966954b1764552c8bd11651c164a8870589a21c1638284b294ab056452ac5b7076d17be2f7897087330e643eacb170fab03ec58a439d8faa0e761ce89508ebf25643afc641134119d633a854a871b0e343af4389934a11f21bac38906eb0dd449c49b792ba26de32089b78c4e18022b3c56712b91d9e6568767998a1d9e663876799661d9e4db8ca6862b1d9c18ac3150721291e4b98a47867a291e6ae8aa48c6b18d4523c9a3148f0f14523c84b1b91222e44588868f7f254c3dfc7bf156928b628d8b528e0f1c1c5634a2599b2289666a8a2589c628962628ae694170d441bf4a0389fe278e2ee844884d31124134c2690c55228e221893a909f341c427caa71a0920ee47a883b82d607fa292c71f0a491fae45e883e8fcf08fc154470387821c0a3f1c1b70fc702ac0da44838782120a3d4c3d907251c0e38189688ea71c3c25945e58bca1d4e3f183908e071e044b246ff940625a2374ca250e9d1ae631586b988921ae618d85b28247048c4ab41f992aa07e62be81f983f21b9231fc57d0c7f0b5c52145ff8ef217fe26085ff866a259a26ec4dd12a5171e65185c7927a171e6618cd88ab31adc37b4407948e257a15ec21314150a964ae82a5984e0a9655e87ea834325540d0c7e71671008e4b380238e9e008e1528023857a008a080c75312cd02ae08080ab92aa02ae05581a192be068607c81a0834f1e3c0d3424f8c2208020d3c45b0e35068608081a1815606861fc81a18352068620381a18342069e4aa81a79596069e18581a78672069e4a981a78de6069e3e381a789b6069e03881a792ca069e4b381a78b8e069e4808b5e83430fe40d0c407034325a40d0c4e7034323340d0c40703430fe40d0c969034326740d0c957034304040d0c9550343069c0d0c1a90343100c0d0c95b034324fc0d0c5b103431bd40d0c1a1049f2594127c24f0ab3259c2acc06f0ab30cdc22443c781260002127c957049f2aac2244101878e04064b381018202093e127855992a6136e3e084db8616136e3e384db92ca136e19a8b44849f101c127c3f9049f25a4127c4e7049f2674127c3c7049f259c127c1a7049f06a4127c403049f16c4127c8cd049f21b4127c95b049f2594127c957049f177c127c5ff034321b40d0c9650343145c0d0c5d7034300240d0c95103431dfc0d0c0550ba5040607d8101878e04064b38101815604064af810187f204060d08101834e04062028101835204062018101880e0406080824f849e136e07c84db8696136e16884db92ca136e30e84db89b615662ac863f8b0e18fe2ef89568ab3256c2acc2ef0ab3189c2acc3910ab325742acc0030ab3156431fc2050c7f1c6c31fc4590c7f116c31fc77f0c7f0e3c31fc49b082d136e4ab84db92be136e30e84db8696136e4b284db81f2136e07d84db8bbe136e44284db8cda136e2eb84db92a2136e02a84db919a136e18584db87ee136e26d8b4a8c3b1ecc4a945df80e2177e27f8497909e26d2127c0ab049f257c127c3f9049f0684127c403049f101c127c24f092f25a424bc4e7092f125c46645c988ba278a24bc969092f139c24bc8cf092f08ac24bc95b092f10bc24bc77f092f002424bc957092f139c24bc9f1092f267424bc5d1092f145c24bc5c90cd9093e07d824f87f2093e0d3824f880e093e4b4824f905e16c2080c96902030f1c080c967020302ac080c95f0203069c080c1a902030404127c24f12ad0406203810187f20406080849792b6125e27388cc849f03ec127c0f9049f0d2c127ca55049f2594127c951049f0154127c9b5049f01c42be410181f604061e3810192ce0406055810192be04061fc8101834204060d38101880a04060d48101880e040607c810192a604062be810180e204064b4810189a6040624b8101845604064ab81018202093e4a8824f849e177e1a585df92ca177e02a89b4849f2544127c953049f139c127c76b049f152c127c8cf049f00bc127c685049f093c2efc1d70bbf1e8442044978b06125e4af8497846e125e329849792ba125e46a8497927e125e3dd8497905e125a2e4c2810c5d0f1e1e385c9815617264af85c981f217264b485c98b92177e4ae85df878e177e05585df87f2177e20385df8bbe187628389568bbf255c2efc9f70bbf29842efc5170bbf215c2e345c9880e17261fc85c9815617261e385c98b8e17264b485c9927e172642b85c990c617264af85c992ae172628385c98c56172622485c9913e172628b85c9871617263ff85c981f20fea2e3c95f0b8f16c42e3c0f90b8f25a42e3c3390b8f0c2c2e3c93f0b8f2b2445045ad927e16b643787da8a0324fc45144d392a6134e3d984d38a96134e17284e6878f0fe41e3c407078f0f1c269c4d30a03136c280c90f0a031f6c280c3570eed136e4b4893e89a7141c4ab4497920e125e48784978f66125e3dd84978c4e125e4ae83d7840a0f5e466895a878f0f1c1ebc3d7092f))))) (q (q (q (ReplayFast.packedGroup 6 0x211a5eac1170ec5274e4a889d392ae274e4e98bd58a062f525dbcbb7148d29764ad8a5d8efe297652e839297d72a9c1384be98a760e425f0cbe112ad2f8e02b85d296d724445b5c92b0fb52ac61d28ab1955e2ac65588b6b96d62f8e294839097c315b42784bdf81f6152a2c0c4cf0b012f764ab8bdd90fe2f764c984f189e218b25edc6bf0ded2f662638bd986b615325c0cb8116cd2f5e1ec877e979f03745e74bd5851618b25e9c91517892f462668992979f04445a44bcd92b62f362d98bcd8c222f364ae8bcd840a2f360bf8bcd883e07fa5e5c3e1179725745e5c205179705fc5dc4bc98b362f26295854a935f2abc4d7cab1135f14bc4d74bb992ae2ee63178bb987c22ee220fc95b083f081420fc45b083f116420fc0a9083f05fc20fc931083f22c420fc41f09d926fe4df86e2978f0f6c3a64bc58d9a1ff25d7cbaf16b1258e1ab89108f6b215c3da464f92b2193e2e588b287d3258c1f4c3e90c9f193c66e4ba592ce2e966738ba4978721fc3574bc180e21d3a5dfc38b072927fe3e389fe977b256c5dec1ff177b07f45dec16315cd2eee1ec8966977318440ff4bb792d22ede3c08bb790ca2282570c3ef12cd291e4b48a478dc61d2a490c485124301dc490ccc31243336c490ccd512432b84490c921148f2d54523cb5d148d14ce4ab85338c5614ce4e8862e86b714cc1ad4bb58e362ed60628b429767255c5d9c8571767218c5d9c5bb07c12ec64ab8bb18b8a0f92560c9591583170c5604a898f662a225d7c8e511d92eb63288396973b0f2c5ce4b9b87a22e6a056c0ad175b02ec0724bab922a24ea5d4c76312c92e9e4b38ba799ce2e9e1418396877b2d3c1dec3bd169919de33b849c974b0a241cb4b7582322dd64588b758efe2dd620c842e82f304b40bc456b96ea15aa5d1c8cd06912e861c88ba1919624225cfc16707252e761e88b9d879a2e6e2b58b9b95de11b25ccc49d173319dc5ccc49117332bb45ccc9bd079524f649e8b5497270f442b54b9192320f825c7c055052d2e2607d8b898b56267a587cb0f12b92e1631287488e071c0c4d44b45913a1282545cb4512d1251e2d5894693471e541c14947928e2a2a4bdc1c10b790f4e6e489a280a707ec029c0530e35043e1e98938801b0034087496f96d225be5ca8460802b0e3c00ac795002b0bf41c1400f92a2003e4b7800f92f6003e0078015802a25d25c1c4851707330c5c1c077156b337c55a49f992b627e64fc839097030a941d74ab587d22ad255bc92116b90d96345836586ca2ada5bfc8e316f70ec45ad4b7995aa2de60608ad296ef11845b44b7587960f42285cb7f0a17142c5be4b6b955e2dae29d8ab089af0ebc5b3439b89ae0e6a4d5c0e7135726ac07045678ace2b4a577c65508a929ae42089fc935321c445048e192b623863d588e191c21a2a46cca6911b3236453545818b02181a427ca9913911f5622487d5938a145a38ec71d12ad0e761bc8d58854b0e74152407780ee2bba24ec7d5093912b61ce84ac823f1f5408fc077023f213c08f449980ee12661ce84998faa12621d5c39d07571f541d5c07707550eb61ce83ad8faa0eb2245c39d09171f5424543d58faa0f521e8c7d507a1002e03b800a8dab01dc36a496b909e25aa242c0770909260642789a891bb01dc46e4455873a115206cc0d913030e744c04679873a19e606c867896d30e745ea4b6780ee32425aec84f1a1100860108b8e87330e645ae4b6380422e425b0c39d17b12d7e1ce8bdc96b701dc6494b5980ee32525aac84f1a152d2e4278d0c968f0e645ad4b459b32187a56fccc115bf328c56fccdf15bd2d0607d8b41825e08d259dc113167704741c9456795aa159e0638566967326942e0478986861e2258bc7a5162f2c5c450433386661bca58bc31f0eed2c5643883ee95e702442c245c78b82171e0768478805f2544017c247005f047401745bb8bba16ee2e28394872f213c1cbccad072f32a41cbccc7072f33741cbc961072f0fa41cbc5bb072f0e5c2e3cd0b0b8f1ec42e34ae78efe126a571c2f107211db63b684fc8ddf1b04377449b893610ba3dec7bd0de9269e55789a7934e2ac256fccbd156b213c55a4ac195822562568c5a515a3253c37b4817954e205e1a38816958f261c4ab4ab599b62b8a05fc95d017f02fc38d47c9869e1f2204bc071012f140c04bc09712cd2aae4148aab950a256a512c399144b0364512c021144b0e74512c077144b213c512cb8f144b1194512cbdd144b2fdc512c679144b239c512c8dd144b2d94512cb5d144b2dc4512cb8b144b20e4512cbd9144b2fcc512c8d7144b2394512c8ed144b3254512c989144b112c512cb6d144b2e1c512c461144b2f54512cbef144b231c512c8e3144b0ec4512cc93144b32b4512ccc5144b179c512c8df144b0ebc512cc91144b32a4512ccc1144b337c512c3e9144b2aac512cca3144b193c512ccbd1449179e1ce85e695570e64555c02115570364555c84f155701dc555c39d15572604555cb8f15571194555cbdd15572fdc555c8e715572374555c98515572d94555cb5d15572dc4555cb8b155720e4555cbd915572fcc555c8d715572394555c8ed15573254555ccab15573314555c9631557112c555cb6d15572e1c555c46115572f54555cbef1557231c555c8e315570ec4555cc931557329c555ccc11557) (ReplayFast.packedGroup 6 0x25c4151c6d70547257c151c2a3128f048c4a3c117128f25444a3c1a3128f03e4498c95712630cdc22448ab92ae22ae4b888ab81f622ae19b844885470a8c455c97111570ce42e042a392d20a8e4ac82a392e20a8e4a982a38f820a8e45782a390de0a8a388c7210e232224255c503095716ec31642a389560a8e4a982a38f820a8e4b882a386720a8e4ac82a392b60a8e36b82a392ae0a8e20182a387f20a8e4d282a392be0a8e5f682a392ca0a8e3da82a391560a8e25782a38a660a8e24c82a387fa0a8e30a82a38b660a8e4b382a384560a8e5d982a38b760a8e5a482a391420a8e22482a3907e0a8e1ec82a3954e0a8a257c959095f2544257c06f095f1314257cb1512cd0ff61fc83fd934a0ff63e083fd8f6a0ff65f683fd92ca0ff619c83fd880a0ff620183fd92b60ff629983fd89320ff630a83fd8b660ff64b383fd97660ff62dd83fd87fa12be45084af922212be22484af907e12be55384af919e12be19b84af848212be25787118e2224c60ce89318dd224c62a689318efe2ff2455c6d71157257c455c0f907f512ae45584ab94e612ae255895091572564455c97111571b5c455c9571157256c455c0fb115725a4455c95311570fec455c7c111572694455c3f9115720dc455c8af11572734455c7bd11572c1c455c86311572594455c5b311571314455c53312a120664b488198ba220663ab88198dc6206648a8c0288cb2e54232c02108cb2fdc232c8d108cb2394232cbfb08cb1f44232c44b08cb2e2c232c49d08cb2fcc232c8c108cb238c232cb7b08cb32b4232ccc508cb32a4232ccc108cb337c232c77f08cb0364232c8db08cb2374232c98908cb0fa4232c96908cb218c232c7f908cb1684232caed08cb255c232c5a908cb0744232cca308cb32f4232ccdb08cb138c232c82108cb1e94232c75708cb2274232c89908cb226c232ca0708cb0ecc232cbe108cb096c232c9af08cb2de423244c590322562255c97109571264255c96709570d142e0449992d212663bd84998e4212665d88b3688cb1f44232c3cb08cb2e4c232c65508cb1154232c46d08cb0f34232c3a308cb1dfc232c39308cb174c232c1d108cb0154232c6d508cb12ac232c7ef08cb1264232c4c508cb1194455c97312d5206604d881980aa20660da88198372057236bc95b0daf254c36bc9710daf256436bc5ab0daf206436bc8ab0daf257436bc45b0daf116436bc9470daf044436bc1190daf1b5c498c95b12631dfc498c959126305fc498ca5d126310bc498c49b12631e34498c9a51261251e4ad89478dae02a2455c953128d20664b4881992a620662d5881992b220664ad881992e2206619c8819903222ae08c88ab8ab222ae4ae88ab82fe22ae36b88ab95f222ae24088ab91562ef257cc95b15f316ac57cc95915f3257457cc6d715f305fc57cc97115f3046457cc40515f32ef423c481992a620662d5881992b220664ad88198f8220664b8881990322be64ae8af98fa62be60bf8af98e8e2be604f8af9934a2be61fc8af98dae2ed240cc953103316ac2ac46db934a1b6e1fc86da890b20644ab4077890a01da40cc449103318ac40cc3170b651bbe0938a4c8c4713442a240c9909a032623980c995aa032656980c981922a12148cccf05230a446664547970e151e31185479572151e5098b9285c314c4170c4c70a8d072e3bd81cb8e42072e3ab81cb9136072e13e81cb8b2a072e29881cb85c2072a36bc2050ddd130e36c84c38dae223223ac4c508eb130c23acd5d08eb127c23acab708eb11d4232406d80da20624c0c93d130333544c0c97313032adc4b5caf912d918de4b5863692db260431b44c392d625b2232c4c316b900860108464968f2d8c232439987322dca41cc39916e1112e5a38b7087a30f4422544e389c62d2a262c4c516a90eee1dd8b5888cb11945af446388c62d8224ec83916c11246248849c8bb7176c4b44b678dee08d2253c4a712a12b762c28adc903320644aa407380ce01ca5adcbd912a52c765ba895a91c30b34470476d8eda256235cc6b912ad15664a28558912b22544b4448b891625a251fca3f12a519ae33589589563034c5e74aa59792254a512c7c112a51f4e3e98958812f13fc04b4105954a2562066c0cd020908be1178970935729244af46a982461aa23f6c3470fd923b64d589548bcf269458e4477868e11da245c863114111863bf85d284bf259412fccb504bf097c56f43b19a960ec61a88d4c875f2d941d7cb47075f2dc41d7cb63075f11941d7cb5f075f2fdc1d7cb57075f2db41d7cb8d075f20e41d7cb61075f2fcc1d7c8d7075f2e1c1d7c461075f2da41d7cbef075f231c1d7c4bd075f23b41d7cb59075f0f2c1d7c3d1075f179c1d7c4bb075f0ec41d7cb5b075f32b41d7ccc5075f03641d7c4bf075f23741d7c989075f237c1d7ca25075f0ebc245c25f09172d9c245c38f091732a4245cb83091700142454a3f8f821512490c2e50691212e5588aaa8ecf33143b3c767196901ce039884b8d82212e35f884b8f32212e51f895a8953264c49d43c592420f161e2884a89170f34245c391091712a42454a1f9192287a370c6e1175b0e545d6cbad0785300e407893497fb21040ea496192c22d2a5fdc8ed16b12ad665e8ab4895312a44a84bed92d22fb63c08aa2851b0a341cb4a558b6e295652a8bed876e)) (q (ReplayFast.packedGroup 6 0x2fe05f80c5978a03161f580c58d3a031651980c5940e03161898bdc817f259405fc967017f114405fc38f017f1bfc05fc2fd070901be4a9806f92d201be4ac806f92e201be4ab806f8f8201be457806f90c601be1fc806f934a01be4e6806f8b6601be3de806f92b201be4b3806f92ca01be299806e80d7256c035c6d700d7257c035c06b017f257405fc0f9080d01ae062806b81ae01ae36b806b81aa01ae4ac806b92b601ae36b806b92e201ae062806b94e601ae03580bf824602fe4ab80bf92ce02fe4af80bf837602fe10980bf837a02fe3fc80bf99ce02fe19c80bf98c202fe05f80c9883e032661380c9980203265f380c9957a03265ca80c9804203265fb80c991a2032647280c997f6032606c80c991b6032646e80c992a203263e880c989ca032611580c9829a03260a780c982a203265f680c98196032649880c996ca032665a80c995da03264f980c99b8e03262f880c9813e032622580c9931203260a180c9958a03265c580c9916203260648211893a08460e882118cee08465f98211995608465ab821191820846662821196da0846471821187d20846152821196f6084626b8211994e084665182118dfe08466608211997a084666f821199b608464b08211927a08464b982118422098e66a8263956e098e19e82639abe098e4b682639516098e6db82638826098e184844c84233334108c28904230a54108c085071d06f65f6896483771b5c0ddc95f037703e41fd40cb8236255a035c0cb00d7256c035c0c500d701ac0ddc1b3037706ec0dec1b9037b25640dec619037b254c0dec7c1037b098c0dec483037b05740dec0570a8906ee36b81bb92be06ee07c83fa834702f415440cb8dae032e4af80cb81f2032e6db80cb92b6032e3e880cb92b2032e4b880cb818a032e30c80cb92a6032e3e080cb80d6032e13180cb96ca032e22580cb8672032e04f80cb958a032e06480cb8366032e36b80cb98c2032e60080cb97ce032e06c80cb817e032e4af80cb883e032e61380cb91b6032e46e80cb933e032e1fd80cb9356032e0bd80cb82fa032e4ab80cb972a032e0dd80cb957a032e01080cb955e032e5f680cb9716032e5fb80cb92ca032e65a80cb893a032e46880cb97e6032e47280cb9182032e5fd80cb91c6032e4c480cb96f6032e65680cb998a032e1f480cb9732032e5ab80cb96da032e15280cb89ae032e65480cb9982032e66f80cb8196035e28280d792ae035e4b480d792b2035e4b880d794e6035e4a880d78dae068a065c7f901972564065c1b3019706e4065c211019725c4065c18101971394065c9670197339c065ca7701972584065cdc7019717c4065ca8b0197050c065c393019711ac065c1d101970574065cca301970144065ccbd01970a0c065ccdb130101ae062806b854601ae4b3806b81ae01ae4ac806b92e201ae36b806b92be01ae4ad806b818a01ae539806b92a201ae07d806b92a601ae5c4806b935601ae24c806b82fa01ae0d9806b817e01ae5a0806b837201ae0de806b841e01ae108806b8dce01ae2d0806b92d201ae30c806b813e01ae0c1806b830201ae22e806b97da01ae381806b92ca01ae226806b8be201ae53b806b860201ae0a1806b871e01ae1c9806b819601ae071806b80d60ff612b83fd87660ff644e83fd8fb21f6a06bc95b01af031406bc0bf01af1b5c06bc0fb01af26ac06bc95f01af1b9c06bc96901af117406bc2a301af035c1fec82107fb204c1fec8a107fb23a41a442a392b20a8e4b882a38dae0a8e28282a392ae0a8e4b482a394e60a8e4a881a392be068e3bd81a38916068e5e6871081af1b5c06bcc6101af256406bc97101af255c06bcc0101af02fc06bc95f01af031406bc41f01af2f9c06bcb9501af256c06bc7d101af186406bc09f01af2b1406bc0c901af254c06bc5a101af2bb406bc67701af2d5c06bc0fb01af26ac06bc7c101af25a406bcb0701af2d9406bcb6d01af0a9406bc4d701af2d0406bcbed01af32d406bc96501af141406bcdb701af309c06bcabd01af29cc06bc95101af126406bc1b301af06f406bc18101af139406bc96701af29dc06bcdc701af17c406bca8b01af050c06bc82101af0e4c06bc46b01af119445040c592b2031606280d78dae035e08b80d792a2035e09180d792e2035e0d180d792be035e07c8930818b1b5c062c95f018b03e4062c959018b25c4062c953018b256c062c6d7018b25a4062c957018b1f04062c9a5018b0fe4062c0c501af0fec06bcbed01af2c1c06bc96501af0ff425740c592d2031605f80c592e203164ac80c587f2031623880c588de03164d280c58dae03164af80c592b603164a980c58f82031607d80c5968203162d480c58b36031637380c5935603164ab80c597da031628280c5960e03164b280c5895e031606280d79156035e04d80d79042035e45080d78f4a035e43180d79132035e44d80d78dc6035e2d980d797c2035e25180d78c5a035e38880d792ee035e03880d792ce035e26380d78dfe035e44084b6818b1774062c5c5103102fe36b80bf92be02fe4ac80bf92b602fe4b880bf854602fe4ae80bf880e02fe32980bf82fe02fe10280bf8e3602fe05f80c581ae03160628947836a251e27e89478282251e202894789360e3a151c2a3128f25c44a3c3390b8112661a284998932259a151c9590547) (q (ReplayFast.packedGroup 6 0x25c40fec3f903fb107c0fec96503fb16c40fec86303fb255c0fec45703fb1b6c0fec95b03fb25040fec9cd03fb02b40fec09b03fb25440fec95303fb10140fec19d03fb100c0fec12f03fb11940fecb4903fb00240fec5bb03fb2f2c0fec95b03fb182c0fec95d03fb15dc0fe446588ca11c61168471977211c60fe847193a21212232c95b08cb182c232c95d08cb15dc0fe445792b2115e4b88457934a115e1fc845780d6115e19c84579206115e4b28457883e25a2056c0ad08af25a422bc0f908af03ec37640ad92b202b64b880ad87f202b64d280ad92ae02b6056845792d2115e1fd845789ce115e3c58457919a115e2d88457927e115e3da845792b6115e436845790c6115e203845792ca115e4ae8457898a115e2d984578a662542056c971015b255c056c06b015b0ce4056c953015b25a4056c959015b0fe4056c405015b2694056c94b015b139c056c41f015b22bc056c9cd015b2594056c863015b240c056c6db015b256c056c7d3015b06d4056c95d015b062c056c799015b1564056ca69015b167c056c925015b02b422bc7ad0105107e4a586f4882725a4209c8a108271f6c209caa70827281c209c449082701c4209c4ff01bd104602b8ad8815b06d4056c0e5015b02b441a43fd951613921d9c61f09c90e164be84e486fb0d441be43018f8e2592170c269177d07f650b81fc85472a9c1bd429596ae0e62144ccab0513238c144c8df05133314144cb7b0513135c144c3e90513329c56f428388a21702131c94912d101ae0358263929225a2108c7ef08e9072e4ad81cb861a28620dec393037b0f6457041a792ba069e0bf81a7840a069a0ddc3d908ad035e37180d790fe035e140879281930d1c2f840c58602104205fc84912b1027e4ab809f8a0e1212037ca4912bd01ae4b4806b92e201ae05f806b92ae01ae0dd806b80d601be037809f92ba027e064809f88a6027e466809f88ba027e062809f94e6027e4a8809f8a0a027e04f80d792ce035e3bd80d78e42035e24580d7966e035e07c80d78e22035e14080d7880e035e1fd80d7843e043a04fc971013f01bc04fc95d013f032404fc453013f02fc04fc957013f027c06bc95301af1f0406bc50501af06ec06bc45d01af29cc06bc95101af01ac06bc1bd01af267c06bc23701af2f7c06bc21f01af14ac06bc52701ad06f64b881bd817e06f65f681bd80de06f64ae81bd819206f60dd81bd88b206f622d81bd88ba06f606281bd837a072e07c83fa81af1f0406bc2e101af233406bc7fd01af0d2406bc89b01af226406bca0701af035c2c941bd92ca06f64ac81bd83be06f63ff81bd836606f63b681bd913a06f60a681bd828206f60a781bd916206f612d81bd851e06f604383b2837701ac0ddc09f03771afc37b40d78a8a035e26680d792ee035e5f080d790c6035e45d8912819325c4064c339019302fc2e0409f92ae027e4ac809f92e2027e05f809f818a027e539809f92a2027e037809f92ba027e4a9809f80d6027e3e0809f81f6027e2d5809f8b42027e2d4809f8b36027e04f80c98dce032620380c987f603264b480c98192035e06b81bb93ea06ee22e81bb900a06ee3ff81bb841a06ee4c981bb912206ee50381bb901e06ee4f78be081af25c406bc95301af01ac06bc0c501af03ec06bc5a901af166c06bc06f01af257406bc09f01af1b9c06bc5ab01af101c06bc0c901af02fc2e040d590c6244a064c8cd019325a4064c3450193259c064c50501931dec064c48b039503164a980c592be03162d580c58dba25a205fc959017f254c05fc9a5017f01ac05fc971017f0fe41f5409f81f6027e2d586ba80df027c037ca7300df2544037c06f017f25a405fc957017f1dec05fc503017f122c05fc3ef017f1c8405fc857113d027e035809f813e02fe07d80bf94f602fe07c895e813f254c04fc9a5013f256404fc971013f0fe404fc7c1013f22bc04fc9cd013f01bc04fc339013f255c04fc79f090901be4a9806f80d601be57d806f81f201be035806f92a601be4ac806f92e201be4ab806f813e01be03780bf94e602fe4a880bf8f8202fe06280bf824602fe49880bf900a02fe2a280bf954a02fe26680be818b2564062c953018b01ac062c957018b027c062c06f018b29cc062c951018b1f04062c619018b2014062c545018b2a94062c4cd017d027e4ac809f92e2027e4a9809f80d6027e037809f94e6027e4a8809f92ae027e3e0809f81f6027e2d4809f8b36027e04f80c58246031649880c5900a02fe4b480bf8a6602fe30a80c4813f256404fc971013f259c04fc969013f01bc04fc345013f254c04fc06b013f255c04fc0fb013f2fb404fc965013f16ac04fc3fb013f168404fc9f3013f166c04fc5a9013f29cc04fc951013f1f0404fc619013f027c05fc805017f02fc064c3c101931704064c45d0193032406acbc501ab226406aca0701ab264c06aca9709e1032624380c988a229fa062ca97018b2ecc062c775114102fe4ac80bf92e202fe4b380bf92d202fe03780bf868a02fe4a980bf80d602fe57d80bf92ae02fe07d80bf97da02fe2d580bf87f602fe0d980bf837e02fe0f080bf8f8202fe30c80bf900a02fe04f80bf831602fe5c480bf82f602fe2d080bf93e602fe37380bf8b3602fe2d480bf94e602fe4a880bf8b8202fe2f880bf88ba02fe0a180bf808e) (ReplayFast.packedGroup 6 0x22240b3c95d02cf078c0b3c28102cf11140b3ca4702cf195c0b3c00702cf119c0b3ca5d02cf059c310458980d616264b8858989ca162619c85898b82162609785898dee1ada272c9a509cb02ac459423b92ca08ee181823b858608ee11d827086bb209c1aec4e508d5093e1278968862b259c18ac5890629093e035824f92ae093e2e1824f8bb2093e4b8824f8672093e4a9824f928a093e371824f81fa093e36e824f849e0d764ad835d8b520d762e0835d934a0d763d6835d80ea0d76185837a849f1b74127c957049f01ac127c953049f2514127c0fd049f170c127c5d9049f1b8c127c5d7049f2544127c123049f16ec127c971049f0ce4127c24f06bb171c1aec5c106bb26941aec9cb06bb26b41aec96506bb145c1aec05506bb1eb41aec00906bb0dec1aec77f06bb0c2c1aec83702b9093e4ab824f80d6093e4a9824f928a093e07e824f8b86093e2ec824f8dc6093e2eb824f92a2093e091824f92e2093e19c824f825e093e37b824f8ab2093e2bb824f8d82093e45a824f8eae093e553824f8106093e04e824f8672093e3ab824f954e093e1bd824f8106093e4ae824f8a0a093e523824f92ca093e1ae824f8606093e36b824f871e093e2de824f8322093a36ec9570dbb01ac36ec9450dbb03f436ec5c30dbb176436ec9710dbb0ce436dc7390db7291c36dcaa7138d1b5e03886d785261bca33ec45d13bd19d64b8867587ea17c22b5cac50ad7254c2b5c8530ad719f42b5cc010ad711542b5c8290ad715ac32a463585861f5a30fc779154516ee4b485bb8c3e16ee43785bb929616ee2dd863592e218d619c863580d618d64a9863592ae18d6212863581fa18d62e08635908a18d63178635834e18d63e68635825e18d63ed8635832e18d62a286358dee18d614e8635855e18d6362888c8c3f01ac30fc5cb12ad182e267860b89b2182e4a8860b92ca182e02c83f68b7716ec4b44425934a109605584248b77259c2ddc9710b770ce42ddc06b0b77252c2ddc86f0b77255c2ddc5cb0b7703f42ddcb2d0b771acc2ddc0710b771bf406f43fb928a2f6a19ecd99067b356419ec965067b32d419ec1d1067b330419ecca3067b336419eccbd067b24f419eccd5067b2adc19ec49f067b357419ec637067b0ff419ec3c3067b18a419ec8c5067b0cf41fd45a9825e16a635f86f68b3727745cf42498eba0926124875a864f04e4193c0070bed0926124896481cb0394193c98d064d091612282e68b1719d4486457792a615de3b5857780aa0c021ddc06b077719044d0400b8042002e5fb800b91a2002e472800b9072002e5c5800b893a002e5f9800b9182002e471800b8776002e06c800b91b6002e005857796f615de656857791de15de1e8857796da15de5c3857796ee15de5f7857790a615de46f857789ae15de6548577872e15de6638577970615de3288577879a15de55d8b9a864f038c193c8ed064f0c9c04e45039a96140e6a685038ff613c6400848289d30c2c274c4fb0a8913961d186e288eb11d44a944c580fe09c21aacd4b06ab0d546a644b780e211220d4c36b0a2d02ee03580bb8de602ee07180bb835202ee05d8832895f0a0443d44a38cda128e349862e806700f401943338e2e0cce04e833289332c8407144878bae260a241c58b12b511d62a5847593aa0b12238c64712b9119622e848088af19044d0443b8ec210ee316843b8e0a279a20fc1890a1107f64a981fd8a4e0b1204dc7a5013725a404dc4130ead01ae0fe806b813601ae480806b80d6107e07c843a8827035c209c5950c5901ae035841392e2104e19c841392b2104e4ab84138136104e185841383fa104e4f4841392ca104e537841392ce104e3cf84139202104e4b4841386f6104e3d6841390c6104e42b889e87f7356c31a41fd83fa0fee4b483fb89d203f20fec06b03fb026c0fec30b03fb25c40fec33903fb0dec0fecaa703fb25a40fec93f1141069e4b481a792961e4204dc957013701ac04dc97101370ce404dc9590137026c0d3c1a703fb257c0fec0f903fb25a40fec12303fb046c0feca6103fb288c0fec96703fb037c0fec6ff127d069e0d381fd929625a20d3c0fd034f026c0d3c957034f25640d3c117034f25440d3c123034f01ac0d3c971034f0ce40d3c983034f11240d3c11b034f259c0d3c071034f1bfc06f40ad92b602b610e8b1c8137255c04dc09b015b02b40d3c969034f24fc0d3c959034f25c40d3c06b034f257c0d3c0f9034f06cc0d3c18b034f29cc0d3c951034f0fec0d3c215034f0ce40d3c5c1034f11740d3c1df034f14140d3c413034f168c53440ad815a069e4a58968815b026c056c959015b254c056c1b3015b1e64056c7f70ded026e4b8809b92b2026e4d2809b87f2026e04d80ad92d202b643785b08137256404dc97101370fe404dc9a50137255c04dc0ad0137026c0d3c951034f16c40d3c1a703fb257c0fec0f903fb168c0fec96903fb139c0fec93f03fb1ed40fec8cd03fb256c0fec40703fb25740fec5b30a65069e4a081a7834e07f607c843a834f25a40d3c457034f26940d3c959034f25c40d3c3f9034f25040d3c90d034f233c0d3c6db034f256c0d3c78b034f02b40d3c19d034f10140d3c1fd034f15140d3c057034f05640d3c41f034f08b40d3cb19034f285c0d3c559034d107e4a084ea83fb26940fec95903fb)))) (q (q (ReplayFast.packedGroup 6 0xa7e14f873f92d21cfe4bc873f8ee62a8a381c06d0e072554381c9650e070c24381c3c10e07270c224431d92d2252a159c965056725a4159c89305671894159ca9705671214159c5b305671dcc159c31d05671454159c2b30e7d1b6e38186db8b861b6e2eb86db8bb21b6e4a886db8ece1b6e4a986db80da1b6e4aa86db8b3e1b6e1fd86db92d21b6e37186db948e1b6e3b686db92ca1b6e4b386db97aa1b6e28386db83421b6e4b886db911e1b6e5a986da8edb1d2c3b6c8270edb25943b6c30913751d9e4a289688e071c0c3b3c6570ecf06cc3b3c7990ecf254c3b3c06d0ecf25543b3c59f0ecf250437b44cf92e2133e22984cf964a17021fdc70307f7255c1fdc4cf07f7172c1fdc95307f701b41fdc95507f7167c1fdc3fb0ecf25743b3c55912d10fee32b83fb92a60fee03683fb92aa0fee2cf83fb8e8e0fee4ad83fb87f625a2319cb290c651d864388761904e1d8615788a08e2f022c38bc0b1157d133e03684cf92aa133e2678717965a259a267c4cf0e2f0f0438bc9650e2f254c38bc06d0e2f255438bc59f0e85133e4a984cf80da133e4aa84cf8b3e133e267871792a21c5e27487178e8626ea267c4cf12ad1be6411878485a30b14168c2d10a89133e4a984cf80da133e4aa84cf8b3e133e56b84cf89fe133e26786f98df21c5e2c38717858a0b4616887168e07045c381c9510e0701b4381c9550e07048c3814741858a1d062a2874195261c5e16f8aa08e071c0c4ab471192fe0e0a382c93d0e0b1fbc382c2110e0b2adc382cd590e0b127c382c7f912d51c0e27f84488de7264427e46dd87b21b7659689668daf280c4ab439b8f060e6e27c839a8d53132c354c5350a99195e1fc89708c93286c4ae41378d8204de35f81378f3204de35b8137942e04de09b871a8c8f278c4ab4241848209c2310cabb0c431f444ad45bb89fe161a2d5caa70f49164e4ee8a3882cb05942c9c0cd0725163e30b8a7c8b1332b43b34521864a18ea062c3b5018913de3e089cc8947256c251c3a309471924251c95d0947191c251c4590947081452e448d80da257a243c0fd0b1d119e4cd86e2886b048c21ac907086b20dc21ac60302b10b8e4bf82e38b260e0216dc2db05c70b8c2a644098c8210264ad8409842610d21f7c33306770e4419dc2e911a90cce16d833385c6152a0e4c64b0a4106f61ed81bd92ce059e30f896880db254c036c06d02cf25340b3c7c102cf059c0dec1bd039320dc0e441bd92d206f64b881bd82ce06f603581bd92a606f603681bd8b5606f63e081bd8a9606f657b81bd929a06f619c81bd839206f623c81bd8b8e06f619981bd80ae06f60de833b92b60cee37b833b8cde093a0dec94d037b25c40dec957037b1aa40dec4e5037b05740dec133037b049c0dec77f037b06f419dc0090677215c28b433380d60cce0b3833383920cce4b88333884a255a127c9a5049f02ac4d041c992e2072619c85c082cf059c0e4c6bf0393254c0e4c06d039325340e4c5ab0ded059e4b48167849e059e4b8816782ce07264ad81c980d607264a981c980da072657b81c98b5607263e081c98a9607260e4833390e20cce4a983338f820cce4a683338b560cce37b83338e060cce4138333921224a20e4c0570393050c0e4c45d039305cc0e4c94d0393255c0e4c6f703931b140e4c6c303930ccc0e4c123039305740e4c77f03930f6c0e4c96703931dec0e4c3ef03932c5c0e4c8570393072419dc625067713dc19dc517067725dc19dc74111150cce361833382e60cce4a6833388920cce0e4833392f20cce3ba83338f4a2262127c167049f256c127c971049f01ac127c953049f01b4127caf7049f015c127c7c1049f2534127c5ab049f0ce4127ca71049f17d4127c0ab049f20dc127c6f7049f2684127c6a9049f23d4127c8b5049f0574127c77f049f0fd4127c401049f1e34127c0b50811059e4b4816780d6059e4a9816780da059e57b816789aa059e2d581678f82059e2a5816782e6059e4a6816792ae059e37b81678b96059e361816792f2059e3ba8790825f063454040fd8c8603f632280fd8dc62b8a036c06d01fb252c4b4406d80d601b64b8806d92a601b6127806d89ca01b603680fd867203f62d485c0817705d4336406d80da02ee4b4894a80db01ac036c97100db254c036c24f00db255c036c4e500db256c036c33900db01b405dc0fd0177170405dc5f1017704bc05dc14301771bdc05dc6c1017722d405dc0bb02cf25740b3c76f02cf059c199c9650667240c199ca1706670ccc19dc96706770f6c19dc4db067729bc19dc77f06770c0c19dc0b503b50cce0358333890e0cce5968333866625420b3c96902cf1f1c45340bb80d602ee4b880bb89ca02ee2e080bb825e02ee37b80bb8c5e02ee25180bb87ca02ee34980bb8c2a02ee45e80bb907a02ee1ca80bb891a02ee48c80738f9a259a036c06b00db25c4036c95300db093c036c95700db1394036c5bb00db0ce4036c5c100db17c4036c12f00db050c036c96900db1bdc036c0fd00db12dc036c44900db18bc036c6c300db065c036c58900db01b4039c96500e70c24039c3c100e7240c039c7d700e7270c039c0bb00e71eb4039c83d00e704144df406d92b601b64ae806d8ede01b6360806d88ea01b60b3806d907a01b6336806d867601b6039806c82cf25a40b3c74b02cf) (ReplayFast.packedGroup 6 0x15642c9c7990b27164c3c4c95d0f1302a40ff473992d21ce64a5873997da1ce64b2873992e21ce64ac87398ef61ce64b3873994ee1ce6035873992aa1ce656887398b4a1ce60918739944a1ce602a87398ab21ce63cc87398b261ce64ae873983661ce64ad873981521ce6457873988f21ce65eb85d28d630d5c48745678ace1ac635887398c662562358c9690d63255c358c5d90d63170c358c9450d63291c358c30912c9159e036856792aa159e4b4856792e2159e4ab85678462159e2b386b18e721ac635887898c661e264ac878992d21e264a587898596280239cc06d0e73255439cc9690e73255c39cc1230e73253c39ccad10e73228439cc3170e731e2439cc5c30e711e264b8878992b21e263ef87988acf01b42b3c9550acf25c42b3c1230acf2a9c2b3c5ff0acf25942b3c6b10acf159c3c4cad10f1325643c4c7df0f311ac64a986b1945a0dea2eac341113d14661578b268597255c165c6ff05971464165432386461f22207c30b14f10d1621f85b081c3084c070c20b008d00fe45e840e807301c401cc1b70073010401cc03f007300e4070c4ff01c1011e023834581f225aa073c07101cf03a4073c0e7068b0d1428c436b8f120e52023c04706d718bc1b5c36b0bab25742eac9570bab16cc2eac06d0bab25a42eac8570bab01ac2eac95d0bab08d42eac9470bab1f6c49f436b92b60dae023836b92ba0dae035836b917a0dae320866c817702ec41e4047808e0daa21bc95b086f257421bc641086f10dc2eac9470a2d0dae4b4893e808f2574023c95b008f1754023c6b1008f011c1b5c34106d7256c1b5c95d06d70dac449c06b1127011c449c6411127255c449c517112710dc3d246b181f225aa095cb4d025704ac5a7451199521fba1b5c6b116350cb63718bd2808f1234023c971008f03e4023c339008f2534023c95b008f25a4023c32d008f011c1b5c96706d71c9c34e404792d2011e4ad804792ba011e1b5804793d6011e0368047846a011e10a804780d6011e4cf804782f6011e55380478a22011e3208047849e011e38580478b82011e1ec804788ba011a1b5c32d06d725741b5c95b06d701ac1b5c64106d7255c1b5c95306d7093c1b5c36b112708d4449ca0514f50dae10a836b8bb20dae4ae836b92b60dae320836b8fb60dae4a3836b8a2e0dae1b58a68910301ac440c5cb12ad159e2eb856792a2159e1e08b8e89bf0ae42b3444592a211164b2844580aa137a0c9c95b032725740c9c19308890ebe44083ae8827104c37144a3912625a221ac64309450b1e4d2843483930b1c0e440e581ca2552255c4ab12ad0e6e2ce839a83770ca40dd41cb85f2072a470c2b711c11996332895885a315c41684973934a2a0a4b6c30b15e11f2e3e5806a911f223c035496b80da257a2b3c2cd0acd2536185894d929a25ae4b3896b89b6254a4a6c33915911b3e1af8ace8bab17544af432d80da0cb64af832d81f20cb21a1c74d02b90cb6036832d80d60cb64af832d862e0cb64ad832d92ba0cb6320832d846a0cb61968343842a0d0e4ab83438a2e0d0e5348914865b0d0c196c32d0d9d251e1af8a3c8a5b20e4296c52d05292506546894182b22506027846a8b6f01542dbc5b7128311ac0ac492592a22496034849692030854480c6b7046d0b9e173838291db13fc476c11712a122ae4b288ab92ce22ae11f88ab937622ae374846a914f1f2c035488f9456255a136c8b304db09b44d045678ace223e3fc8954910311cc440c67711031244440c88115d9222e4668a9c91031fe41e5418d92b206364ae818d830e06364cc818c85cf0b9c3ca47c98f920e3a3eec9590fbb02643ee487b85ca18fa430c95f10c3084c11b422184421802424c9a51093195c33048478b0e211e3728bc08c0b015c302c8710c0b18140ac447f934a11fa422c955108b141c5974835809e00d23cdc9530f3701b43cd42f78a2e20f2179c39105e70bcc17bc2f7126d20ce27f895690471a34411c18f13f5206655c8956851b259c146cce70519204e325854e900b2f9c402c0ab17c91fe656a87f993ca2b4a3fbccab0fef328c3fbccc515691fbe66187ef99821fbe3d88ca28fb325543ecc5830fb31f943ba47d7922e18023e6c6e30fb51ef61a387bd88ba17023d4c95b0f5308140544283850625c20f7c3db0f5107264ae81c983de072643081c98c4e07223c9c77f02b91e4649f89688eb3141c3ac478d908e05623c5c04103ad1aa635489528eeb25543bac3910eeb1f8446a476f831606ca0c6c38f031b2afc0c645e993ee17a64ab85e98a2617a20c6c18d14ad1d9e4b88767880a1d9e198856486fb0cc41be441180da10462088954834f069c3b3c2af105515962b289708b2725045ed458f8b1e164a39fc3b10e0711cc381c6770e0720e4381cb8b0e071274381cbf30e072304381c8e30e072dec381cb570e072db4381cb870e072ddc381cbef0e07214c381c8df0e07135c381cca90e070084381cbf70e072344381c8e50e072fec381c0d90e07239c381c8dd0e0732b4381c8ef0e071624381c3e90e07097c381cb830e0729d45ce46db85721b6e3a286db87620e5a319c957053d0c7636f831d8c6625da14fc953053f01b414fc955053f167c14fc6db053f0c7414fc703053f25a414fc39b053f1bdc14fc475053f0a7c39fc4cb0e7f15143e3429f8e96)) (q (ReplayFast.packedGroup 6 0x2a9c017c971005f08b4017c23f005f0154017c02f015f1b74057c62f015f0f6c057c9c1015f02f4057c293015f1524057c317015f0e1c057c8a9015f1394057c5c1015f1afc057c8b5015f256c057c77f015f02bc086c8cf021b043409bc277026f17ec09bc3c1026f0c2c484410d92d204363c0810d92ca043602a810d81220436084810d957e04361c7810d87260436082810d80f604361d1810d852e04364a9810d872a04361e0810d8f822462057c6bf015f067c05740bd92ca02f602a80bd822e02f60a080bd829e02f659d80bd84ee02f608480af8d7e02be0ec883c805f1e04017c965005f0154017c77b005f259c017c23f005f13fc017c071005f2b44017c5a5005f2a9c017c971005f1cf4017c0af005f0cfc017c4e5005f11f4017c6bf005f23d4017c02f017b043405ec141017b1af405ec14f017b2cec05ec0bd03b104364ad810d92ca043602a810d847e04362a4810d806a0436022810d871e04363bf810d810a043624d810d80ba11aa017c95b005f2594017c055005f08fc017c4ff005f01c4017cacb005f177c017c02f021b02d4086c14f021b2cec086c9fd017b042413b40a7845a029e11880a78246029e4ab80a78ace029e4b480a79296029e05e80a78b96029e2eb80a782fa029e0bd80a7821a029e09b80a797da029e0d680a7962e029e3cd80a78dee029e053826184c20fce565891884c325a4130c94b04c3255c130c5d704c32544130c96504c30154130c12304c31ddc130c51704c31f6c130c00904c3174c130c77f04c3256c35f40a792a2029e4b280a78ef6029e4b380a7847e029e55380a780aa029e4a580a792e2029e1df80a787b6029e13080a78b8e029e5c780a782ba029e04280a784ee029e2fa80a78556029e00f80a78d7e029e45a80a792da029e29280a7803a029e03180a792ea029e4ad80a7871e029e19080a7814e1e2a0d6c957035b25a40d6c94b035b170c0d6c5d9035b0fcc0d6c1ad0ab32a9c3ab43f380da25520d6c957035b01c40d6c5d7035b25440d6c969035b252c0d6c137035b2fb40d6c965035b01540d6c5c3035b17640d6c971035b048c0d6c507035b259c0d6c1ad07e708fc1f9c3d907e70f6c1f9c6e3062f25a418bc7db062f209c18bc74d0ba504de4ab81378b9604de2e181378bb204de2eb8137826e0c5e1f98317862e254a1f9c96907e7252c3ab431780e20c5e2eb83178b860c5e2ec831792d20c5e4a5831792e20c5e0918317954e0c5e1bd831781be0c5e18583178b3e0c5e48c83178ed60c5e28b831780120c5e37182a38a0e0a8e4b382a380e20a8e4a882a392d20a8e3ed82a3904e0a8e3a582a38ba60a8e4b282a3850e06ae11f8bc6826f25a409bc94b026f255c09bc62b026f2c5c09bcaa7026f020c09bc37b026f0c2c09bc919026f254c09bc06d026f1e6c09bc777026f16cc09bc56d026f255409bcb01026f1bdc09bc74b026f257409bc587026f152c09bc545026f259409bc207026f0bbc09bc1cf026f073409bc173026f0c0c09bc445026f033c09bc4e1026f0fcc2b4410d92ae04364b8810d945a254a05ec567017b25c405ec22d017b08c405ec0bd021b01ac086c957021b2554086c953021b167c59240bd92d202f64a580bd8ab202f605e810d860e043617d810d8636043618b810d8ba20436450810d86160a8a05ec06b017b255405ec969017b252c05ec971017b255c05ec123017b02f4086c967021b141c086c167021b2594086c903021b043409bc37b026f129409bc5d50f590436315810d92b204364b4810d929604364ab810d86160436181810d923204364a9810d8f360436308810d8b66043637b810d92ba04360c6810d8f0e04da05ec969017b252c05ec971017b048c05ec6ff017b020c05ec37f017b0dec05ec30b017b246405ec0bd021b2594086c729021b21b4086c9a5021b06ac086c1b3021b1704086c07b021b00dc4d940bd92d202f64a580bd8dfe02f61bd80bd861602f61bf80bd810602f603580bd92aa02f64ac80bd92ae02f609180bd92a602f653b80bd860602f620880bd8b3e02f637b80bd8b2602f64a880bd847e02f605e810d8a0e04322c9c06b0b2725542c9c59f0b27255c2c9c4ff0b2714cc2c9c58f0b2716cc2c9c5870b2725742c9c0cf0b2707ec0c6c5a9015102f64b480bd929602f637f80bd80d602f64aa80bd92b202f64ab80bd824602f611f80bd821a02f64e880bc821b25a4086c957021b09a4086c62b021b227c086c395021b163c086c5b3021b1f6c086c827021b1d2c086c009021b0634086c5d3021b043413b40bd847e02f603880bd8bbe02f62a480bd855202f655f80bd817a04da2acc06b0ab325542acc9690ab3252c2acc9570ab315642c9caa70b2722842c9c7a50b270d042c9c3170b27227c2c9c5070b271bfc4b3455992d215664a5855997da15664b2855980d615664aa855992b215664b8855992ae156609185598ab2164e45085938f4a164e1a0859390e2164e18b8593913e164e038859393a2164e283859392a2164e4b3859380aa164e11f859394ee164e2e985938dd21d322acc9690ab3252c2accbed0ab325942acc06b0ab325542acc9590ab325c42acc9570ab3048c2acc77b0ab3259c2acca770ab31ce42acc9510ab31b5c2acc5330ab3163c2acc06b0ab325542accad10ab316942acc9590ab3) (q (ReplayFast.packedGroup 6 0x29444b3424184821e82131c21504c722f4131c8bf04c7098c4e746bd8f82254a359c9590d671394359c5cb12ad1a063c78681813a03a231ac3350c69199e49f882a84931e8c124c24917d5193607c864d81c206b2240c3d90901025e04b864d8f3a039a319c6411341187e07c861f954e187e45389c68bf72e5424e45eb860a282a294c52917d117564ac85d58e8e17564c880be8b7716ec4aa45bf919e16fe20689088b53257c2d4c20b046d118e24e846388c616a65cb85a9957a2e1a2d3c32f072116964b285a5861216961e089c2865f29644ac432385860c8e3e28323865e0c8a290c52112e1164e4b885938312164e0ef859388f6164e1988593864a0e3a2b4caa71611130e261868a82bf1ccc0afc88b02bd104620881588acf1d1c2b3c1b30acf062c346410382b2040e08181608ab325742acc6410ab31b34300453d96da14f65b7853d96ca14f62f58b928867263c219c6410865145634085158cf60d2227ac51509eb21941f044af8cce256224bcb3d0a11120e4ab84838b7e0f92238c56f1461103e49f89ac87e725a41f9c93f07e7048c1f9c5c307e7174c51b43f1827e0fc63b6895086af233c1abc40d09cd0c5e20181b2842f05ec10bc217046d086610c831781ee06b211cc6410edd06b60d68238855b2c0c483429392a60a4e40d85a684cf1dfc133c95b0d7d098e102848284c301b4130c95504c3046c4ab41bd92be06f63cd81bd8dda25a2097c12f037b06f4130c95d04c3255c130c31704c32284130c50504c31c94130c7eb07c106f622e81bd92ae06f619f81bd92ce06f64b481bd8f8e06f609781bd84c206f613181bd899606f622981bd88b206f618b81bd89ca06f658f81bd8fb606f61f881bd8c5e06f622481bd837a099e44d82678dbe099e2cb826784ce0a4e2a582938a5e0a4e12c829396420a4e1138293926e0a4e46789fc84cf0a4c133c96904cf0984133c26304cf0854133c22b04cf0814133c20d04cf0fcc133c92701ad098e4ab826392aa098e246826381f2098e4b48263927e098e18b82ac84c3098c5f6412f84c204be19f812f92ce04be4b4812f92e204be3e3812f914204be5f6812f82b604be19a812f8bfe04be0978266867f187c4b4426784c2099e4ab82678526099e0178267867e099e3e3826782b6099e1f9826792d2099e4b8826786ae099e11a82679532099e3ed8267842a099e4488267862e099e44482678dc6099e3178267939e099e133840f8502103e203840f841a103e493868c86af0a4c1abc7c706af244c1abc15b06af00bc1abc54506af25a41abc23506af17041abc6e706af1f6c1abc45d06af0d5c207c889081f249c207c20d139d0fce4ab83f392d20fce4b883f38bb20fce36b83f3967e0fce45e83f3820a0fce45083f392a20fce4e583f38cda0fce0c583f388f60fce08d83f3954e14f219fcbed067f255c19fc969067f1f1c19fc15b067f0ab418bc5d9062f170c52342ad92e20ab64aa82ad86720ab637e82ad896e037a149c5f9052712344aa426192d224fa118c0e1046908b6467898e82b703ec2a2410b82b2042e085815a835b00bc11a419f868e2c8a01cc099007104de4aa81378bc604de37281378afe04de2cb84f4805f00bc4ab412f934a103a086c64d08e102be22e8850814f2afc053c38f014f04bc1c9402f814e00be4b8802f805e02be28d86b2805f08c4017c22d005f029c017c02f015f02bc086c9a5021b25a4086c94b021b25c4086c953021b01b4086c955021b2cb4086c967021b136c086c137021b06b4086c86d021b215c086c965021b22cc086c10d033f11bc0cf41ad934a06b645788b2833f26940cfc449033f1bfc0cfc287033f0dec0cfc965033f21b42074137934a04de4a58137846204de2d18137859204de207837a815f25a4057c94b015f25c4057c449015f146c057c5f1015f1704057c143015f02bc09bcb2d026f13fc09bc4f9026f259c09bc951026f1bfc09bc3db026f020c09bc37f026f0dec09bc0b3026f0c2c09bc953026f1e6c09bc5a9026f2d9c09bc95b026f1b1409bc6c3026f1dfc09bc197026f04dc0cfc307033f0bec0cfc8bd033f04140cfc6330ba1065e4ac8197957e291209bc79b026f112409bc62f026f065c09bc969026f252c09bc76b026f151409bc54b026f05cc09bc977026f1d8409bc1a7026f057409bc117026f20f409bc0a9026f076409bc2af026f0ab443a40af80da2552017c02f015d0436224810d944604365dc810d8236043627f810d833a125a057c0a7015f01b4057c955015f25a4057cad1015f1b14057c5a5015f253c057c953015f2bdc057c7c1015f152c057c449015f1e94057c173015f13cc057c4f9132502a631780a98f4a02a61a084ae805f25a4017c781005f2594017c77b005f259c017c94f005f25c4017c0a7005f08b4017c231005f01b4017c955005f2b44017c02f01532564054c0af01532544054c0550153045c054ca25015302a4086c0bd021b22bc086c863021b215c086c449021b2ee4086c19d052502f6363897081532564054c11701531afc054c0a9017b257435b40af92aa02be27f8448805f029c017c06d005f2554017c449005f13fc017c951005f25a4017c94f005f029c017c06d005f2554017c231005f1124017c4ff005f01c4017cad1005f1e04017c965005f1dec017c967005f) (ReplayFast.packedGroup 6 0xfe466803f911600fe01f80af815e2ce2060c0f90359027604e80c180e6030603580c1927e030643780c19212030646680c192b603062d880c1943e03061b080c18672030654c80c18182038e07180e792ba039e48080e781f2039e37b899e81c70814071c06d046d030646680c192b6030603580c1805e030633380c192ae030644480c1925203064e780c181f2101a04ec073013b24fc04ec339013b01ac04ec76b013b038c04ec09d0183256c060c07501832694060c5c10183114c060c0c101cf0854073c0f903590276071809d813a039e01780e781f2101a071c0e301cf0854073c0f90359038e02380e380d6038e03980e3927e038e07280e38a8a038e3b580e38a96038e19c80e38c9a038a072c30701cb0bec072c8bd0ba1038e4ab80e392ba038e05a80e382e6038e49f80e380d6038e2d980e381aa038e48380e38ba6038e09a80e38efe038e2e380e388ba038e4e780e38d4e038e18880e39112038e44380e383ee038e3ab80e3926a038e1d080e3890a038e0cd80e38562038e0e6897681ab255c06ac95d01ab01ac06aca9901ab29a406ac65907c103064a980c1927e03064ad80c1919a030603a80c18d3a030640d80c19336030645f80c1890e174a05ac93f016b0c3c05ac30d016b0be405ac84f0f690276039809d8ed602762a2809d927e027619c809d8c0a02760ac809d82c2027634e809d906e02764ad809d8efe027607585f080e703e4039409792ae025e2e183e4812b02d40ee4073867201ce0368073846201ce0d68073842a01ce0358073812a01ce03980978be2025e23c80978446025e1fa8097812e0276127809d886a02764a9809d80d602764d2809d877602764ae809d849e0276322809d88ba0276466809d86920276171809d927e02763dd809d81aa02ba04bc073012f11e404bc45d012f17c404bc3f5012f01b404bc09d012f255c04bc095012f06b404bc215012f08c404bc06b012f256c04bc09701832594060c3c101830304071c4e501c7048c071c5d701c7170c071c95101c70154071c15d01c71dfc071c0091391025e2ff8097961221b2039c09500e701cc04bc965012f17fc04bcb0910d901ce04a807380e6025e2ff8097961221b2039c3c100e7255c039c09500e706b4039c21500e7254c039c06b00e701cc04bc205012f256c04bc8cd012f038c04bc5c1012f113404bc45d012f079404bc93f012f141404bc67d012f083404bc899012f222404bc89b012f025c072c7c101cb1fcc072c7f501cb098c072c91301cb218c072c0af01cb104c072c27d01cb01c424c409792ae025e49f80978a0a025e03580979112025e28b809792b6025e1bd80978702025e55380978dfa025e046809791fa025e4318097966e025e2098097812e1992071c09501c701b4071c23101c706b4071c07301c70814071c95b01c72334071c06b01c7255c071c21501c72694071c24f01c7190c071c64501c7038c072c5d909c9038e1e080e38dc6038e07180e59286039639080e58f4a039649980e592ce039655380e5901a039617180e5901e039640480e58ed60902071c37b01c71eb449f4073812a01ce04e807380e6038e06080e387ea038e02380e38782038e4ab80e380d6038e27280e38bae038e2e180e392a2038e37180e380aa038e39480e386f6038e49f87ac818301ac060c95701831764272407392ae01ce1e08073812a01ce0d68073842a01ce035807392a601ce2e08073889a01ce22e8073927e01ce2828073919e01ce5318073911201ce3bb8073939e01ce4318073820a01ce45e80738f3e01ce0398912813b025404ec06d013b267c04ec1ad013b085404ec06b013b038c04ec0c1013b259404ec09d01cb1174072c86f01cb2c24072c88101cb187c072c94301cb1b74072c95701cb2244072c88901cb273c072c15501cb055c072c8bd0d8d038e0d680e3840a038e4ad80e380d6038e4a980e3813a038e22e80e390de038e58480e3927e038e10680e3961a038e30f80e38d7a038e3f980e3901e2caa060c7cb018321cc584409d8b82027623d86b2812b10fc04ac095013b01b404ec1ad013b267c04ec215013b254c04ec5c1013b079404ec09d01830c244b2409d92ae02764ae809d8b82027622e809d80d6027617f809d860a0276060809d8d4e0276306809d927e0276523809d90ca04ba04ac095013b257404ec0e3013b116c04ec309013b259404ec2ff013b0c1404ec06b013b1bb404ec951013b255c04ec09d01cb1a04072c0e701cb12dc072c26901cb1764072ca47127d038e2e0843e812b06b404ac06b012b0254071c95b01c7011c071c64101c7079c071c24f0b8102560d68095842a025610280958e4a025639e8095812a038e1848964812b117404ac0e5012b288c04ac3e5012b03a404ac0e3012b1ce404ac0950ad315d42b4c8690ad321942b440e592ae039603580e58b86039639c80e592ae039603580e58bb2039622e80e585fe039607285758aea1d36584874d954e1d363bc874d90d21d364b3874d812a1d3644780e88aeb255c2bac8590aeb16cc2bac57509091cf62e0843e8e73250c5db472992861ca609187298b861ca62ec872982ba1ca637187298efe1ca63908bba8e4b01ac392c9510ddb255c376c5d70ddb288c376c13f01c51b763ed886e8d8f2a9c363c77b0d8f22a4363c2710d8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c0f2c51903cb07940f9c4c903e7132c5d441e5808e079608681e5842a07962cf81e58a8a079616281e585be079633781e58a6a07964ad81e583b607962d281e5824e079637581e58f72079607981e593ca07960b783b6839f0fc402341a5807e069602381a592ae06962be81a58892069616881a58bb2069630285da8203011c080c03f0203255c080c4f3020325ec2c340fd808e03f62cf80fd8dee1ada07cc04701f3255c07cc13f01f3254407cc96901f3035407cc59f01f303e407ec0f301fb209c07ec29f01fb222407ec89105ed03e64ab80f98b9603e614f883c81e705642bb40e9861603a622680e987820c0206ac04701ab00bc2fc40c790fe031e446860681830cc4060c4050be102d60f980b5839e27ea04ec58b095d01ce4b8807388a611f2036c6fb107d01ae01f8aea808f255401fc957007f123401fc971007f035401fc03f008f01ac023c339008f011c036c0c100db079c2e0406b81aa01ae4ad806b80d601b601f806d8c8201b61278970807f25c401fc969007f01cc01fc0d5007f256c01fc8cd007f01ac01fc03f00db031c036c0e900db139c036c9a500db17d4036c5c100db050c036c09d00db03ec036c1ad00db25c4036c0e900db00fc036c96900db01ac036c07300db0354036c95b00db011c036c0c700db2334036c4e700db17d4036c9a500db1704036c14300db0274036c0fb00db2a64036c95300db03cc036c06d016b259405ac93f016b02d407cc7ff01f3083407cc90301f3222407cc7fb01f3200413140e992d203a606a80e992e203a603980e981d203e64ad80f9818e03e608080f9927e03e64a980f983ee03e603580f9919a03e64cd80f9861603e607c80fd91f603f626d80fd8f8203f63d980fd86f603f64b380fd954e03f606080fd842a03f607e81a5934206963cf809a820325c4080c073020324fc080c95b0203254c080c69d02030c2c080c0f902031f04080c6fd06f503ce4b480f3927e1412063c33912e100fe4b8803f81aa00fe023803f80da00fe65a803f92ca00fe063803f807e03ce22c80f392d203ce03980f381d203ce49f80f380d603ce4ad80f3919a03ce4cd80f392a603ce0fb80f3820203ce2e080f383ca03ce4d280f3849e03ce10a80f3953e03f2063c0f1018f03cc385406d92e201b64b4806d80e601b606a806d92b601b64ff8952807f30a401fc0d5007f25c401fc969007f01cc01fc0e9007f24fc01fc06b007f256c01fc8cd007f266c01fc03f00db0744036c39300db0e8c036c6e300db254c036c10100db07dc036c0f900db0304036c21500db02d4036c9b100db0bc4036c4f1120500fe4b4803f81d200fe6e3803f9b3200fe4b8803f80e600fe6db803f876600fe5ca803f81aa00fe4ad803f97fe00fe023803f818e00fe49f803f80d600fe466803f933600fe1de803f8a1600fe060803f842a00fe010803f8cf200fe46d803f807e01b65b2806d909a01b64a9806d958a01b603681a59052069663081a58796069646e81a5892206964c281a5852a06965ab81a59716069624e81a597f2069646881a591ca06965fd81a596da06965c381a596ee06965fa81a59182069647181a596f6069665381a59982069608081a5816a06966ac81a583ee069628181a581f206963fb81a589ae069646f81a590a606965f781a597ca069640281a5834a08c608b82318b8208c64a882318cfa08c619b841283ef01ac0fbc8bf03ef1eec03a40b5842a02d607480b592e202d64b480b580e602d606a80b592b602d646680b5808e02d649f80b580d602d61f580b58f8202d654c80b5816a07de10681f78ffe07de3fa81f78fe607de444826282030ce44b8403f92e200fe19c803e81ab03e406a40df8896037e5a380df9716037e24e80df97f2037e5fa80df91ae037e47280df97f6037e33c80df91ce037e46e80df930a037e5f780df918e037e2b5828881ab01ac06ac97101ab25a406ac0df01ab22f406ac93f01ab039c06ac1ad01ab085406ac50501ab0ce406a40df81f2037e07380df92ba037e4a980df80d6037e4b880df92d2037e04b80df835a037e10a80df80e6037e07480df881e037e49f80df83ee037e08080df8bb2037e28b80df8b66037e37180df8eae037e00480df922a037e2de80df926a037e55380df8672037e4a680df813a037e03880df8af6037e40780de820325a4080c971020301cc080c93f020301ac080c44902030f84080c86302030394080c7eb02032c24080c4db020107de4b881f780d607de09181f78a1e07de45981f79262225a0f2c95d03cb25c40f2c06b03cb11640f2c5c103cb11e40f2c24f03cb058c587419b8eba0922074c48d01d301b4074c0f9046103864568968807f00fc070c06b01c3255c070c5cb096d00fe246803f81f200fa057c969015f199c057c93f015f0d84371403f92e200fe4b4803f80e600fe437803f81d200fe2e0803f88ba00fe035803f835a00fe10a803f81c200fe01f80af961202be33380af927e02be4ae80af954e02be44880af911202be057819b86f6066e06f819b8616066e1b0819b8b62066e484819b942a066e45f8a1c815f01ac057c957015f273c057c0af06c103a64ab80e992e203a603580e98b961392073c2050359038e1858344815f1f044a9403f842a00fe035803f80e600fe49f803f840a00fe4ad803f89de) (ReplayFast.packedGroup 6 0x11a246c03f11a911f601f857c88cf26f4023411b8236011a212ca21008d04fe09f8046882300fc50643fb807e15521eac03f0ab908f611e8046877f270c02343bb8f5e011a08fc06b023d0eae03583aa875b01ac1d643a180d60f521c4c03f11090d1642a8046850f0a1c02343398c4e011a067c0cf008d0cde01f86e48623178c02343078dbe011a180c4f9008d0be6279804685ef1fa402342e3807e160a16fc5b9008d0b7601f857e85b7141c02342c78fca011a158c7e1008d0ab627f804685131674023427d8b2e011a133c5a1008d098e2bc804684c3167c02340a3807e028a124c561008d09062ad80468463154c02341f78ade011a0f9c563008d07962b98046839f15c402341a78abe011a0d2c557008d063601f858682c300fc2be414b8ede256208ec54b023b23ac34541038206047616d811d92421532081c2db02070b741a440fd9552011a07cc04701f31d644b340f3808e03ce4ab80f38a0e1122054cce701531d54672404b8152012e02580f392b203ce1fd80f3808e03ce02580f38b3e03ce4b480f38dee03ce07980f990de03e64d280f9921e03e630d892881e7011c079c0a901e7012c079c59f01e71bdc079c95701e72564079c79901e72254079c1b301e723b422440d5807e035643d854a8093256c024c0491499012e023804b809603564ab80d58b3e035637b80d581aa03ce2fc80f3815203ce4b880f381e603e607c80fd81fa040e41b841081fb011c07ec6c101fb06b407ec97101fb167c07ec15b01fb2c9407ec05701fb17c407ec5c101fb056407ec16101fb040c07ec0eb01fb23d44ec40f992b203e60d980f9915e03e6302854481e7011c079c95701e702a4079c11b12b1012e023804b92ae012e054804b92b2012e08d804b808e012e3e3804b92ca012e4ab804b81aa012e546804b8616012e4b4804b92e2012e02580f380e203ce27f80f3938603ce28380f38a3603ce4a880f390e203ce4ca80f392ce03ce37e80f3847e03ce41a88aa809700fc025c047009725c4025c0a900972564025c04b01e7100c079c59f01e71bdc079c6c101e71f1c079c96501e70354079ca8d01e71eec079c7b301e71e64079c58701e7220c079c9e501e705bc133404b808e012e01f804b92ae012e4b8804b8152012e3e3804b92ca012e06a804b951a012e3dd804b8f66012e185804b8b3e012e37b804b8d82012e0d9804b964a012e02580f38b8203ce47a80f3831a03ce23580f392ba03ce4e18882815302a44b840c7898e031e1ad8550815300fc054c0470153031c054c12301530354054c59f0153255c054c5d9015302a4079c96701e71b94079c50701e715f4079c2d101e718142ed40a9808e02a62cf80a9815203ce06380f392ae03ce2eb80f392a203ce2e580f38aee03ce37b80f3824603ce06a80f382b203ce43880f381e603e600480f991ea03e61ec80f98a2e03e61c480f98d62209a079c04701e7167c079c0c701e7175c079c95101e7172c079c57701e7048c079c0d501e70564079c16101e71bdc079c0f301f31f1c07cc96501f30efc13340f3808e03ce2cf80f3815203ce06380f38bae03ce4a880f38b9603ce2bb80f3824603ce06a80f382c203ce37b80f381e603e616380f98be203e635f80f987b6275a079c04701e7167c079c19f12ad031e02380c789ca031e06a80c78b3e031e37b80c7965a031e4b380c7818e03ce07980f990e203e609f80f992a203e62bb80f9817a03e647a80f98d7e03e63c6895a81e7011c079c0c701e7167c079c6f701e702a4079c96901e70354079c13f01e71f6c079c95101e715dc079c04701e718bc079cb2d01e7259c079c95701e71394079c0f301f320f407cc11b01f302f407cc16101f323d407cc6bf01f3256c07cc77f01f30f6c58f40f3850203ce4948466818f011c063c0a9018f25a4063c5f9018f167c063c6f7018f255c063c0f3018f22f4063c6c5018f1b0c063c047018f25a4063c86f018f167c063c101018f18bc063c7db018f069c06340f3807e03ce02380f390de03ce10a80f38b3e03ce39980f390f203ce48380f3921e03ce33680f3855a03ce18580f38ce203ce44280f383b203ce0a589c2815302a4079c12301e703cc07cc261107903ce02380f3815203ce09180f38bf203ce2cf80f38dee03ce10a80f3821a03ce09f80f38c5e03ce4a880f38d2603ce08e80f3822603ce07980f994ba1afa079c83b12b902a64ab80a981aa02a605480f389ca03ce42480f3884a03ce2ec80f392a203ce3b180f392ca03ce32b80f3934a03ce1368a468153011c054c03f0153255c054c5f90153167c054c6f701530354054c0f9015304fc054c951015302a4079c0fd01e7073c079c6e501e7160c079c58701e706944b340a9808e02a609f80a992a202a64ab80a992d202a64d480a9914202a607980a98b9602a643380a8839f00fc0e7c047039f167c0e7c957039f1bdc0e7c6c5039f04040e7c0fd039f1b940e7c587039f259c0e7c4f9039f14640e741a5808e06961a381a5821a069610a81a58b3e06960f981a5858a069633781a58a6a06964ad81a583b606962d281a5824e069637581a58be2069607981a587b20eda07ec04701fb167c07ec95701fb040407ec13f01fb254407ec0fd034b1bdc0d2c5f9034b03540d2c207034b06940f2c4f903cb141c0f2c96703cb)) (q (ReplayFast.packedGroup 6 0x11541d5c46d07570fa41d5c3cd075701dc1d5cb830757336c1d5c211075728441d5c01907550f0e66a83c3956e0f0e24f83c39aba0f0e31b83c387860f1646283c5870a0f161e983c58c520f122c3c04b12a513c616f82dc89d72c244b443ef912216b20d1c81b0a0d05d6172854a814f254c02dc17500b7161c02dc95700b725c402dc8bd00b7269402dc05b014f0c2c053c7c7014f23ec053c19f014f1704053c5f1014f050c1f7405b82ea016e2c3805b92ae016e275805b814e016e4b8805b8096016e02d81a3842a068e4d281a38cbe068e0d184f1921213c611a84f1833e13c60ad84f18b8213c62f884f192d213c62a584f182e613c602b84f1828613c643684f1844e13c609f84f1820213c622484f192ca13c64a884f1860213c608b84f1859613c64c982a28347161c0d1c05b034723a40d1431f91920c7e46584f0834724a43ed405b82ea016e2c3805b92ae016e18f805b92ba016e02d81a391d6068e47481a3919a068e4ad81a3919e068e0d1859d82fe16760eb859d8a8a16762a5859d81aa16760b9859d8a5e167617c859d860216764b4859d93261f6a02dc31f00b7257402dc58700b705d402dc95700b725c402dc8bd00b7269402dc05b0b3b0c2c2cec7c70b3b23ec2cec19f0b3b17042cec45907df25941f7c5db07df25a41f7c35d077d016e1f7805b8b0e016e4d2805b82ea016e4ab805b863e016e4ae805b814e016e4b8805b899e016e49c805b917a016e32e805b8cbe016e484805b833e016e2e0805b92d2016e22c805b9152016e317805b962e016e087805b85b6016e4b3805b90da016e4b2805b94ee016e02d859d823611821f7c17507df255c1dbc9a507dd0c7e0ba831f8b0e0c7e4ab831f814e0c7e45f831f917a0c7e32e831f934a0c7e1db831f863e0fbe2f383ef8f7a0fbe4b383ef85b6058218fc59d063f242418fc31f07df29a41f7c85712d10c7e267831f926e0c7e49c831f863e0fbe2d983ef87de1aba2cec7b30b3b0ce42cec6af0b3b16cc28243b7876e1676464859d919616762d9859d86721aba1dbc971076f067c54c41a382ea068e2c381a389d6068e05381a3917e068e45e81a38cbe068e4d281a383460ede47583b7876e16761eb859d92ba167614e859d8f7a0b8a1dbc4eb076f2e441dbc95d076f08341dbc7ff124d0a7619c88ca834705d40d1c5870347255c0d1c4eb0347029c0d1c8bf034722f40d1c65d034726940d1c1a3053b257414ec29d076f084c1dbc3b70b3b18042ceca690b3b24e42cec3390b3b0c7c54443b788ba0ede3de83b782c20ede16d82b5817a259a14fc95d053f069c3eb429d92ba0a764ad829d8d160a763d5829d8a6e0a76283829d85da12320d1c1750347161c0d1c957034713ac0d1c8bf034719740d1c20b034708140d1c95b03471a2c0d1c823034714ac0d1c7ab034714dc0d1c2f1034713940d1c2f903470c040d1c99312d1029e0ba80a78b0e029e4ab80a789d6029e14f80a7842a029e4a980a78346029e053829d919e0a7632e829d8cbe0a764b8829d833e0a7654c829d88f60a76317829d92d20a763a8829d8fe20a76199829d856a0a7614e83b7870e0ede44883b7876e1676102859d92ba16764e7859d8c0216764618338876f256c1dbc4f30d150a7e4ab829f853e0ede4a983b783460ede0ba83b78b0e0ede47e83b792e20ede0cf83b788f60ede11b83b7825e15ea0d1c65f0891029e32f80a78892029e4ab80a785b6029e4b380a78b0e029e47e80a7934a029e4b880a7963e029e1ec80a7814e068e17f81a3889a068e45e81a392d2068e3ed81a3876e068e1d186e2814f25c4053c957014f0b6c053c967014f2694053c175014f161c053cb1f014f25a4053c5e7014f067c053c47b014f0f64053c3db014f0ab4053c951014f01c4053c8fd014f1974053c65f014f029c0d1c965034723fc0d1c62f034722840d1c7db03471dcc0d1c29d03470b6c0d1c96703470ab40d1c9510347092c0d1c9710347067c0d1c3010347068c2cbc2ad0b2f25442cbc5450b2f13742cbc11b0071068e1c781a392a6068e2a281a38a42068e26581a392ba068e54b81a38622068e3698600814f259c053c24b014f0c24053c2c3014f08fc053c44d014f068c053c3b5014d068e4b381a38652068a2c5c521157d0fbe0d283ee8b0f25a449f43bb92920eee1dd89088b07084c0d6457f855a25422bec62508e31a8416e431d934a0c7632e831d82960c760c586f281bf069406fc1a713f101ae03580de808f11c4023403f807e0c7618e80468a7b01ac29e42a38546011a2bdc5a5008d15e601f8844826f00fc09b4575807e16ea1f8c3f1008d0b2e16580468ae720cc023457191da011a2b7c03f108d15ae01f88448ad32794023439b8736011a267c4cf008d158e26780468ac3011c2b0c06b0e7d157e36b80468abb00fc3ec41c98392011a168c2d1008d156e3248046867700fc19d4557807e1dd21f7c03f07dd1556023855580d61c0a2a9c7f9008d0c5618a80468aa301ac2b5400b80d6002a065c0cb008d151e0358546813f027c023453580d62e4a1e8c06b07a114660358676875f01ac1d7450f8f7e011a283c9b7008d140e2ef8046834300fc0d044ff807e18fa0fcc03f03f113e601f8afc89e72c8402344f18d1e011a277c03f1085139601f8a42893300fc561449194ea) (q (ReplayFast.packedGroup 6 0x7264ab81c9939607264b281c98596072609f81c992a2072628081c980ea07261f581c990e2072618581c98f7607261c181c9877e072612281c986a207263bb87a68347029c0d1c953034725a40d1c9cb034725940d1c957034704fc0d1c951034701540d1c11b034708540d1c1a30393082c0e4c3d7039308140e4c90f039324340e4c99b0393256c0e4ca9f0393174c0e4c7bb090d068e10a81a392e2068e4ab81a38156068e4b481a392a6068e05381a392ba068e04b81a3834607264ad81c980b6072632081c9945207262ec81c98a2e07261e981c98b920cb20d1c95d0347068c0e4c22b039308540e4c0a70393254c0e4c9690393272c0e4c9650393255c0e4c971039302ac0e4c13f039325440e4c05503930b2c0e4c11b03932a7c0e4c40f03930f4c0e4c45d03930724150c2a105cf099c173c2e706c3146c1b0c48506c31ddc3ed42e786fe0b9e04182e786f60b9e05982e7957e0b9e18582e78fc60b9e072861e854325c4150c19f054315ac150c5f10543259c150c1430543136c150c3db0543118448341a392a6068e4b881a38156068e4ab81a38b3a068e05381a3846e068e4cf81a3842a068e07d81a3833e068e2f881a38b82068e22e81a38286068e15081a3809e068e0d182e792b60b9e10982e78bc20b9e0e482e78ad60b9e4b382e787b60b9e4b482e78efe0b9e4e582e792ca0b9e54682e795620b9e09182e7822e0b9e23582e792a20b9e45b82e787aa0b9e2ba82e78ae61d020d1c95d0347029c0d1c05b0347068c173c12305cf1eec2fa42a192e20a8605582a192ae0a864a982a18b3a0a864cf82a181f60a860cf82a18b820a8622e82a1846e0a8610a82a1814e0a8632982a187ae0a8610682a1921e0a8648682a194ca0a8643882a186160a862c682a1877e0a861748160831f18142d8417597161272027c971009f25a4027c95d009f255c027c483009f172c027c62f009f1854027c85b009f04fc027c449009f063c027c0f3009f259c027c0bb009f013c0bac7eb02eb19240bac17505430d84150caa709d505d64a8817580e205d64b3817592ca05d62b8817580aa05d61618175936a05d613c8175855205d6336817592a605d632581758d3205d60ba82a18e2e0e0a0bac96902eb25240bac81f02eb1f040bac26702eb05d42ae404f92d2013e4ae804f92ae013e055804f8b96013e317804f8c2a013e09f804f92a2013e224804f80e2013e0c7804f81e6013e4b3804f8176013e2d9804f8752013e1c3804f92ca013e2b8804f8542013e02a804f8586013e143804f847e013e075804f8a92013e01a804f87b2013e1c9804f8cda013e4a9804f809e0b9e34c82e78d260b9e34d82e7942a0b9e1738409881210764a484f6870f25a41c3c957070f120c1c3c5cb070f18bc1c3c615070f216c1c3c18f070f0d841c3caa7070f0dac1c3cb110c0d0d8605d836192a60d8628783618f8e0d8620e837a85432594150c05507ed0656177818c82770ce427840bb92d202ee49f80bb92ae02ee2e580bb827602ee05d819586160656483819586c2065605381958c5e065648c81958fb606561c38195872a0656140854e831f255c0c7c51b0e3904ee437896881770c2405dc965017702ec09dc87312d104d639b81358e7604d61508135832a2a5a05dc95701770c2c05dc4fb017704a405dc5cb0177181c05dc18f0177254c05dc3090177259405dc4e9017716b405dc95b017704d405dc0bb0277043409dc289027709f409dc305027710e409dc13b0cef075433bc95d0cef210433bcb350cef1c043f5413b861204ee4b2813b92d204ee439813b827619de4af867789d219de07d8677861619de27d8677825219de073867792b619de4ab85ad8b9616b62d680ba8083010433bc037064119ce4ac867387f219ce08b8673832e19ce3ef867385fe19ce0c08ae48ce32594338c3090c7d19be378866f954e268a326c9710c9b0cd4326c8650c9b1764326c83f0c9b0b24326ca230c9917de2fb866f826a256a332c8ef0ccb2624332c7b11955197e19c818c8cbb1f1c48846578afe06322d0c8c10b43231c2d0cbff0b432fc42d0c7d10b4119363a786498e0e297a291c35b0a47148c183464392d2190e42b864392c61f6a31fc9650c7f0f044dd40b190da02c64b280b190e202c64b380b1937602c611f80b180aa02c617e80b18ba602c609880b1855202c655f80b1816218fe13f863f81ee240a170c2e10c55074e4b281d380aa074e11f81d3822e074e16181d392be074e0bd81d382fa074e4dd81d384f2074e0a381d3885e074e0e9863f833a18fe00d863f924a18fe11a863f81ee18fe4ba863f80ca18fe1c1863f866a25c231bc157137517a64ab85e985b617a2314c9690c5327b4314c8a9166d189e2ce895e82771e6c274412b969e04ae5a6812b825604ea30fc45d0c3f085454d461b871e186e55f8a348bf31eec2a2405b8c82016e02d866c8beb241c2fac6050a890d366a6834d869a352a2f1c2e30bc70d1c2b745df957e20c22e3c6ef12b516ee03b83c28b7325642dcc5d7116516b633986068b4b23e42c345a18a6a2bba2cfc9530b3f2ab4025459d8b3a167e4a589688b3b012c4a943ed889e11e2126c24d07d9127e156841087a7255c1e9c5c107a7146c3ea43c582960f160d983c5837e1a321d5c3cb075714d41d5c6550757) (ReplayFast.packedGroup 6 0x43e055810f821e068e18581a38612068e4b281a392a6068e12c81a381f6068e1b681a38a1a068e23a81a38c46068e29b81a392a2068e18a81a3822e068e0db81a38bb2068e2f881a387b6068e1a481a38072068e4ab81a3831a068e18481a392ca068e17f81a3860a068e2de81a386a2068e2c781a392ba068e0d183618a420d860678361883e08021a4c957069300e41a4c971069302ac1a4c10f06930c241a4c9650693254c1a4c0fd069309641a4c0fb06930db41a4c30b0693165c1a4c509069314841a4c95d06931b3419641b7807206de08781b781fa06de18481b792ca06de18581b792a606de12c81b781f606de31181b792a206de08b81b785fe06de05381b792e206de05581b780b606de33681b792ba06de08681b7836e0d262908abe84b3255c12cc0fd04b300e412cc10f04b3254c12cc2ff04b325c412cc0ab04b306b412cc21504b304fc12cc11b04b3254412cc2590693146c1a4c1a3065b2574196c641065b016c196c2e7065b1894355425992ae09664b48259807209664b882598156096609f825992a2096608d8259835a096610a82598356096607e8259821e09664a98259861209664b282598736096617f82598616096622482598b7a096632d82598bb209660d1825992ba09662d9825986a209661b2825984fa096629882b28347164c0d1c5211625043e4ab810f92d2043e01c810f92e2043e07e810f8346043e0d6810f8356043e10a810f845a043e2bd810f8892043e2de810f919a043e49f810f8a0a043e32d810f8bb2043e170810e845b25a4116c5ff045b13ac43641a381fa068e01c81a392ae068e4b481a3814e068e07d81a3834608b623a822d8a9608b62bd822d920a08b640d822d927e08b61c4822d8cda08b62ec85da8347255c0d1c969034700e40d1c0fb0347254c0d1c0fd034714dc0d1c52b034714c40d1c527034715ac0d1c967034704fc0d1c101034725440d1c67103470e6c0d1c99303471db449f40fd92b603f60d580fd834603f64ab80fd854203f608d80fd827e03f64a880fd865a03f611580fd81fa08b60bf822d836e08b64ad822d82fe08b64b8822d963e08b6290822d87b208b61ed822d95ce2afa07ec32d01fb256c027c039009f068c027c95d009f255c027c1ab009f03ec027c953009f25a4027c0a7009f25c4027c19f009f0b9c027c04f01fb0a8407ec13f01fb254407ec67101fb0e6c07ec11b01fb08b407ec6d101fb096407ec62f01fb196c07ec6a501fb03f41a4cb1f0693056c1a4c76b06930f641a4c3db0693132c1a4c77f06930c441a4c15d06931dcc1a4c87109d509664ab82598d2609661a882598c4a19b2116c039045b0a84116c957045b068c116c969045b04fc116c951045b19c4116c953045b06ac116c0fb045b11d4116c95d045b029c116c971045b067c116c2e7045b08ac116c39b045b0404116c2cb045b0d44116c625045b19b4116c22d04b30d8412cc4cb04b3056c3e3422d84b208b6297822d845a0d221b0c95706c318241b0c96906c300fc1b0c99306c3128c1b0c77309e90d464ab83518c2a0d464a9835192d20d461cd835182c20d460c6835188920d46118835185a20d4628b83518996128a196c039065b1674196c95b065b194c196c1a3065b06ac196c0fb065b25c4196c2a1065b04fc196c951065b013c196cb1f065b0f64196c57714a90b9e22e85c0859718bc165c65b0d550a860d182a183560a8607d82a192ae0a864b382a192d20a864b882a1833e0a862f882a18b820a860a182a185b60a860b082a1866e0a8622482a184d20a862de82a18bb20a8616882a18dc60a8602b82a185420b2e3bc82cb83920b2e27582cb8a2e0b2e395838c8543255c150c5d9054300e4150c969054304fc150c95105432594150c30905430f04150c93f05430fcc150c7ad054322e43bf41ab834606ae4a981ab807206ae4ab81ab8b3a06ae20381ab92ba06ae4b481ab92e206ae0d582a192ce0a8616d82a194c20a864e282a18a2e0a8649f8504839325a40e4c7790393216427541ab92d206ae05e81ab927e06ae2ce81ab933e06ae4b481ab880e06ae4ae81ab812e06ae09f81ab92a206ae33881ab92e206ae52381ab90ca04ba027c0a7009d068e01c81a387f225c201cc969007324fc01cc971007302ac01cc9570073029c01cc953007325a401cc9cb007304fc01cc11b0073259401cc95100730b2c01cc0550073068c01cc1ad007303ec01cc19f0073134c01cc5f10073170401cc1430073072401cc95d007300e40d5c907035727340d5c8710357174c0d5c09f035712140d5c967035701c40d5403992ba00e622e803992ae00e60d6803981f600e60cf8039815600e63dd803980720a8619c82a180b60a865c2818c848b241c122c9cd048b21c4122c5d3048b027c122c77f048b09344b34039835a00e607d803992ca00e602a8039861600e63e080398f7600e61228039870600e619c8039866e00e60c6803980e200e601c82a191560a8659885c6839325c40e4c0ab0393255c0e4c9530393068c0e4c1ad039303ec0e4c19f039317040e4c45d039325a40e4c0a70393272c0e4c96503930b2c0e4c13f039325440e4c11b039314840e4c4cf03930724150c95b054305fc150c7e305430284150cabf05432d0c150c2fd0543285c150c7c10705072605381c9881e)))) (q (q (ReplayFast.packedGroup 6 0x245c030c1a700c336dc030c30500c3339c030c2cf00c30ae4030c9e100c30b34030c48d00c30cec030c55700c30634030c2eb00c33564030cdc700c3333c030c061030b2d940c2c7d1030b15440c2c535030b25a40c2c3fd030b12ec0c2cb7b030b0e5c0c2c4d7030b12b40c2cc0102bf1b345d1406180e201864b38061866a01863a1806192ca01861618061847e0186374806192d2018649f815e801f2564007c1a7001f1674007c95f001f0ae4007c2cd001f0b3c007c00f00c305fc030c18500c303ec030c0ff00c3017c030c95100c325c4030c45300c3155c030c18d00c301c4030c11700c30c14030c96700c30cd4030c95900c31674030c95f00c32184030c00500c30984030c1b500c3106c030418581ce257a007c971001f2564007c59d001f01bc007c0fb001f017c007c951001f045c007409387b20fb202fc95700bf069c2ba40299322195a007c005001f2564007c05f001f255c007c59d001f257c007c06f001f03ec007c1a7001f0634007c2ad001f2544007cabf001f106c007c0a1001f0264007c00f005301c4014c2cd00530ae4014c2cf0053155c014c4ef0053084c014c101005300a4049c61501271834049c3050127259c049c0610127113c049c093030b24fc4b440938dfe024e4d18093802a024e18580938112024e4b2809390ba024e1ff80938c7a024e0a38093849a27f2030c79700c3084c030c4a100c325a4030c06101272274049c93f012716ac049c0b10fb5017e02f809392b2024e0078093834e024e0da8093941e024e4918093925e024e4ab80938fb6024e28280938b4616ca02fc59d00bf01bc02fc0fb00bf0ae402fc2cd00bf0bb4246400f8b3a003e15c800f859a003e007805f85da017e037805f81f61232007c959001f1674007cc61001f2f9c007cb95001f255c007cabd001f0084007cbf7001f0364007cc27001f239c007c8dd001f257c007c213001f069c007cdb7001f0c14007cce7001f259c007c4df001f2134007c519001f0014007c2b9001f0b34007c2cf001f1a9c007c749001f0614007c6a5001f3004007c8d1001f2394007cbfb001f1994007c971001f371c007c06f001f0404007c6e7001f00a4007c351001f052c007c1b5001f1014007c403001f2a14007c48d001f155c007c4ef001f0634007cac5001f0bac007cd59001f0ab4007c3cb001f333c007c0f7001f2544007c3d1001f079c007c98b001f0984007c099001f0e64007cb8d001f0a94007c463001f126c007c41b001f135c007cbf3001f017c007c1d7001f2304007c089001f024c007c8e3001f268c007cc99001f2dec007cd99001f0b0c007c2bf001f329c007cca3001f1624007c511001f2594007ccb3001f003c1b0ccbd06c333741b0ccd906c31d0c1b0c96106c324f41b0cb6506c31f441b0c5c706c30eb41b0c3e707850d46091862e86930ab4165432d8b3a0cb61028236862b039c4af43058b3a0c164af8305859a0c16167830585be0c164ab830585b60c16165830592ba0c162bc830581f6039a165c1a705b90a8615c82a1859a0a8607d848c853b0ae414ec2cd091909862ef895884b3167412cc40704b303ec0b04221846a088607d81608437256410dc3f90ba9079e5b781e78fa214d20e4c2c3002906de07d81b784c2267a0d5c95b035708540d5c95903571d7c0d5c1ab036f26940dbc8bf036f179c0dbc537036f02f40dbc1e70a0d04ee16d813b92b604ee4ac813b8ebe04ee45f813b835604ee29b813b8a4e04ea0d5c9590357256c0d5c75f035722fc0d5c641035719ac0d5c21503570d940d5c68b0357145c0d5c3d703570a7411041a385b6043e40d81f88203167411b40fd97ce03f60538be481d316f4074c1f70d5902ae29880ab89e602ae188818c80db03f4036c03900db255c036c0a700db25a4036c97100db02ac036c95300db0404036c95b00db1034036c21300db06ac036c0fb00db04fc036c95100db043c036c95d00db025c036c79100db0a84036c0e900db19c4036c24b00db291c036c00700db2194036c54b00db1764036c06d034719340d1c83f03470f640d1c70114d5043e4ab810f92e2043e055810f81fa043e080810f92b6043e0d5810f81f6158a080c9530203255c080c969020300e4080c971020302ac080c0fd0203068c080c0fb0203067c080c101021f06dc087c40d021f043c0e4c93f039314140e4c92f03931ddc0e4c563065906de0d181b781f606de4ab81b792e206de05581b781fa06de2b181b792ae06de05381b792d206de4b881b792a606de0d181b781f606de0cf81b7815606de4ae81b78c8206de36681b780b606de17381b7865a06de2ec81b78ab206de0b081b794d206de16881b786ca06de2a0899c8203255c080c969020325c4080c9530203068c080c0fb0203067c080c039020302ac080c0fd02030c2c080c3090203056c080c54b02032594080c4cb020314ac080c39b020304040dbc993036f1d2c0dbc91f036f248c0dbc4cf036f0b2c0dbc95d036f0cb41a841a392ae068e4a981a38072068e4b881a38156068e07e81a38b3a068e10d81a39496068e0d681a38d76068e24781a3892a068e4ae81a380b6068e21b81a3821e068e18481a392ca068e05e81a387a6068e0e48966821f25a4087c44d021f24fc41340fd81fa043e01c810f92ae043e053810f92e2) (ReplayFast.packedGroup 6 0x32607d80c980be03264a880c9819204ae1ec867281930ae4064c2cd019313bc11140bf81920b2a014c00f00531674014c95f0053255c014c21b0053039c014c951005303ec014c2ad005300a405fc2ef02c100a64ac802992ae00a62ce802992be00a6007802987f200a63a38029817e00a6073802981f600a2007c00f025724fc4b4400f92b2003e007812b92ba04ae4ab812b825606164d2818582361d1a095c95902571674095c95f0257003c095c95d02571414095c96902570814095c971025706b4095c0fb0257254c095c17f0257255c095c2b902570614095c7c7025727fc095c86d02571d2c095c12b03bb24440eec88903bb281c0eec2ad03bb13440eec8cf03bb10ec0eec54d03bb075c0eec5d503bb1014420418592b206164b88185860a06164b3818592ca061653b8185801e06164ae8185866a06160f981858efe06160c281dc83e70f640f9c45908f106164ac818592e20616182818592ce06164b2818594ee06164b48185830a07ce17481f385da07ce15881f38b3a07ce4af81f3801e07ce4ae81f38dfe07ce10281f392a607ce19a81f382fe07ce4ab81f3919e07ce4b681f3921e07ce1c181f390e207ce2d181f3892607ce1df81f3937607ce49d81f392a207ce50381f38dc607ce31781f395ba07ce1d181f38b1e07ce08481e790fa07fa0eec95903bb25c40eec30503bb259c0eec96503bb29dc0eecce703bb06140eec2eb03bb333c0eec59d03bb31840eec00f03bb30a40eecbe703bb03640eecb9503bb137c0eec84d03bb14640eec7d103bb0a540eecb4703bb2fdc0eec8e703bb23740eec95d03bb2d5c0eec17f03bb257c0eec20503bb194c0eec95303bb25a40eec1e703bb2d940eecb6d03bb2e340eec5fb03bb2fcc0eec8d703bb23940eecbfb03bb19940eec98b03bb0f3c0eecdc703bb0ac40eecd5903bb06b40eec0fb03bb2b140eec33503bb36dc0eec95703bb0b3c0eec2b903bb27840eec42f03bb07740f9c9a703e714040f9c53903e70f2c0f9c87103e7168c0f9c54703e7142c0f9cb7703e716840f9cbef03e7238c0f9c55103e72dec0f9c8df03e70b140f9c58903e7135c0f9c05703e733740f9cca903e70e5c0f9c15d03e725840f9c3fd03e704440f9c33d03e7024c1c941e78292079e4458a5a836b042456e4185801e06164ae81858b3a06164af8185840a06160d6818581f606164ab818587aa0616095818592e206164ac81858b3a06164af8185801e06164ae818592ae06161028185835a061607d818587aa06164a881858baa061612c8185860a06164b38185866a06160bf818592ca0616143818588de061638d818583e60b8a095c9690257003c095c95d02572544095c5d502572694095c9cb12a5003e007897080c32564030c4fd00c306cc030c99100c315fc16e400f860a003e4b3800f801e0186030812b830a04ae4ac812b8b3a04ae4af812b9ab204ae48b812b97ce04ae5ca812b92ae04ae55e812b804204ae5fb812b834e04ae6db812b98c204ae06c812b99ce04ae26f812b909a04ae28c812b859e04ae15c812b93c204ae4a9812b958a04ae0da812b85d204ae175812b9b8e04ae58f812b999e04ae1ec812b87b604ae4b4812b87fa04ae09581e7852a079e5ab81e79716079e24e81e797e6079e46b81e7897e079e46e81e782be079e60081e79182079e25e81e797f6079e33281e784c6079e0bf81e7941e079e61381e78dce079e47181e780be079e5bd81e792a2079e1cb81e783ce2e02131c95704c72564131c4fd04c706cc131c12304c700a4131c2630891079e4ac81e789be079e00281e783ce0a7e1e5829f948a0a7e0508aaa836b245c0dac1a7036b0ae40dac2cd036b12340dac959036b16740dac95f036b255c0dac0fb036b1b9c0dac0e7036b0a7c0daca0f036b0b740dac14b036b13f40dac2ad036b26444a84185857206161668185859e06164a9818584ce155a030c95900c31674030c95f00c3003c030c91700c3255c030c1a700c30c14030c96700c30014030c33500c301840c2c0fb030b1b9c0c2c0e7030b1a9c0c2c615030b25a40c2c93f030b28540c2c5a3030b0b240c2c55f030b046c0c2c4eb030b25440c2c261030b2084041406192b201864ab8061859a018615c8061891a01861758061999e01866e38061859e01862ab80619ab201862ce806198c201865f38061972a018655e8061804201865fb806181b201860308185984e0616473818591ba06160028185880a06165428185934a061600781859b6e0616182818599ce061626f8185909a061628c818593c206163e88185852a06165ab81859716061624e8185958a06165f981858796061646b818583ce06164728185970e06165fd818596ee0616332818597de0616463818591c606165bd818592d206161fe8185927e06161cb818589ae061646f8185854a06162a88185980206164458b6480c32564030c59d00c33184030cbe700c32e54030c95700c32af4030c02100c32fdc030c0d900c3137c030c84d00c31464030c00500c31014030ca8500c3257c030c20500c32b14030c3cb00c30f44030c39900c3079c030cb8d00c3118c030cbf300c3235c030c4bf00c32374030cb8700c32ddc030cbef00c3231c030c4bd00c32fec030c66500c3017c030c95100c305fc030c40300c32694030c00f00c3)) (q (ReplayFast.packedGroup 6 0x12e4b4804b92ba012e2a5804b8bae012e4a8804b8aee012e091804b82b2012e417804b920e012e484804b8cb2012e45f804b81aa012e172804b8c4a012e19c804b9232012e413804b83521a92014c59d1355003e2e58956800b255c002c005001f16744af40058052001600780058f220016002804b92ca012e036804b9582012e0828a46806725a4019c86d0f9900160258005800a00ce019804d801e0136014804d81f60136182804d92ce01360ab804d82aa013602f804d92a2013605d804d8e860fda025c0050097003c025c791009700a4025c0fb0097017c025c96900972544025c5770097012c026c0dd009b044c026c127009b0574026c06d009b04141ae404b800a012e07d804b8052012e4b8804b80be012e4a8804b8aee012e182804b92ce012e11f804b80960136002804d81f60136014804d860a01364b3804d85720136166804d832a0136277804d80e20136143804d85860136374804d87b6013623587928097003c025c005009703ec025c033009708ac025c02900971e44025c9710097017c025c95100970c14025c967009708fc025c1a70097048c025c11700970504025c2a100970cd4025c2c300970bb4025c2e9009715bc025cac100970414025c54f00970f64025c62f009710c4025cb3b00971a4c025c419156500ce1968033820200ce00780338f2200ce0028033805200ce15c8033842600ce10a8033922e00ce150803380da00ce1748033820a07d2002c04d000b00a4002c00f000b0c14002c967000b018c002c965000b0b0c002c095000b1e44002c971000b0cd4002c37b000b0c0c002c0050067020c019c38f006718d4019c06d0067254c019c04b00672b04019c1050067136c019c407006700cc064c0c9030b11740c2c2ed030b246c0c2c47f030b0d240c2c2cb030b0e540c2c3d9030b25440c2c071030b0ea40c2c23f030b01540c840c9860a03264b380c9801e032601480c980c603264b280c9812a032602680c980da03263c880c992e2032631a80c98586032619a80c986f6032618180c9800a032604180c9871e03264a980c989b6032602580c9880e032601980c9820a03260d380c99722032632c80c98d4a032648c85b280670414019cac10067069c019c8b3006712bc019c75f006725b4019c9cd006716e4019c12300670e54019c5b300672544019c91b00671a9c019c23f00670154019c21500671c7c019c0330e59018e03180958b3a257a031c00f00c701b4031c02900c72b04031c10500c71e44523404d805201360d3804d856201360648952805300a4026c59d12bd00a6014804d92a20136156804d832a01364ae804d840a018a014c95d00530814014c029009b0ab4026c063032900a6026802992ca00a64a98029801e00a64ae8029805202564b880958f8e02562ce8095840a0256182809592ce025619a8095846e02564b4809590da02562d88095927e02564d28095825e1702026c95d009b0814026c063009b0654026c04d012b061404ac731012b1cd404ac9691611018e07d81ac809b0964026c071009b0c14026c967009b08fc026c1dd009b2574026c971009b1674026c205009b0014026c335009b0b0c026c287009b1ba4026c2a9009b0f6c026c095009b098c026c279009b03d4026c063009b044c026c235009b08dc026c04d043700d410dc0ff043703dc10d426385fa098e1818263871e098e1dc81919676152204ac205012b0c1404ac967012b001404ac23b012b09dc04ac085012b0e3c04ac191012b152404ac77f012b2cec04ac235012b042404ac0fb01290966182825992ce096611f8259801e09664a9825983ba09664b882598616096626d825981f609660368259866a0966161825987ee09660828259832a096603882598dd209664b48259927e0d720cac19502c1092e4b3824b8586092e11f824b9156092e026824b966600d210dc17b166507764ae81dd80b207760c281dd80aa25920c2c953030b08140c2c7c7030b15140c2c0fb0359016626e805980b2259207ac27901eb1ba407a40c984ce0b8a014c95d005300a4064c32d019316744af402f92e200be19a802f87b619d2014c029005f25a449f4029819200a600780298c4e00a6036802992e200a6182802992ce00a6014802f805e061658f818587b606164b4818587e2061644881859112061628b8185830a077637188bc830b10d42a740c9801e032631380c9860a03264b380c992d2032603680c987e2032644880c99112032628b88b2805f01b4017c967005f2694017c3f5005f11bc017c3f1005f25a4017c891005f2224017c777005f145c017c57b005f198c017c64d005f10d43714029860a00a64b380298c4e00a64ae802992e200a605e8029887a00a61fa8029805e00a6203802981f600a600780298052032609180c98bae03262e580c992a203262bb80c982ba03263bf80c987b2032619a8478805325c4014c3050053259c014c0bd00530fe4014c9a51165003e4b8800f801e00a64ac80298b3a00a64af8029860a00a64b38029800a00a61fc8029805203264ae80c9834e032648b80c98256032650780c9842a032637380c980be03264a880c9849603260c180c981920e3a095c9570257098c03040c9801e032620a80c992b2032601480c992ba03262ce80c992be032618280c992ce032600280c9835a) (q (ReplayFast.packedGroup 6 0xd2c0c9c61d032701740c9c957032726ec0c9c279032711ac0c9c1930353022c0d4c3d9035325740d4c38f0353017c4cb419392a2064e03681938ce2064e0c8819392a2064e08b81938b3a064e49f81938a02064e487819392b6064e467819387ae064e3a3819383a6194a0c8c8711375063e2e68580830b0ab40c2c0fb030b0f540c2c81b030b0b5c2084159855a191a0abc2ad019104ce4ad813392d204ce1568133823604ce29981338abe04ce1348133836604ce0a581338c3204ce30a81338b6604ce01b813391a604ce1e281338d1604ce1b581338be604ce2958133954e04ce3e7813392ca04ce1cd84a2822724dc089c209022707042da40ed88ae256206ac96901ab1d7c06ac59d01ab257c06ac95901ab256c06ac029127d008e3d98022819316cc31540bb80be259a04ac18f0a89018e4b48063927e2252026c3f9009b2694486404590da01164b2804592ae0116201804588a20116022804d80e2013616d804d855a01364b3804d823601364a8804d80aa013611f804d8ba601363bf804d87b20a12022c957008b1214022c62b008b2574022c58f144d00ce014803392b200ce2ce803380de00ce07d8033824600ce3a380338c3200ce0d9803392ba00ce0c18033808a00ce019804d92ce013616d804d83f20136141860e806700a4019c95900671674019c06f006703ec019c02f00672594019c12300671864019c74700672574019c1b30067060c019c04500670134019c16100670634019c28300670e3c019c1c900670e9c019404d805201364ac804d8b3a0136037804d81f60136017804d92ca0136091804d8c3201363a3804d92ba01360d9804d830601360c0804d808a0136026806380e2018e16d8063855a018e4a8806380c60256141838e81070794041c7bd0d49018e4b2806384b6018e0318083954e020e4b2808385fa22aa031c96500c72284031c87100c71bfc031c2fd0b090136141804d871e01361d3804d80be0136026896680bf0b6c0fc404d94ee01361c9804d889e1202022c0a1008b2544022c5c5008b1774022c969008b14cc022c615008b2ecc022c7db0dc500be1a5802f92d200be436802f8b7e00be014802f92b200be2ce802f80de00be07d802f92d200be1a5802f867e00be4b3802f866a00be436802f824600be002802f809600be0d9802f97da00be450802f830600be553802f8e8600be0178045965601160e180458a8a01161d280458a96011602b8045934601163428045873e0572017c029005f2564017c59d005f01bc017c0fb005f25a4017c34b005f0cfc017c967005f0cd4017c04b005f21b4017c8a1005f1e0c017c74b005f0abc017c123005f06cc017c181005f1d1c017c95d005f052c017c045005f017c017c911005f00bc026c2e7009900be304802f8c4a00be0c6802f862200be354802f8c7a00be099802f8f0a00be017839280bf00a402fc95900bf25a402fc33f00bf259c02fc33500bf012c02fc12300bf1d2c02fc74700bf257402fc14b00bf0c6c02fca9900bf013402fc60d0dc50136355892e809725a4025c34b009721b4025c9a500970fe4483404592561d2a019c2c7067100a64ab8029805200ce07d8033808a00ce2a280338a9600ce0b98033809600ce4ae80338bb200ce2e1803380be00ce019804c80bf25a402fc95700bf0b6c02fc33700bf08c402fcb1700bf18ac02fc77100bf1df454b404d92ae01362eb804d801e01364a8804d8ce2259a025c9570097175c025c951009700a4025c0fb009715dc025c00f00971764025c5c3009725a4025c6e30097048c025c7db0097215c025c5d30097145c025c00900971dfc025c3f5099d0116007804592ae01162ec80458b8601164b480458dc6011648287da80471eec2d3400f8052003e07d800f92a6003e007802392ae008e2eb802392a2008e0918023800a008e2bb80238046011618580458c3a01163e380458f8201163dd804592ca01161c8804580da011607f804581ee01160cf80458f6e0116022804b92ba012e197804b8672012e4d2804b866e012e0c6804b92ce012e038804b847e012e37c804b806a012e125804b82f62502022c7c1008b1f1c022c965008b0c2c022c19f008b1edc022c06d008b2544022c577008b1674022c217008b010c022c4af008b0e24022c071008b0b6c1254023801e008e4ab80238bae008e4a880238052008e07d80238aee008e2ec80238b86008e09180238a8a008e2a5802382e6008e011804592d2011602180458dea011648380458ba20116486804592ca01162e980458012011637180458d0a01163bf80458f4a01161238045954e01160e68045888a01162708045885201162678045849e0116076804583c601160c980458d3e178a021c9a5099d008e014802381f6008e2a58023801e008e109802392ae008e025802382f6008e0be802392d2008e4ae802392ae008e2eb802392a2008e07d80238aee008e2ec80238246008e48c80238b66008e28b80238c56008e004802380e2008e16d802392ce008e026802390da008e2e9802392ca008e09880238efe008e11f802387b6008e02280238802008e53b8023806a008e4d28023849e008e319802386ae008e0868023931e008e58c80238086008e1948022809b2574026c907009b2424026c659009b179c026c8bf009b0b94026c3390d49) (ReplayFast.packedGroup 6 0x1161c7804592ca01161d38045810e0116044804580be01164b3804587b601164ff89fc804b25a4012c00f004b1674012c95f004b010c012c36d004b0c2c012c025008b256c022c791008b00cc022c62f008b0f94022c6150ba1010e4d28043808601164ad8024808725a4021c00f00872694021c00d00870664021c40300870db4021c0fb00870c2c021c043008b017c022c967008b024c022c15b008b24fc022c77f008b015c022c5d3120d010e49f804391960132012c969004b0c2c012c4e71199003608d800d92d20036185800d801a00964ad802589ce2332006c969001b003c006c30b001b0034012c951004b0564012c157004b24fc3da400d92d20036007800d8b3a00364af800d80da0036037800d81fe00361b9800d86da00361b3800d86ee00360d9800d8fc6003603d800d842e0036185800d81320036006802592ce00960218025804a011649f8045809601164b28045802a0116228804583860912006c7e3001b0264006c59d001b01bc006c0fb001b257c006c213001b0014006c06d001b06cc006c403001b254c006c219001b0b6c006c05f001b043c006c337001b18ac006c2b7001b0e9c006c249001b185c006cabf001b1144006c22f001b0aec006c299001b054c006c3dd001b1dfc006c32b001b0f7c006c1db001b10bc006c0b9001b1064006c0b7001b00341c9404392d2010e2ce804392be010e05880e2802325a4008c00f00231674008c95f00230c2c008c45300230354008c20b0023256c008c101002305ec008c17d00231a0c008c0fb00230ddc008c36d00230dcc008c01100870104021c06d008705fc021c11b00871f8c021c1b30087080c021c9a500870924021c57500870cdc021c18d00872544021c071008702c4021c93f16d50106021809c802325a4008c00f00231674008c95f00231a0c008c0fb00230c2c008c011008301b4020c04300d100464b48011801e00462ce801192be0046105801181aa00464ad80118d0600461b680118c2e0046315801185b6004603880118a6600464a88011820200463178011824600460f5801186e600461bb8011843200460be801182f600464ac8011836600463e980118806004604c8011802201064b28041805e24fa008c96700232544008c95b00230154008c2a7002308fc008c01500231dfc008c03500230aa4008c1db0023004413f400f92d2003e185800f92ba003e06a800f92b6003e10e800f837a003e2cf800f8d06003e07d800f86ee003e1b6800f86e6003e020800f90c6003e436800f90ae003e4f6800f92ca003e181800f80f2003e308800f8c5e003e091800f801e011601980458fa601164ac8045934a01160ce8045808a2d0a03cc30300f30bf403cc95d00f3087403cc45300f31e1c03cc1fb00f3005403cc0cf00f3030c072404192ba01060de804181aa01064ad8041808201e64ac807981da01e60bf8b0a80832574020c453008306f4020c9690083167c020c68300830db4020c373008303ec020c30b008301b4020c13f00831dac020c04300832544020c5c1008301e402040ed92ba03b606a80ed92b603b64ac80ed82fe03b605680ed836603b64d280e2815b256c056c17f015b048c056c0ad01db277431740e58aea039619b80e5831a03964a880e592ce039603887e681ab0354072c59f01cb010c072c0fb0d0503564b480d58616035627388cc802b0c0c00a40b3864a276a04ec0d51165022e2d188a0804703b4011c95b00470014011c02312a501a6034808b92b2022e459808b927e022e4ce808b8b86022e2ec808b8192022e523857a80d3022c034c95900d316e4034c95100d325c4034c93f00d32674034c6f500d30394034c66900d32594034c00900d32224034c05500d326e4034c8b300d30324034c12300d1022e4ac808b9166022e2ec808b927e022e4ce808b8b62022e37a808b8192022e43883be80d3146c151406587ae06b2020c30b008303ec020c0ff008303dc020c15b00830db4020c93f00832564020c4d30083139c020c97100832734020c0e50083006c020c95d008322cc020c26d0083048c020c4b100831744020c95700830024020c0c900831b8c151401b92b2006e4e6801b8a96006e467801b8b3a006e1eb801b846e006e459801b895e006e04e801b82f6006e4ab801b8a2e006e086801b83b2006e0f1801b92b6006e5a1801b8af2006e004801b8262006e4b3801b8efe006e13f801b87b60aaa009c97100270cd4009c30b0027004c00dc1a90037259400dc2c30037254c00dc7c1003701041c1401392a2004e08b801392e2004e19a80138616004e04c80138142004e4a980138f82004e3e3801389b6004e4b280138322004e4dd80138ce2004e07f801381ee004e1618013847e004e02a801394ee004e1c1801384f2004e045801380ca004e49f80138a02004e1c78013921e004e4ad80138166004e46780138326004e0e180138efe004e2358013885e004e0ea8013841e004e00d801392ea004e0348013802600d20e1c33503870f6423c4193833a064e0c08193837611aa020c9510083045c020c97100831f8c020c1a900832594020c055008301040c9c23f032506a63e38952832725c40c9c9510327045c0c9c06d032718640c9c40503271f8c0c9c33503270c2c0c9c2c3032701540c9c37b03270c840c9c0fb0327))))) (q (q (q (ReplayFast.packedGroup 6 0xce4ac803392e200ce1fc8033822e00ce3a3803392ba00ce0cf803385ce00ce012803392d200ce49f80338c7e00ce3b680338f8e00ce23a8033873600ce44c8033913600ce2a2803382e600ce1888033941e00ce0c68033844e0c1a014c97100530044014c959005325a4014c4e9005300a4019c19f00670d14019c48300672544019c025006700cc021c95b00870604021c063008703cc021c4490087259c021c071008724fc021c66700871b8c021c6ff0087001c021c74300872594021c055008708fc07a403380c600ce01980438022010e4ac804392e2010e014804387f2010e1a2804392a2010e01280438316010e0cf803e808325a4020c86f008320ac020c2af01c100fe4b4803f8c5e00fe304803f889200fe180803f8cce00fe366803f913200fe466803f85ce00fe055803f8c0200fe11e869080670044019c959006725c4019c02900670d14019c95100670094019c19f006707c423d402992ba00a64b88029802200a64ac802987f200a601980298e8e00a60a580298fbe00a62fe8029806e00a6020802992d200a60c38029808600a64378029961200a6553802992b600a64668029913600a644c8029927e00a62828029912a00a627480298e8600a640d802992ca00a6014803f807e011629380458a56011627980458a42011623d804588ba011622c80458c5e0116022804b911a012e303804b947e012e2fc804b8e221452022c56d008b0704022c1af008b001c022c2e3008b0e4c022c2df008b0314022c3b5008b259c022cabf008b182c25c403f92e200fe008803f92b200fe4b4803f92ba00fe1fc803f806600fe3a3803f829600fe020803f927e00fe44a803f92b600fe466803f913600fe44c803f858a00fe345803f89aa00fe264803f8db200fa014c8990053256c014c34700530cd4014c2e30053259c014c62f00531df4014c1c1005300a4022c4c3058900a629880298a5600a2021c96900872274021c97100870044021c95900871674021c95f00870fe4021c4530087082c021c68300871484021c56500871d9c021c36300870e3c021c40b094101064b4866680670044019c11b12b100a61a38029949e0b8a012c959004b0fe4012c6f30fbd005618580158696005630e80158f7600561df865e8023004400ac8bd002b22fc00ac8f9002b23f400ac8ff002b254c00ac015004b03ec012c54b004b25a4012cb09004b1f6c012c5db004b0abc012c89b004b13cc012c523004b00144ad401592a600564b88015802200562d2801592be005647e801591f2005645e8015934a00561198015802a0096184802592ca00960978025867e0ad200ac969002b176c00ac8a1002b146c00ac4c10af500464b48011802200564af80159296161a008c953002301b4008c011002b257400ac02300d10046036801184da00460828011802200562ce80158d060056203801580ca005611a8015927e00563718015843e00563ff801585e200562c68015933a0056489801585c20056436857a802301b4008c26d002324fc008c011002b03ec00ac06d002b041400ac6e3002b291c00ac505002b0fc400ac7db002b15ec00ac967002b241400ac8f1002b058400ac2e1002b063400ac2f7002b228c2a5401180da0046082801184da004607d8011895e004645980118dc600464b88011805200464ad80118c8a004640d80118ad600461f88966801f003c008c95d00230034008c43f0023167c008c683002303ec267400f801a003e4a9800f92d2003e185800f8b3a003e4af800f801e00464ad8011800a00461098011802200564ac8015927e005604e80158052005645f80158a9e00563258015886600561c880158a7600562a5801581f6160a008c96900231674008c95f0023003c008c95b0023084c008c00d002310e4008c43f00230c24008c96500230bfc008c06d002301bc008c3670023032c008c79100231864008c74b00231494008c4511689003e007801192b200460068011887e004606580118366004630c8011806e125a007c59d001f257c007c30b001f01b4007c633001f19ac007c8bf001f0044007c041001d00462ce801192a600464af801180da004607d8014801f2cac007c195001f069c007c29d001f0bb45c2400d801e0036006801192a6004604e8011934a00464ac8011917e004645e8011802200962ce802592be00961858025802a00961b68025804a00ce4ad80338f2200ce0198b90804b03ec012c959004b19ac012cb2b004b1904012c2a1004b0654012c625010500560d680158b06005609d80158356259a006c969001b1674006c95f001b01b4006c015001b160c006c95b001b0034012cb3d004b032c012c1b3004b1864012c07b004b00dc012c38f004b0bf4012c953004b25944ff400d92d2003649f800d801e00364b4800d819600364d2800d86160036483800d8c860036436800d813e0036242800d92ca00364b3800d8a0600360ce800c802b254c00ac969002b003c00ac59d002b257c00ac06d002b010c00acb3d002b009400ac015008b256c022c185008b2544022c197008b0bf4022c96513fd00564b48015801e00562ce801592be00561b68015808600562e08015889e00562f88015967a00561bb801592a600561b9801581f6005603680158426005606580158366005630c80158306005603d8015802a) (ReplayFast.packedGroup 6 0xa60918029829600a62b3802993f600a629f8029806600a6014804390da2bd2014c01100532564014c97100531674014c95f00530054014c02900870fe4021c969008703ec021c0650087101c021c95b00871b9c021c1230087159c021c14b008727ec021c53f008700cc021c7df00871654021c93f008708d4021c267008708b4021c965008718a4021c9b100871eb4021c8070b2500ce4b48033927e00ce3ed8033922600ce44486ce805325a4014c93f005325c4014c01100531674014c95f00530054014c0fb0053003c014c6e70053099c014c95900531674014c6bb00532574014c639005301bc014c23500530fe4014c13300532544014c1970053102c014c723005326a4226401592e20056008801592b200561fc801592d200560148015802a00ce1858033861200ce17f8033888200ce4b280338a8a00ce02b803389a200ce49f803392a200ce19f8033804a00ce08b8033832e00ce4b38033831600ce0ae8033837600ce12680338efe00ce09c8033946600ce290895c803b0d1c23e401592e20056019801592a2005600a801d8f8e0076268801d82b608b200ac033002b254400ac2ad002b25a400ac93f002b004400ac959002b25c400ac59d002b0fe400ac965002b0f0400ac44d002b233c00ac01d002b257400ac47d002b15d400ac231002b067c00ac195002b1ef400ac241002b0054021c2c30087259c021c05f00870684021c2f7008711ec021c7b300871224021c0c70087010c02cc38100b3056c02cc33300b31334254404392be010e1b480439002010e3a88234802b007400ac95d002b00cc00ac951002b15d400ac241002b25c400ac011002b256400ac3f9002b0ab400ac47d002b1ef400ac231002b259400ac3c1002b113400ac8cf002b25a400ac93f002b0054021c49300870b44021c4cd0087131c021c99300870d64021c93b00871b44021c8030621005600e801592ba0056019801592a200562ba8015848200561568015832a00564b88015833e0056118801588fa0056008801592b200561fc801592ca00561e08015889a00564b48015927e00561c18015802a010e16380439016010e168804396b6010e23d804397a221d200ec971003b004400ec959003b0fe400ec965003b0f0400ec44d003b00cc00ec951003b0ab400ec01d00871054021c08d00870244021c95b0087010c02cc27300b309ec02cc05700b3151402cc1fd00b31f0402cc29300b30e0c02cc34700b30cd402cc2e300b3259c02cc2f500b31c3c3ad40438782010e0198078803b25c400ec011003b256400ec59d003b0fe400ec029003b259400ec3c1003b113400ec8cf003b00cc00ec951003b010c00ec2c3003b016400ec47b003b159400ec01d00f30b0c03cc96700f32a9c03cc95100f30ab403cc96900f324fc03cc50500f31eb403cc88900f32cdc03cca0700f312ac03cc9d300f30a2c03cc4b51239007622c801d954e00761e0801d92d2007649f801d92b200762ce801d92be00761fc801d84d60076084801d91620076085801d8fbe00763a3801d8f5200760ae801d82f60076045801d830e0076210801d803a01e63ab8079885601e62f6813c80b3259c02ccaa700b30ab402cc96900b324fc02cc95f00b30d1c02cc36f00b303e402cc23500b3101c02cc70d00b3085404d40438066010e4a88043855a010e0218059868e11f2025c951009709cc025c27b0097015c3a940438086012e4b8804b8022012e4ac804b87f2012e4b2804b8782012e226804b8066012e23d804b8446012e22c804b809601663ef8059836201660788059916201661ee8059821201661f1805984f60166129805980fe0942025c0430097259c025c97100970044025c95900970fe4025c96900971674025c96500970f04025c44d00971484025c93f0097061c025c17f00970624025c5930097256c025c38f009708dc025c81b00970e94025c04b00b3042402cc39300b3090c02cc27100b3015c02cc54500b30b1402cc1fd00b3241402cc53100b314ac02cc2df00b32c2402cc7db00b30fec02cc77d1325012e4b2804b8782012e139804b84f6012e0a6804b80fe17f2021c97100870044021c95900870fe4021c03300872544021c96500870f04021c44d00871484021c2ad00870cd4021ca77008707cc021c043009717f4025c7df009700dc025c18700970e3c025c393009701fc025c10904f5010e0918043836a22c2019c97100670044019c95900670fe4019c96900672914019c0330087256c021c81b0087010c025c90500971eec025c7c700972c24025c57b00972a9c025c65f00970114025c58b12b9010e4b480438066010e4ad80439036010e4668043927e010e2a580438086012e47e804b9612012e3ed804b855e012e44d804b89e613fa022c965008b0f04022caf30899010e008804392b2010e4b8804387f2010e2a2804380b2010e2a580438a4e010e40d8043948a010e050804392d2010e489804390e2010e4368043889a010e4dd804392ca010e2bd804392ce010e02f804385be010e4ae804385c6010e0cd80438a42010e17a80438c36010e3d580438122010e52987a080670044019c9590067045c019c97100670fe4019c74700672574019c969006724fc019c505006700cc021c96700870b6c021c05f0087027c021c6b900871ecc58240338022)) (q (ReplayFast.packedGroup 6 0x27e4b3809f94ee027e1de809f8a6a027e32a809f88aa027e236809f879a027e5c1809f9b8e0ff2005c06f001730a4005c07900172d94005c83900172e2c005c49d00172fcc005c95d00170f44005cb6d00172e1c005c0590017238c005cb7b00172ddc005cbef0017214c005c8df0017135c005c51100170364005cb4700172fdc005c8e700172374005c8d700172394005cbfb00171994005cdc700170ff4005c7f70017002c04fc1d1013f339404fc335013f29dc04fc1f3072501ce07d80739a9601ce4f08073942201ce1b480738a4e01ce2028073858a01ce30c807380ae1312023c59d008f0184023c06f008f254c023c969008f0044023c9cb008f2594023ca29008f2574023c08d008f3564023c079008f0364023cc29008f25c4023cb95008f2d94023cac5008f20a4023c473008f1464023c839008f2d1c023cbf7008f239c023c8dd008f0894023c0ff008f03dc023c0fb008f003c023c20b008f114c023c5a9008f2334023c501008f139c023c871008f218c023c7bb008f0efc023c987008f154c023cb8b008f0f2c023c49d008f0f44023cbf3008f2db4023c8d7008f2e1c023c8e5008f2ddc023c059008f2fec023cbef008f238c023c665008f2dec023c589008f0fa4023c09f008f0274023c967008f3394023cdc7008f1d9c023c0b7008f01cc023c565008f0d1c023c36f008f0b8c023c569008f1c6c023c1fb008f05fc023c611008f2ffc023c62d008f214c023c123008f237c023c4d7008f011c05cc4550173195405cc53501732d3405cc3bd0173051405cc0ef04e102de03780b780c202de4b480b780f202de06c80b7985202de5ca80b796ca02de56280b7905202de23980b78a3202de41c80b7968e02de5fb80b791ce02de46e80b7971602de24e80b797e602de46b80b791ca02de5fd80b78cca02de1e580b787a202de5b680b7970e02de02c80b791c602de5bd80b78b1202de1f480b796ee02de5f780b790c602de20180b7877a02de29a80b78aa202de32a80b791be02de22a80b789ae02de05b80b9824602e60cc80b98c5a02e62c78b0a816f167405bc061016f257405bc453016f082c05bc00f016f085c05bcd59016f25a405bc047016f2c2c05bc71b016f009c05bc425016f0b8c05bc347016f2d4405bc7b7016f058c05bc975016f049405bc0510ba5011e037804792d2011e43180479852011e4ae804780f2011e00880479b6e011e0c5804782fe011e5ff804788da011e1e68047808e02de3a280b78ca202de3d580b795d202de16280b78bee2f8a04fc061013f03fc04fc0f7013f03ec04fc59d013f018404fc95d013f085c04fc011013f00e404fc767013f1e5404fc09f016f062405bc119062d027e030809f8b3a027e1a9809f869e027e4ae809f8b52027e229809f8416027e007809f92ca027e3ca809f8006027e0c4809f8f0e027e38d809f8ab6027e013809f8062027e171809f92ea027e3f1809f85be027e028809f8246027e0a7809f8ae2027e4b3809f851e027e316809f84ae166a04ec335013b0b0c1c1408d802202364a483ea81130e44044c003075d021e0ac815681072d1c041cbf701072344041c8e5010712f4041cc2901072304041cabd010705d45f9407980c201e65f3807980da2f92037c59d18c101862ce895e80672564019c18b0067052c019c12b0067048c01940479952011e288804799be011e4b0804680b3231c02cc96f17dd011e03b80478fde011e66d8047927a011e6cc804792d2011e2dd83ce808b21dc2bc4043800a010e3f98043922e010e0af895a80671a64318402992ae00a617c8029838218b2012c18b004b1a64030401192ae00460088952802b24fc2ed4011802200564ac801592e200562ce801592be00561fc8015802a0096373802592d2009649f80258a0a0096012802992ba00a60148033824600ce0a580338066010e53480438b66010e02386ac806725c4019c01100672564019c3f900670054019c969006724fc019c025006700a4019c12300671f7c019c5fd006700dc019c26700671774019c08b00672544019caa7006700cc021c33500870c94021c96700871424021c19700870cfc0224033954e00ce07d80338e4e00ce4348033817a259a014c95900531674014c95f00531b9c014c44900532cfc014c1f700530b9c014ca95025500964b48025927e00964b880258b3a00964af8025802a009607d8025846a0096373802584ce0096203802580ca009601480258066009658480258fb600965538025804a010e4b280438f8e010e19f80438bfe010e489804392ce010e3178043866a010e06b80439532010e45d80438bd60832012c969004b25c4012c011004b2564012c59d004b257c012c93f004b0054012c033004b1f6c012c899004b2c24012caa7004b00a4012c0fb004b101c012c065004b1b9c012c267004b0a24012c27d004b0c24012c635004b205c012c51d004b259c012c043004b27ec012c687004b062c012c02500b318bc02cc17700b30f0422f40439136010e44c804392b6010e49f80438512010e13e80438a7e010e29880439226010e4bb80438c5e010e2098043838a010e18c875a806700a4019c969006721b4019c57b089100a64b88029802a00a607d8029802200a64ac80298b3a00a6203802992be00a6032802987f200a64b480298dce) (q (ReplayFast.packedGroup 6 0xab401dc8cf00770ff401dc03b007b2b4c01ec71b007b080401ec16f007b213401ec45b007b22c401ec519007b212c01ec109007b2d5c01ec3cb007b326401ecb6d007b151c01ecb8d007b17ec01ec96f007b2fcc01ecbef007b230401ec853007b238c01ec8df007b2dec01ec4d7007b162401ec511007b0fa401eccdf007b013401ec38f007b00f4039c44700e70e84039c45500e711b4039c3cd00e701dc039c6d500e7336c039c4e300e70164039ccb500e70844039c70500e73564039cce700e70ddc039c37900950166008805990da1972026c061009b0044026c039009b25a4026c971009b1014026c8a5009b18bc026c07b009b01fc026c58f009b11a413a403b8b3a00ee030803b92a600ee08b803b92a200ee4ae803b808e00ee4ad803b82fe00ee102803b8ca600ee0a0803b893600ee0ed803b885e00ee0a6803b829e00ee08c803b824600ee4b4803b927e00ee002803b802200ee01c803b92e200ee07d803b80760136026805980b201ce1c78073874a01ce20280738a5201ce45280738b8201ce03d807380fe01ce22c8073916201ce084807384ea01ce48e80738f8e153202cc96900b3257402cc99900b318bc02cc58f00b3166c02cc46900b3218c02cc5af00b320fc02cc10900b31bf402cc96700b3192413b404d868e0136198804d819e0b8a00ec061003b257400ec047003b256c00ec17f003b25a400ec971003b2c2c00ec93f003b02b400ec971003b1d9c00ec0fb003b013400ec51b00390136030804d92d201364b8804d8022013601c804d92b601363a3804d880601360bf804d92a60136102804d800a01362f7804d82c601363bf804d885e0136467804d809a01663dd805986560166397805997c60b12023c969008f24fc023c969008f254c023c08d008f3564023c011008f0894023c829008f25c4023c0fb008f2e54023cdb7008f28a4023c9cb008f011c02cc8cd00b3140402cc4e700b321c402cc86300b30c2c02cc7bb00b3261c02cc07300b3044402cc11900b3045c02cc3bd00b301ac02cc0590113371c1fe405980de0166614805980f2016656280598aa601661e58059972a01665b2805988e6016628c8059907201665c58059893a01665f9805987a201665b68059970e016602c808991c602265bd808996ee02265f780898aa2022646f808989ae0226288808981b202265a3808997ee0226473808991ba022646b808991ca02265fd80898cca022665a808992ca0226044809f8762027a044c335011332d4044c96501131014044c23b011317c4044c05701130f64044c1fd01130e4c044c9e1011307443fb406b80de01ae614806b80f201ae5b2806b958a01ae239806b8a3201ae41c806b968e01ae5fb806b930e01ae5c5806b893a01ae5f9806b91ae01ae472806b97f601ae2a9806b879601ae1e8806b96da01ae5c3806b80b201ae471806b96f601ae2c4806b96ee01ae5f7806b8aa201ae46f806b89ae01ae288806b99be01ae654806b81b201ae473806b91ba01ae332806b87d201ae4b4806b879e01ae65a806b92ca01ae6ac806b92ce01ae672806b92c201ae6e3806b87fa01ae044806b866201ae202806b818201ae2e0806b828601ae1c9806b83a201ae19e806b80d602de32880b79a9602de4f080b7872a02de1b484a6811301bc044c07901130364044cb65011311cc044c519011320e4044cb4701132fdc044c8e701132374044cb8b01131274044cbf30113235c044c8e501132fec044c6650113154c044c3b101131b6c044407380c201ce037807380f201ce06c8073985201ce4b4807392e201ce5ca807396ca01ce562807392a601ce414807388e601ce28c8073907201ce5a3807397ee01ce473807391ba01ce0088073945201ce02380738a0201ce4318073930e01ce5c58073893a01ce5f9807391ae01ce472807397f601ce3328073844a01ce466807389ce01ce3dd80738aa601ce1e5807387a201ce5b68073970e01ce02c807391c601ce5bd80738b1201ce1f4807396ee01ce5f78073939601ce4b28073870a01ce65a8073811a01ce6ac8073807201ce07d80739b6e01ce6cc807380e602de0d980b7880602de20280b7877a02de1d880b78aa202de46f80b789ae02de28880b7995202de05b80b992ce02e667280b99b8e02e61fe80b9918a02e612f80b98fee02e61cb80b98db602e637080b983a202e61c880b9874602e600180b9872602e6148838e816f01bc05bc953016f25a405bc011016f233405bc4e7016f1eec05bc3b1016f089405bc553016f0c2c05bc501016f21c405bc9cb016f32d405bc965016f356405bc829016f2b1405bc079016f2e5405bcdb7016f2d9405bc9bb016f371c05bc3fd013f158404fc3af013f2ffc04fc003013f0014149407380c201ce0378073985201ce03c8073972a01ce5b28073958a01ce414807388e601ce28c8073907201ce5a3807397ee01ce5c58073893a01ce5f9807391ae01ce472807397f601ce3dd80738aa601ce1e5807392ba01ce1e8807396da01ce5c3807380b201ce471807396f601ce2c4807381b201ce473807391ba01ce332807396ee01ce5f78073861601ce438807392d201ce4318073996a01ce4b28073802201ce01c80739b6e01ce0c3807382fe01ce0c4807397fe01ce429807391be01ce26b8073995201ce039809f8016) (ReplayFast.packedGroup 6 0x3c01ec92b0cdd00ee037803b96ca00ee426803b8a3200ee5ab803b96da00ee41c803b80f200ee041803b97f600ee4b3803b9b8e00ee049803b83e600ee1fe803b984e00ee152803b89ae00e2015c9670057045c015c03100570b0c015c05500572bfc015c39300570f64015c16d08f100764b4801d90da007200fc061003f25a400fc93f003f004400fc7b5003f03ec00fc22b003f007c015c863005716cc015c0950057048c015c117005715fc318401f92d2007e49f801f8022007e3da801f972a007e00f802b822e00ae0438950803f018400fc06f003f2d9400fc467003f213400fc519003f233400fc95b003f1f4400fcb57003f2db400fcc01003f01e400fc205003f0a9400fc4d7003f309c00fc011003f36dc00fc213003f0ff400fc20f003f08ac00fcabd003f20e400fcb8b003f127400fcbf3003f230400fcb87003f2ddc00fcbef003f214c00fc4bb003f2dec00fc021003f2fdc00fc0d9003f235c00fc4bf003f237400fc083003f2fec00fc665003f03ec00fc2b7003f017c00fc969003f25c400fc19f003f24fc00fc7b5003f03fc00fc03b003f009c00fc02b003f356400fc01f196500ee0438950805701bc015cb650057119c015c84d00571464015c839005701e4015c8cd00573004015c08300572fec015cabd0057256c015c7d10057254c015c0fb00570adc015c05f00570e94015c96900570044015c93f00571ed4015cac50057009c015cd590057021c01c401f92ce007e161801f847e007e2db801f951a007e1ec801f851a007e098801f803e0d52013c8cd004f233c013c0fb004f0adc013c05f004f259c013c969004f25c4013c19f004f24fc013c011004f0b1c013c027005711f4015c02b12c900e6037803999ce00e603c8039909a00e628c8039907200e65c58039893a00e65f98039918200e65ab803996da00e65c3803996ee00e65f7803990a600e625d803996f600e62c480398a2200e666f803992c200e66548039804200e65fb803981b200e646b8039897e00e646e80398cca00e61d58039909600e61a68ba4804f25a4013c2c7004f1e04013ca6d1049006e000801b81f6006e4b8801b833e006e008801b9656006e4ad801b804e006e32f801b893e006e4a8801b803616c2018c24d0063100c018c0eb163d00ae030802b822e00ae4ad802b850e00ae53b802b80aa00ae1ec802b95fe00ae2db802b872600ae11585c6803725a400dc86d0035009e4b4802792e2009e49f80278022009e3da80278002009e4a980279196009e3b4802780b2009e00e8027810e254200ec969003b218c00ec5b3003b03ec00ec19f003b18ac00dc061003721c400dc1170037259400dc0550037057400dc12d003703fc00dc969003701c400dc2db00370efc00dc96700370dcc00dc377003702c4281401780c2005e4a9801792d2005e3d98017802602ea000c0fb000325a4000c0110003254c000c001002f198400bc4d3002f254400bc0170037256c00dc0450037259c00dc011003724fc00dc501003701d400dc9ff00370c2c0c8401781f6005e000801792b2005e330801792a2005e2bb80179166005e082801787e6005e4b48017927e005e030801792ba005e4b4801792e2005e1968017828e005e07d80178002005e4ac801792a6005e330801792a2005e2bb80179166005e091801784da005e08280178022005e2698017895e005e0cf801781fe005e07b80179396005e4b28017881e005e37180178a2e005e3d680178012005e3bf80178546005e12380178712005e1388017921a005e181801a80031674000c061000325c4000c95d000303fc000c011000300e4000c0470003256c000c653000305fc000c205000305ec000c01d000300ec000c7a900031f4c000c74700031c6c000c1ff00030204000c4030003009c000c001002f012400bc1d7002f13b400bc01700570594015c3930057023c015c1710057058c015c47900570dbc015c3c700f900062ce800180c20006013800192d200064b880018022000601c800192b600063a38001880600063e98001810200063d48001927e0006329800182f60006102800182fe000607f800181ee00064a98001919e000602c800192ca0006015800192a2000602a8001809a00060a380018efe00063b28001820e00060b8800182c60006000803184aa00c603e847880032594000c2c100031614000c367000100ae030802b92d200ae4a9802b927e00ae467802b80b200ae4b2802b804e00ae018802b92b600ae07f802b81ee00ae008802b807a00ae0ed802b893600ae047802b871e00ae026802b818600ae028802b805601ce4ba8073814601ce1608073814a01ce1148073884601ce066807382120002026c011009b174c487403d80c200f6013803d81fe00f607b803d8efe00f63b2803d820e00f60b8803d82c600f6160803d88f200f61b1803d80fa00f604880008077167401dc061007701bc01dc9690077007401dc93f007701e401dc0d9007730a401dc0470077300401dc8db0077237401dc97100772e5401dcb650077256c01dc7d10077112c01dc08300772fec01dc6650077257401dc6530077081401dc17f0077001401dcac50077004401dcdb70077254c01dc1230077046401dc1170077053c01dc14d0077050401dc951007710bc01dc1db0077126c01dcdc70077)))) (q (q (ReplayFast.packedGroup 6 0x8e32080238d9a008e4668023807a008e45f8023814e008e0118027808a009e33580279656009e01d8026808b22f4022c031008b0064022c00d008b1904022c6cd008b2334022c03d008b22fc022c0a7008b0124022c045009f00ec027c1a50d59008e31280238b66008e0248022807b001401ec1a7007b0bc401ec917007b2f0c519400d92e2003600c800d92d2003645e800d80220036006803d807a013e438804f90da013e42b804f877e032201ec031007b00f4027c8bd009f170c027c969009f1f6c3714049902601161c880458f66254a01ec03d008b0064022c031008b22f4022404796ca1552022c449008b0b6c022c13f008b2544022c3e1008b01c4022c971008b0074022c965008b0044022c34b123100f6030803d92e200f600c803d806200f645e803d802200f6053803d896e00f604b803d889200f61f0803d8c5e00f609f803d92d200f616d803d875200f61a0803d923200f642b803d8c2e00f64a8803d92ce00f6553803d861600f6475803d8fb600f64e0803d87b200f635a803d90fe00f659d803d857a00f601e80458a3a01161c1804581f601161a5804581fe011607b804586a601162bb804592ca01163358045849601164ad804582f605e201ec011007b0eec01ec815007b20741714019934a00664ae80198076006600c803d8d9200f64b3803d85b6112200cc017003301bc00ccdc700330ff400cc9690033011400cc95d003300ec00cc971003330a400cc031003322fc00cc8bd0033004400cc0a7003303f400cc9a50033148400cc62f0033141400cc9870033011c00cc0af00331d5c00cc6e30033291c00cc39500332d9400cc8270033259400cccb50033002400cc38b00332e5400cc449003304fc00cc03d003301c400cc2db00330efc00cc0a90033254400cc8110033259c00cc01d00330bf400cc3030033015400ccd59003308fc00cc3db0033124400cc38f00330ec400cc95300332b1400cca1300330064024c54900932aac024c11f0093074459d40478502153a022c95d008b00ec022c031008b22f4022c0a7008b23ec022c969008b18bc022c7db008b1b8c022c2810a9d00ee2e5803b8b8600ee45e803b806200ee4d2803b803600ee3ab803b92d200ee371803b8bae00ee45f803b807601161db8045807a011640880458a0a011652380458fb6011628b804591f6011619980458a8a01162a58045839a01160b9804589ca01162218045888a0116312804585b60116171804589c20116443804585d6011621687ec807b24ec01ec8e90fb500ee2ce803b92e200ee07d803b862a00ee4ad803b8b8600ee45e803b806200ee4d2803b803600ee4b4803b8dc600ee282803b807600f654c803d8a360b8201dc06100771b9c3fe401b899e006e07d801a806325a449f402b8c2600ae304802b92d200ae4b2802b856600ae389802b8bfe1c62013c95d004f22f4013c93f004f1b34013c023004f16cc07440238022008e42b802391a6242200fc011145d00764b3801d866a1c2200bcdb7002100062ce800180c2000603780018002005e00b801d803e0076613801d92d200764a9801d92e20076011801d8b06007600e80279802009e5ca802792ba009e55e802796ca009e2338027909a009e28c80279072009e5c58027893a009e3e8802796ae009e5b68027970e009e5bb802797ea009e460802791c6009e5bd802780f2009e152802789ae009e65480278042009e5fc802791a2009e472802797f6009e2c480278cf2009e473802791ba009e3328027927e009e00880278f6a009e043802792a2009e0d68027933e009e6db80278b62009e4e5802780d2009e4b28027809e009e08b802780aa009e2e98027824e009e0dc8027838e009e0d980278fc6009e5578027880a009e04c80279422009e56280278796009e29a80278caa009e22a802788da009e1e680279b8e009e1fe80279706009e6ac802784ce009e0d08027833e00aa011c0170047256c011c9690039007e030801f92d2007e073801f803a256a00bc061002f000400bc969002f25c400bc011002f254c00bc30b002f1eec00bc7c1002f136c00bc967002f0b6c00bc017003f257400fc01b003f24fc00fc065003f039c00fc1ad003f243c00fc95b003f085400fc863003f026c00fc413003f2a9c00fc4a5003f0df44d8401b8b3a1a0a00bc953002f000400bc971002f136c00bc967002f0b6c00bc7b3002f1eec00bc30b002f0ce400bc2dd002f205c00bc269002f25a400bc93f002f122c3ab400192a6000607d80018002005e00d80178f76005e3d980178672005e01180178aea005a00dc001003725a400dc069003725a400dc01d0037256c00dc005003500760088a8e803725a400dc93f0037004400dc90d003701bc00dc0010037254c00dc0fb0037006c00ec2b7003b017c00ec967003b0e9400ec969003b25c400ec19f003b24fc00ec011003b1ed400ecdc7003b2d9400ec467003b213400ec519003b20e400ecabd003b2b1400ec079003b2e5400ecdb7003b233c00ec8cd003b256c00ecc01003b1f4400ec083003b2d5c00ecbfb003b2db400ec01f003b171c00ec087003b254400ec117003b00c400ec01d004f009c01dcd59007700ac01dccb3007700ec01ec77f007b10bc01ec17f007b060c01ecc27007b0a9401ec4d7007b00e401ec3fd007b) (q (ReplayFast.packedGroup 6 0x6e40c801b88b2006e00d808380c2020e00b808380de020e18d80838c42020e4a9808392d2020e4d2808380da020e09180838e8e020e4ad808380f6020e414808397fe020e6cc8083958a020e03c808380b2020e03180838d9a020e5038083925a020e5b280839852020e4a880839a9a020e05080839b8e020e2e080838766020e1b880839ab2155203ac59d00eb018403ac95300eb25a403ac9a500eb01b403ac12300eb1d1c03ac95b00eb01ec03ac96500eb20a403ac1b300eb062403ac18700eb2ffc03ac14b00eb00c403ac31b00eb013c03ac21500eb08d403ac95700eb366403acac500eb2e5403ac46b00eb01d4041cb4f01071a24041c083010b1414042c063010b1b34042cac7010b2d94042cc29010b0164042ca07010b24b4042c951010b3534042c061010b005c042c06f010b0284042c965010b11ac042c06d010b01e4042cdc7010b1484042c3b3010b01dc042c39d0aa901664b4805980b21e92041c06101072594041c06d01072694041c123010706cc041c187010711ac041c7470107256c041c81b0107255c041c00f01070efc27f4075863601d64ab80758cf601d62a58075861601d647d8075877e01d63ed807586be227a027c075009d01ee436807b8f8e004203ac9a500e7006c4ab404b8b0a012a027c061009f255c027c9a5009f01b4027c04f00e7046c3a3406b802e01ae282806b8e2a01ae553806b8dfe01ae1bc806b811601aa02bc59b03cd013e030804f92ae013e4d2804f92d2013e4a9804f80da013e4ad804f80f6013e1d2804f8f76013e45d804f85b2013e2a2804f80fa013e290804f80ae013e438804f80e6013e436804f809e01d608b8075863a01d64b2807585fa01d62e9807595b601d61df807594ce01d6371807480f7018403dc95300f7269403dc95b00f7206c03dc08100f725a403dc06d00f701ec041c2e301070d1c041c7bd010718ec041c5c1010724dc041c45901070ba4041c39101072cac041c7ab0107000c041c30b010723ec041c7c701070b14041c11d01071bf4041c0690107015c041c14b0107053c041c715116102062ce808180c202064a98081934a02060368081865a02062d48081846e02060db808192b6020610a808187ae020640d80818102020e169808391ee020e3e3808392ca020e03d808385c6020e1a380838f7a020e2e08083926e020e22c808385d2020e1c880838f56020e2f28083823a020e3fe80838296020e4a980838222020e08b808392a2020e23580838b22020e0fe8083864e22da040c59d01030184040c953010306dc040c23701030f5c040c215010316a4040c32d0103256c040c54501030204041c07d01070c4c041c6050107045c041c96900e7255c039c95100e70ab4039c95b00e7104c0394081927e25a203ec8cd002101ee05a82f280b320ac02c4075934a01d649c80758f7a01d202cc01700b301bc02cc07900b320a402cc8cd00b32a9c02ccb6500b3000402cc9a500b3003402cc95900b3141402cc74b00b31f6c02cc82700b3259402cc86300b301cc02cc8fb00b32b1c02cca4500b3045c02cc5d500b30c7402cc05500b31f7402cc0a100b306cc02ccbff00b32b1402ccb9500b3057402cca1100b3061c02cc05900f7188403dca6700f71b3403dcc2900f7371c03dc52100f70ff403dc19700f7155403dc2fd00f70a5c6ac4059919a016602c807b801a01ee4d2807b802201ee438807b801201ee290807792ca01de02a8077832e01de17e8077810a01de38a826e80e71674039c06100e721bc039c00100e72694039c7a500e721b4039c96500e71eb4039c00d00e72564039c8fb00e701cc03bc12300ef06cc03bc18900ef01dc03dc23500f7085403dc1df00f724cc03dc5c100f7204403dc80700f725c403dc521152101de000807792a201de156807781f601de40d807789fe152a03ac93900eb0dd403ac5e70eb501ce4a88073855a1122034c61900d3255c034c11b12b10046008890880cb0044483405b8022242a02cc011121901462b38958809f186c4ac404987de25a2022c05b0cd5010e037804391b6237201ec84d0a3100ee0378bae807301bc5bf4031934a00c60068618804f255c013c2db0e39008e006864e8033018400cc97300331b9c534400d92ae003600680198032008e45e80238062008e28280c8801b25a4006c019001b008c006c00d004f010c013c031004f22fc013c8bd004f029c013c039004f22fc013c031004f0064013c00d004f008c013c8bd004f170c013c659004f00ec013c6e3004f1d5c013c31f004f1414013c811004f2eac28b40238032008e0188023917e008e45e8023814e008e011802792b6009e0028027804e00e6024803c804f005c013c06f004f0064013cb95004f008c013cc01004f03f4013c467004f2134013c519004f029c013c8bf004f00c4013c00d004f0b6c013c967004f256c013c005004f25a4013c02700732d9401cc8390073020c01ccbfb00731f4401ccb5700732db401ccdc700730ff401ccd5900730ab401cc95100732af401cc8bd0073170c01cc03b00731b8c01ccc2700730a9401cc8270073291c01cc4d70073259401cccb5007326ec01cc95300732b1401cc303007100f60088b90804f0044013c5cb004f21bc013c813004f01245d0402392d2008e45e80238062008e00c8023801a) (ReplayFast.packedGroup 6 0xee1ed803b938200ee456803b808200ee553803b815600ee446803b8a9600ee365803b861600ee300803b807603d2025c45d017900fe021803f808a00fe013803f92ce00fe009803f807e012e023804b88ba02f201fc957007f010c01fc027007f259c01fc62f007f112401fc9c1007f004c01fc1f7007f1a6401fc6a3007d011e00f80478256011e0c5804783c21802013c043004f255c013c013004f03cc013c027008f048c023c04700970b6c025c1b3009706fc025c017009703ec08740478026011e4ab80478086011e07980478bd2011e09180478472011e0d180478042072a021c00312b9004e0098956807b21bc4b44013807a004e4d28013884e004e001801392ba004e0218013800e004e01e8013934a004e2138013868a004e03180138892004e4b4801385b6004e0098966808721ac021c85f0087180c1f0403d934a00f64ab80008077061c01dc115036500be01780608027004c03040398b3a0882016c06d00c100a62ce89aa80431b9c030401f842a018200dc21300c1005e2ce823480172564005c00d084d001e4d2800780b6001e4f888ae8007255c001c003000f2564003c00d000f109c000400392d2000e001800792ae001e0008007800e002e005801790de007a005c59d00170184005c95b0017194c005c17f00170554005c14900170544005c9690017105c005c8cf0099001e4b4893e800725a4001c93f00070184001c9a5000701b4001c003000f2334003c95b000f032c3a3400380c2000e2ce800392ae000e4d2800392d2000e4a9800380da000e001800781f6001e37380078d06001e203800792b6001e282800780b2001e4448007800e002e091800b959e0142003c061000f1b9c003c267000f03ec003c969000f255c003c62f000f035c003c863000f0c64003c08b000f0044003caa7000f0c2c003c82d000f150c003c51d000f0c7425940038b3a000e0308003802e000e02b8003809e000e4ab8003934a000e040800392d2000e00d80038c5e000e34b80039852000e10a8003846a000e07b80039b32000e0bd800382fa000e4a9800380da000e5628003972a000e03c80039b8e000e29080038052000e22980038766000e282800380a6000e5698003807a000e00580039556000e1e580038042000e4448003925a000e6a68003805a000e03d800392ca000e65a80038006001e5ff80078076001e6ac80078086001e55380079152001e008800780d2001e16980078072001e0d98007830e001e0c4800783d2001e235800796fa001e03b8007800e2542021c06f008725a4021c8a10087022c021c86f00872b1c021c621008d00ee4a9803b8f8200ee03f803b80fa00ee16b80748073046c4ab40038b3a000e0308003934a000e40d8003842a000e11a800392ae000e040800380da000e5ca8003800a000e3e880038e8e000e45280038baa000e33f80038222000e08c800382a2000e0a78003829a000e45880038a96000e185800385a6000e1498003800601aa016c061005b256c016c7a9005b05fc016c8a5005b050401640218a0a00863ed802180b200862d1802192b6008630887c28017005c005c59d00170184005c9a500170204005c957001725a4005c215001708d4005c62f00171a5c005c521001700a4005c4530017371c005cd9900170ecc005c05300172b4c005c03d00171414005c0f7001705ec005c17d0017254c005c06d00172b14005cb9500170e94005c0670017065c005c9510017012c005c965001732d4005c303001701cc005c187001705fc005c1e90017256c005cbff00172df4005c82900170f2c005c059000f01bc003c017000f30a4003c079000f14b4003cb8b000f1274003cbf3000f2304003c039000f0f44003c53d000f2e1c003cb77000f2fbc003c853000f237c003c4d7000f1444003c0d9000f010c003c021000f2fdc003c8d1000f00ec003c665000f254c003c889000f24b4003cd4d000f01fc003cd59000f1fdc003cc9b000f3264003c1d1000f0994003c393000f2e9c003c0070017002c041c86f031d01fe4a9807f8f8201fe595807f80fa01fe158807591522092039c06100e72594039c17b00e705f4039c1b300e713f4039c20100e7053c039c14d00e722c4039c07f00e705a4479404b92ae012e4a8804b855a012e025896880a70184029c06d00a7255c029c1ed00a7046c0d9404b8e96012e444843a80531674014c06100532694014c5210053255c014c081005325a4014c62f00530a6c014c69700530854014c235005303dc014c17b005305f4014c5c1005302f4014c3470053146c014c33100530dbc014c36d0053259c014c2e30053059c014c0290097081c025c07300971094025c9650097014c025c71b009707ec025c46b00970624025c1690097012c03ac25d071d01ce4b3807392a601ce3dd807385b201ce07c80738ee201ce3be8073959a25da02bc06100af013c02bc95700af269402bc96900af006c02bc62f00af1a5c02bc21500af254c02bc0d100af036c02bc0dd00af116402bc16b00af015c039c1fb00e705fc039c95b00e701cc03ac5c100eb02f403ac05900eb0d1c03ac33100eb0b8c03ac42500eb1eec03ac2d900eb004403ac8a901f1006e2ce801b80c2006e027801b842a006e11a801b92ae006e4d2801b972a006e091801b8062006e03a801b8012))) (q (ReplayFast.packedGroup 6 0x11dc004c31b00130024007c267001f0684007c4f9001f01c400e4009805600264ac800992d200260118009822e00260038009836600264ab8009800200260128009800a00264b9800988ee002602a80098006002600780098012006618780198032009e0cf8027850e11f2004c93f00131b8c004cbc50013256c004c18100132bfc004c39300130024013c5050729003e003800f8056003e4ac800f800a003e4b9800f948a003e001800f801e009e05980278f2e009e0cb8027813a009e1d3802792ce009e02f802781f6009e00c80278042009e0148027804e1aaa011c957004700ac011c00700470014011c02f0047008c008c95700231124008c62b00231854008c5130023173c008c48300232564008c01100630104018c1cb0037185400dc039003715f400dc01b139100be1a385f08057255c005c00d00170004005c02d0015008e28d8286803f147c4b3400792ae001e003801f934a0002003c9a5000f255c003c427000f008c003c007003f007c015c0fb0057136c015c967005701242f4402390de25a200fc005003f1f1c00fc7b3003f1eec00fc965003f197c00fc19f050d004e13381a0800b004c002c005003f255c00fc001003f003400fc01f0047008c015c9690057000c015c95d00571124015c6b900570c6c015c8570029009e30a80278c12009e306802792d2009e4ad802791a6009e47080278d16009e346802780be009e29380278a62009e1b580278512009e16f80278ee204da011c96500472564011c07100470ab4011c2db00472544011c9670047032c011c055004708fc011c3d900470f6c011c2c3004706cc011c03500470174011c46b0685007e001801f92ba007e011801f803e009e01d862a803f008c00fc62b003f008c00fc013003f000c00fc95d003f007c013c7bd08e1007e002801f8006007e4ae801f92ae007e30a801f8c1a007e011801f92d2007e1cd801f90da007e3e3801f8026007e000801f801a007e012801f8c02007e118801f804e007e07d801f84ce007e224801f8246007e18d801f8d72007e018801f8366007e4e4801f806e007e007801f8052007e2ff801f8056007e06f801f8646007a013c005004f000c013c95d004f004c013c957004f0004013c00d004f0094013c601004f008c013c47d004f0b5c013c0df004f0ce4013c969004f0e6c013c027005f1e44017c02f0891009e0818027927e009e46580278996044a011c01300470014011c95700470004011c00d00470b6c011c023004b2564012c957004b000c012c95d004b00cc012c31d0afd008e002802392ae008e0008023801a008e4ac80238026008e001802392ba008e4b4802392ce008e4e080239532008e00b802385f2008e1cd8023804a008e0118027804e00f61138474804f25a4013c93f14810096002802592ae00960008025800600964ae802592d200964b380259382009654c80258736009643680258c0200963558025846200960118025952e00963b984ea80470014011c95700470004011c00d00472564011c0130047000c011c95d0047259c011c9c100472a64011c01700471f1c011c4cb0a89007e4b3801f85ee28ea002c005003f256400fc02312ad004601d862a800b25a4002c93f000b255c002c03d000b0014008c01f00230404008c02100230d14008c951002320ac008c7430023018c008c929002303cc008c011004b259c012c30b0c6d0016002802592d224fa002c027000b256c002c013000b0014012c7bd004b009401fc1e5007f283c01fc02d025500961a38025808600964ab8025868a00964a88025804e00964ad80258026009631580258892009630a8025824600962e580258b9e00962898025836600960a580258baa00961d4802583020096507802583de00960e7802592d200964b3802580be00961d3802591b200961418260800b010c002c957000b0014012c62b004b1124012c615004b173c012c513004b217c2ed4005808600164ab8005804e00164ad80058026001616d800592ce0016002802592ae00961a2802592a2009617d8025861a009601f802587c2009609180258b9600960a580258baa29a2002c957000b0b6c002c967000b0f6c002c3d9000b25a4002c043000b120c002c027000b256c002c013000b216c002c005004b048c012c5cb004b144c012c1b3004b0ea45434005914200163ed8005855e00164ab800585b600164b3800585f200160218005868a00164a88005804e00164ad8005800a009600980258c5e00963048025805a00962ea8025804a011602280478462011e446804783ee0f22022c601008b117405e40418316010634c812a802f03ec00bc1f7002f011c00b403f88ba02f201dc02100771a540c6402792ae009e03180278086009e4ab802792d2009e22480278c5e009e17c80278c12009e01f80278076009e0138041834e01061188041879201064468041927e0102013c043004f00fc013c03b004f0114013c013004f009c025c18b025500ee07d8016804f255c013c043004f25a4013c62f004f1824013c449004f0c04013c93f004f0104013c027007702ac16240278086009e4ab8027804e00ee4b3803b92d200ee1a2803b92a200ee437803b8e8600ee4b2803b80aa00ee11f803b802600ee317803b809600ee304803b889200ee180803b85f200ee25b803b808a) (q (ReplayFast.packedGroup 4 0x1f1c000c001000b2564002c00d000b0194002c05b13e100064b4800192ae00060008005801200164b280058e860016004800592ca0016000800589b2001601680058f8e00160038005800a003e008800f801e04a2008c0170023146c232400f84fa003e4b2800f8736003e26c800f8016003e3e3800f817e003e224800f8c56003e008800f8566003e09a800f85aa0d6a000c00900032594000c00b000300b4000c00700030014000c9690003255c000c001001f25cc007c00f0027005c009c44900270c6c00a400f800e003e4ab800f800a003e0cf85f0801721b44b440098012002e015895880130024005c0d300170344005c00700170014005c00b001f2544007c46b0241002e4ab800b8012002e53b800b92d2002e4b3800b8026003a004c00b0013099c004c0090033254400cc0070033001400cc9570033068400cc01f0931002e4b4800b8032002e4ac800b8016255a00cc0090033254400cc957001f0d14007c001001f000c007c007001f0ab4007c02d001f0014007c477001f25cc007c3d5001f00e4007c0fb001f0084007c449001f14cc007ca09001f0c6c007c615001f006c007c13313910026002800992ae00264b480098046002600080098012003e2cc800f8a361122004c9690013008c004c0050013255c004c0010013) (ReplayFast.packedGroup 0 0x4a9800192e20006000800380062572000c00900032594000c00b0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x9200100000000000110100000010000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x9200100000000000110100000010000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x9200100000000000110100000010000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 148, 176, 184, 188, 236, 249, 252, 255] 0x9200100000000000110100000010000100010002000000001100120001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
