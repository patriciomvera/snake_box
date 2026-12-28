import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x140850))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x101153) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc05792f0)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104177) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8a1)) (.fork (leaf 0x10315d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842e851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43685d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd4da2246)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f88e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e88c)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12689c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1021e43b875) (leaf 0x13e84c))) (.fork (.fork (leaf 0x102151) (leaf 0x120890)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021c434851) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10f18d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ba36c668cb)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x121812)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x107147) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d85d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215422815) (leaf 0x123896)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce31c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122894)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc157b2f4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1422744c895)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x102131) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x108177) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631461883)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12789e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a228448889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10117b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdf5b724c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xd619431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107151) (leaf 0xca58d240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc778bf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1941a825)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x123816)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4581300)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdd5b324a)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc7d8830e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631461883)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720d419825) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x102169) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1151c5)) (.fork (leaf 0x1021842c851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd55a3246)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc658523e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x19626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x104151) (leaf 0xc9d8c240)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021c428831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b1)) (.fork (leaf 0x10215d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x10f195) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c147) (leaf 0xb4d62234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x13e25c4781f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f80e)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x129822))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0xca18c22825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1942a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12681c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104139) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10a177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x120810)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1101d9)) (.fork (leaf 0x1021c436831) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x10c15d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224447889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbfd782ee)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea39471865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc758723e)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda19416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a232463889)) (.fork (leaf 0xd619431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x109151) (leaf 0xcad8e240)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28041d844c992ca259c17b44bf9422298225cc69514a112ce2b3852c895b25144a48a6c893f15a45108a56871b239424f438b87160e3417a449f91d20bea249c69914a1122609d813d05f1121e1c2838105e912161c4838705e9120e20c841f08cf21ec49144659de63c0a1d1c3a31a7511561d18d3888730e8c69b4431874634d2217c3a31a650cce1998c4e885b0ccc626442b8666312a214c3331891109e1998c468337066c6204425833630fa211c19b187910360cd8c3a880f066c61c433b8676308a1fdc33b18410fbe19d8c1e87db0cec60e43e98676306a1efc00b18250e661cc8bbc87bb0e645dd43db87322ee21eac399176d07160e28b9a86fb0df45c543d386fa2e221cac39516f90ce61ca8b7a866b2db419a833916bd0f3e19a8b5a879b292c414431f949a0c7a052ca4d01490eae1828633110e18a21d2cd4f106e35421d1cd2f000234c21cfc7990f361e743cf82fb10e221d4536439d840e29520ceca4d033206721cbc05514b10d66044808086a32e4c5ca80998c7e026452d433b982e0c5460c419b986a30dc0ccca550332066c52b86f714b90cde6128aa1184d0cce621832718890cc66018c0117ae2a645ec400b9786002c1a6839917fa0cc45d68bbd179e002c1cc81c517fa0cc45ff8be517ce2f5c5ec8bcb17760e745d5433197da2e8c5488ba480170e7c1d18399177e0d345d8839717420df45c8835906660cdc19d83510662002c7808eff1641002e0058b2e86630cc459e435186a22d1a19dc33b16a90cde19b8b6486670ccc5ba435986b22e0a1d1cbd317850e7e1cc834d038a2fa45f58bd717b22f0c5e78bbd175e0e765cd8b9315162e5219ac33516920bf45a54335866a2d321cccbb306462ed21a6c1c5072e2e7a0e2c399073a0d3419c833516de2dc45b48b5d16be2d645a681c516950e761ca8b7e87330df45c64397872e0e541ac8b80872f0df45c7439596ee000c5bc437d970a0c145c3435986660d345b94333866e0ccc5b1433786760cdc5a9433b86a20cec5a2435186a20d6477f8efd163d0d660058b2c86a30cc459d434d86660ce45b04333866e0ccc5a8433786760cdc5a1433b86760d3477e8efb16390d360058b2a86770cc459c433986660cd45a74333866e0ccc5a04337866e0ce477d8ef916350ce60058b28866f0cc459b433586662cfc19a83371dee3bd458b433780162c9219ac33116650cce19983351df23bdc58c433580162c9a199cb3506632934598400b94922c8a004c009159e002a197c009159a002a196c0091596002a195c0091592002a194c0091582002a003c009156e002a002c00514fa001a193c00514f6001a191c00514f2001a001c00514ee001a000c00114ea000a18ac00114e6000a182c00114e2000a17ec00114de000a17dca4f149629a217cca4d1492299a17bca4b149e299217aca49149a298a179ca4500150bc6521800a85df28a400542ed944e002a175ca2500150ba6511800a85cf271400542e592a6002a171c84f000d0b86426800685b3212c00342d19092001a165c847000d0aee41f8006856f20f400342b59026000a152c81100050a3640780028513202c001427f9012002a13ec709000d09de383800684e31c14003426b8e06001a12dc701000d096637e800684a71bec003424f8df2001a126c6db0005081636c800284071b5c00142018da6000a0ffc6cf000507f6333800683f7198c00341f98cbe001a0fbc65b000d0796312800283b3188c00141d58c42000a0e9c61d000d074630d8006839f186400341cd8c2a001a0e5c5dd000507262eb8002838f175400141c58ba2000a0e1c0070b9e00120e0c0070b9a00120dfc0070b9600120dec0070b9200120dcc0070b8e00120dbc0070b8a00120dac0030b8600020d9c0030b7e00020d8c0030b7a00020d7c0030b7600020d6c0030b7200020d5c0090b6e002a0d4c5a70011069e2d28008834b1624004417f8b0e00220b8c585001105be2c0800882db15fc004416b8afa00220b4c4f90011059e27b800882cb13d40044161885e00220afc42b00110576214800882b7109c0044159884600220abc33b0009052e19c800482930cdc0024145866a0012093c33300090476198800482370cbc0024119865a001208bc32b0009044e194800482230bec000410f85f2000207ac2f7000103ce17a800081db0bcc00040e785e2000206dc2eb00110366174800881af0b9c00440d585ca0022069c2e3001103461708008818f06e400240bd836e001205dc1b5000902e60d98004816f06c400240b5835e0012059c1ad000902c60d58004815f06a400240ad834e0012055c16d000102a60b5800080ff0594000407d817a001203dc0bb000901e605c800480ef02dc0024075816a0012039c0b3000901be058800480db02bc002406b815a0012034c0ab0009019e03f800080cb01ec000406380ee0002030c06f0009017e036800480bb01ac002405b80d2001202cc067000901060328004807f018c002403d80c2001201dc05f000900ae02e8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcee1b08a58866f0bf42ef433394ae1bcc3cd878e838b221c44182f6833736841ba8da280170cdc311833303360df4619833b00162f0c0e28bcb07be0cc45f0400b87be0cc41a68be517f6002c60a462398a2317219bcc7118de188c62f833718c1188e1be8c2f084a10b41fdcc5118b50df61fd862307b62fec1be834d17cd188e60883db17ea2fb46078c03153630021edc37d17c62f0c1cac335178d0df619a81c517990cd61ed86230c4a0df41ca8621066918961a88b988c4718545d4462194b229545b4805716cd001e69080071a45187e6ae80051abd18766b583471ad9186e717894d1c59152674c84ed1d350cb61968ec30a923b02196c32d14c10f76771832f1dc90e6677580091dd90d360e28bd1073218541a68bac838b0f7430d83510389186e30a8baa86a32e4c1a88a51012a2e521d2ca591aa2353c1d2831d14b91866048808d14b624c4528428b8516295a30bca550432012426842b399b20acc66d46159746028c5d246139802300c105c6cb0d8a0bea103ca55040e02bc105461186460be2307c9350bde214c430415382a60be225ece7d097a39fa306c88d0c6218a2304c19901461e2414546079172296a302ca6113be2c2c4f34295852a295a301c06900da0982300c07d00ee0982299c53314c117fe3948a528bf301441ad45f7847208ec17a45e993f2256c4f445e58fd20afc52945e38d2e29422eec23b0101176e275843d08ed176625284a705f1175e228844f05e9175627384ef14d5174e52c8361150a0d8a2e8c86f10f20bea2e7ca5b104a24bc44289f90b990d1e52f834714b1173645d8a5a8b970a6414945c985360be22e3c2c30f95171636386c914d9170e4d1899f133a268417d86c10d8629b22e0ce7d134a39fa2dfc261150e0992276c4ed14bd16f60c0853e8b770d1c26e45b989be297a2dbc6310d21161e39c873f14d9145e52a8a590b0613441ad8207022e04ae05782f88253227c28b40338e1e1d7c3e540319422285452e84f914ad00be014802505fa00bc019805900b600c409581290b0e298452985b714bd161e0948a61025600c4529802f14a20104012802705fa29542c38599026a04dc52b87fd0fca297c2ca8935129a1f3c2da89208b6f29442958595126a1f942db894f0b0516de490892310a6079417b84d10e1e20043e645b58eaa1d4c2cec85305ed15e644e857885130a242bcc853123d04a6094805b005200942c1432d9d823b0c19689ff14b504a60128059005e29440188a5302521f942a9859d14ad154e3fc87570f9d04a60138025008200bc528803114a604a452a81370b320b7452b87570fca1f3a26cc7e50f95122e47988ef05f5114e552820c825700a4012812b00b6160a1afc35f14b109f66468ca284e3336414f8cda849f237c56e88d88257009c0178031025600a42c3805b008201640198003004a0bf42a9827d14a6298426c8a510fca09c41278a5714be15e42d38453088a297450d848a8b63297c22285a68b5f230c52d45ad8ca6079426a41ff83b207fc17b42a5854a297a245c83713310a9622285a684fb29445298935054a09f45298a6109b2253c52b8a550cae2964245827714ae286c46b88370af1122e52e820d06c2122c2d342a594aa294449a813705ba294452987e514ae295453084d9054a296420f820d06c214ac18e848b091e09dc2d68a61111e2254449852d05ee1d6438787d2854b29443f28a5d1436296420f852b04ee1a4c56a82fb1062235c46f8655111e0bdc38787530fa50a2614482a510c116b646f8adf11b9130e2618a6a84d709ac529412b8aa6295c3ab8059004a28542d687f90cae1e2c0cc812b042116b62a98a570eae00bc528803114a61f9452a858700820094013813705ba1f3a2d4c6e30db9135e52f84d71586136a165c2cb14bd169e26b8a5e8b4b297450884c91331168e755832b1d59154e52a8059004a134455285528b3b29542688aa50419166e73e8e7f135626b417d459985aa04da2cbc94b09a9162e547813089b3136452f45899b8a376a194ce3b065238f22c0cecd0b01161e094805b005200942c14585887614ba192c4f10649160e1af8a5884a7094c76b458184a63b522bbc57714b515fe4cf899d14d915f616882e110bd15ee52887e50d250ade15b82bb10bd153e4128a5a859710cc26b425b94a61ca412d872684e309c4529427783f60b2a135c27704d61c92165c2cb05f5093e1278a5284fb153c528427184fa09c4392457986c229622a7c9350a9d04a60948059004a1342165c2cb05b2217a0d0c4f1034115de1da8ab9076d0b2e0fd82ca8aeb39f42548e7e865b3b042ac8ec284a73b441968ed2849f093c12987248ad31d843af82f68ac713244ef454d913215322a9c20d14a907f60fe82fa8aa31a44528454f94a21f94348454d912e0bda108c21114a913664dd843b09b10c7e18f8541906e297229fc47b157211f2165c2cb05f514c60cb82128a5729443f2850289ff26ec27f4527854a0bda28bc89d05ed14561af8a588a271d5c5304509865a162a051c0a30cb2295a283c53114c1140e52889350d21029652b8659014913fe21984dc89f711dc23f80b9094a0be227cca55032e0e7227bca57142a1e2a27ac197092d13ce4fe89e089ab237458188da89a7284443f88d489a3082c52a44cf93ee26e452044cb93fa) (ReplayFast.packedGroup 6 0x101e19a840708ca2fca196c54906591bc6378832c8df3152437c472f8de21be2396ce7b1d151cae73c8e8a8e5339ec74447279cf23a22392ce571cd11c8e72b8e668e43386422a471f9be2381a38ecdef1c0d1c6e6f88e048e3337bc70247179b8a3772389cd9d1b651c366cf8db48e1710ac6c4461f8c3e362a1d1ccff07451c2668083a28e0f335c675470599aa33aa381ccd719d91c066558cbe8017002c64d46ff8016326237ecbf1080d0cd637e833517911bf65e28bde87333b6c1cc442d9db20e62212cedb1dbd0fee76c8ede86fb0df464143cf86fa3202005c37d001632121cac3cf18d10df637e83fb085a10941ca837d18611bf61e78c6c8df70f3c63543999dba0e62129cecf04a50cb675f832c8df33af419646619d76198237bceb90cc1152674b85488de33a542a4460d9d2218322f8ce8f0be1186e3778e4c88ab38ac22a44399c5210e2194ce270652186c71a43298652390a377c6e70dde388430d8e308ddf0ca471f46e79c161b966fb86df9bc21b766e686db9b761b666d286d79b1e19161d28d7a8857352c215461f9a9a10aa214cd490851108e6a384228c3b350c20643a5800e187430f8d41074a354a30fc61f1ac1187630e8d6e874734441d143ed9a1e0fb21eacd0d07a910be68483d2800f1b5421780071a0e191468b4007800e349236accf10da73374368ccc70d2732c4316cca10c43322c30acc77084f0fa46314407980e0d421f4c5a30c2a109c2038c29180a0fa230acc5118a9168e5f78465978a2f6a19ccb5906710f765ab8338873311941cc83dd1dd10e661cc8ef088cb11942d183dd1dcd168e1cc8eee8a93168c75485491d41168e2d18eb28c1b183475385491d3d18362d18eb08be317c475285491d3917c62d18eae88ab115430d8e3888ab0ca472344398872186c71b443986523912218c4310c3638ca218c3291c8110ae2158431074a356a218c61f1ad110ae30e8d76885310a421583a51ab110ae30f8d66885318746ba4423884610a41d28d568853187c6b244238c3a35ca206c40d08460e946aa44238c3e358a206c61d1ae10e8e1d1840d0c8a347a206c0071a590fb622a83ed0c8a34721f6c0071a550f5621c83d50c8a346a1eac0071a510f4e21883d30c8a34621e9c0071a4d0f3e1e7842b072a30b421143cf98a231621a8c351085210341f68c2a86a3314462b433987aa18541a883d306720f3c31045e98be200e4528441f883e29621e2c5470ab6155c1e245dd860a02842ee4173862a06440b945cb860a18b43144081860a030405080808b8b0c1430645a9862a16a22dec4a70b79170e2f48a608b6f295c0c585ca8b6726744cf85c50b8515f652885b687b7284452e8a15142e13d452b42e185ba200a168c2d105c20f6c2be43ab8e960eaa004c009082e164c2d941ef94a21a4c56c849283770c9c253818d042a06040dd41ed94a607b454e81ee8b17162c09a40bf864602fa29ac53514c114b62968a608a6f14dc5304497892e2972367c79314ad1b363c78a568d931e4452b46c78f1a295a362c72f14a50ec61d88a5a8d87000440a46c19332297235ec00510a11aee4cb8a5c8b570cbc2d54107820e294235cc69114a11a3e3478a508d6f1a4c52846b59182296a17fc00105fd1ab618a8172875f0ebc52d43b38766296a1dac3b514b50ee61dc8a5a876f0edc52d46a9864e1c32353c305010104060808a508217042c528410382062942082c10514a104260848a50805b0bf4016420d841a2952352c49d14b9126e24d8a5c8933126452e469b864e06ea27ec32b09f908261048a5483e707cc529469983da294a038c00300e11a5e0f78a5283e307c452944df89be297a34ac4dd14bd136e26d8a5e8d170c5436e428f851e295a148c29114ad0a4e1498a5686bb0d7452c44e189c2297a344c72b14a51a1e3928a528d0b1cb452946838e4e294a340c32f14810d8e1b18a5886b70d6c52c467f93ce298233ec9df14c119ee4f48a608cf3279453045f593c22982297c52f14c112c61828628895700242d943ef895612c453543db960a219201cc0390bea294a1cac3ef07b6302c6018c010cf20f6c60583311802300c60686bf17da2fc45ee8395178519e60a18a5087b70f6c33c867b07b62f0c1ca8bdf178a0f5430a835107a60ce431083cf16ae2a045ac467b87b62f645ee8bc3072919e65eb8bdd17860e5233bcd050bca340a33acdf3091637d2339c7e5006507ae0f58a528ce30cfc1a282f48cdf298450987570c0919b606780cd05e919ae39e838c8cd329540c8839c8af729442f7857a8ccf247458289228c6f297c26f84dd157618da332c43f05e914c6030803f0a61198e52f84df15761372310c62116d50cb61968ec68cc30cb476243db87b62fda1a8c351172d185630a8ba68cbf296418e85d28cbb098c55182668cb733643d08cda8cb337cc4758df48c9b0b744a686b3025d192e49a8579123e215417b4649868e0d0448f46459a2a0b74689464399ce33a466c8cdb199a2ad4662463f8f16295a31dca5102062a4c0804637868e247231ac07f073918ae52b82930516126c03685d8841f083c52a462785ba2954312c0550739188e0c98a548bbf27dc4f88a6c8967239c4718a6c87bf12cc53043c593ca21fc52d42dd85ba29521b0c1870b7d07360e681d310bd0d361e288eb14b5))) (q (ReplayFast.packedGroup 6 0x128c1d28e7286531f0c19446fb87ba1bea217c4a3085d108e25184228b470f7419c85a319f110a625184288e17128c38543cf87ba0f3a464c3dd07290fa619c83dd07d10df61ee837c8c430f7419c86208b430f7419c85a0800f0ce41ee84a3000e36f2206c33907ba1032462c33907ba168c679457387ba0ce42b9442787ba0ce4213440787ba0ce4203433187ba0ce4198459f87ba0ce42cf8cce8e03002c380472f9d461cba196cea306591be675186f88c1b3a8c30647258be61c92391c5f30e4510e63e1843888ab1f0c70d8454918717cc72948c18be6395245fc8270612296a45ec1950d5922ee17c85d9060e11e20f5c1eb00b207c245cca5d032e0a4a459c27119cd22360848a7f020d222e445888d05ed22c60c9839c9157049c17c48a799b20ac466d48a394b6024c2ab83ae914329843ab8a150cf9227e3ab8a569137193c46c489794b60fdc2bb46bf98061afc60048878eae154c3fc8af10f91220e3f7868290fb0ce41ee8c750ae521e604980950b9917ee42a85e1925e247a082ca51020a2a1c08443378bf6178419b4267811a0a6c133482d8aae20b243acd8d1b6221c66ca88639af2360242ec5f30f8639646c68d831b2a36c46e18dd71bd6380470a84391caa398c42c8e5f1ca60ca47088dfd1bce374c6e0885b9b5a35e432248599d4639dc417872d0df21834428c2530dee160442c48158d8e2bcc31f43358ff21d5419a46ff8fca024c528465f8ba6197c2a0400b87ba1bfc40a8c730fd221440054815879e002a3f4c80d18bd17ce52f8e490882392a1eecc25030e309a19cc339102a29442f983dc8947128c3f48a5a8f87387c70e87c31286294242ccee1073121461ca837c8f4f1e9c52d45158ba2145201aca53006a13ac427c18503d5011e023802f005921361fe83ff14d51cde10a87368287300c0a18c0090970144424c0350059011601780450059211e181884586320bfa15dc2d905762362421c15707960be2420c53b0a7120fe05e82f88f8b1f14434483d86d60be241dc09d010520e62728a6a905f3a1474385751cd639c2416c093100d20ae643822b191120a60cc86ce903b33643d48cda8ca3324c1a8cc7507a50cd6328863e86630cd41988350820700e42f78102902f31d41e78a55192a325c4068c7d18be0e5240ac3dd00720ce2409cd811b29204664387351911203e083804102052036643821d191107ce52982f90dce00dc0f9480b9cbe39c2185ca5b104e292418542a7811a0a9c32e4809995e32da403c18504bd200e66c87ab19b520060c2847c84b31b2412c863e8ffb0d0c19e82f48fe3027c05f47b78bda26ec3db47e99a7a0c2469f47d3942215b452e47c786060bd23e1ce1d0802387a251cd3d104e34fa250c4a309411e663cc87c28f8b2b4c433474394ae1e6c3a147c38f3e29b23e0cdeb1c01020e04186a68e73014c39c431b86360bfa3dfc34d05f112862508a6a8f7b1e7417d47bb996e33323dcc73d0d0d1ede4318aff10c91ed631984b08f5b18bc25841cf90c2073c43447a7871a0bec40f86b48b73297c27585b88f4b152c29747a389d6138a3d0ca5b104a28242e647978bde26d443047958ca612c213cca51127e17bc528863d0fde1ae20e9c1d3039e1ada13ac27504f20e723c9c0c901960bd23c8c92d127215fa3c7c1d10d0d1e361478aa505211d0e37986ce8d3315143a141f394a61a6454f81f28f171f2457887ce8f1317943e747878e221c3c17b47858bce0cda3c0c1790eff064c356477d82f21ab23bdca5b0c6628243bb477983321bd414745a98e1e16a23bbca5b104a133a3bac95d12be0bda3b8c81b0d8515662ac85450cf11da602c805d02111d8e17a85f702e51d6e4d089a305f5025e04b8099813229423a8c2dd0f9d114e52a845309a11d3e2a587438ab217d2332c43d0cc91cfe52e8a1314ad1cee3fb87d90f991ce601a80cb00591cde0c081f08e67091c12282f48e630b743e446fd8fee1f5c3e742c7858e1f3a377c1910d59112e226844b05e91b9e10a821905f11b9604983b0893b127452e46df94a60af40bc81ea880310044a08a5a86930d241a582f48dbb024c52d46db92c2258c17b44cf94b624bc2e6432f92660cbc3f884ce8db329440858a8902091b5e72d8e6e8863393c71184308dab37e470646d39b9e37a2368cdcf1bc51a4e6d38dbc8c8b35f46c8461d9afa365a217c42f0c3918b666f8cf28c53337c67c46218b3e332230dccb3199118566598cce8ae715cc65143e987d231fa305cc6518fd10361f48c7887a7319463c43a587a60e943778e5087a7186c72e43a5874a10c43738e24874b0e943728e0e874b0e9436f8dfa874b0e9436e8de4874b0e9436d8dd0874b001c36c8dbe800f001c36b8da8800f001c3228d92800f0e941e9840d000e35121d2c3a51afd0f4e30583d30daa342a305c5a30da633d22d1c5a10da233822d0c59f0d26332a2cfc59f0c5a32d22cfc5730c4232922b9c4270c2a323a213c3e9084e31ea1acc305002612141ac43e9880e0fa463344ff89fe297a2b8c8990c5e0c143a886530c5115264a8882a89e325443054421938226fa16fca3f11ed0b3e16f82ce86ff10841bf423789e208da188c573062111962d0857086f716841bd43798b3e0de2186c59f061908d62cf8234866b0cd437e4351866a2fc41a885a31811) (q (ReplayFast.packedGroup 6 0x27ec333864b124e0d1c32f82bf04be0254258865511a2295c0ca86c0915f13ac23e814505f207ac15f87cf05ba295437388ae91f723ec3b0864a91f723ec4f5490d94a205f44864941883e29643e782dd121d243647d86ad062a04a44a08199062a04a43118a5514ba1b040b98a571066243417b4941862a1d84325490d8caa12c42e28095076522be52c804d09a1197e20f81990f9e0b74311877b0d820be408e865e81e305f407889130a3a148c18a86ad0efa06644578a5c904f0d1c3bd44cf94a624e4049809514b6209c26748af91f60b6436088330ad120de52d83b915120eca078c3150b2a244c09480970a0a1474291852113aa2734078841f0ccd03c60788a5502fa0c5409481730d5a1df452b819914ba1b0441b8a591066015417b865506b612c445786488ba7051417c40f1862a04a452d8667083e243454489370766247c52c834701e227ec183893d0f160b743bd85d305f1243652d8093076903c649c8a530f160b740be8309121a097c06f80f114aa0154098493d94a613ac0bd853f0d5a02cc17c80370d2e1b9c52a4913812e0c542ca85050a4206b448989d3127a244c4e985950bf524f652d88550c96247c528893701260ed226cc78709b1244e0d881ad0b2a148c282851d122606b404b83150b2a141429089dd127a250404985fb10aa122c1da49418bf6296a49ec64b14a1244e4898a530f0e1f2c49e88850bf51eae0d881ad0f5524f63f28a5114b61bfc184491382f22244489493b8ff218fa489c8fb13d51dde02a8582891724dc48f40978b2a025c24587770ad2296c44285fa8eef165404b851d122605f42458595012e296c44283150a0a147429186670bf624bc20f82f7123e0d1c3bb878b11ee1ddc3c582dd14b2295448d491394b62214528893114b2192418a864b0c62240452984eb0d29243e52a890b8ef6246a47bc2dd083e1dee52c8a55009a0d7c03084d08eef296c4428a530d5a17342df80b112720af43bd809513f21dda2e6ca5b125e22144fe85cc9157012c2c540998fca05e45294095812a02623bdca5309d607ac45584768b9b1dec31985cd09d6209c23b48358baa29523f1c04b05f11eae3ee87870f951df631186ac8917214c2ca809714b62214497891e864b000c17d415990661b0a057c9fb13d5025e0ac80970b2a141428e850f0a46148405743098fba05f448b40af815e294c34a830914a6174c1a3817d0d5a1df4489813d003a1d34448801700261e2c48e8a5914aa0b74311841f00960644268864d00c202941ae8325014d0c260be85d30d5a098412f88fb0bca0c243ab8a5702e62952184c19911220d1c3c587cb123e296416e890f0e22295449b892f00aa19a418483b114ae195409386cd05f21eac3d480030916242c17d477192c21dc2147ca5705262a3c1474309862a0bdc0cc8623106a29742d284c905b21b0c4bb830908ed0c96192831e8e7f29541068a83041d174e39f81770d5902be34a8347112202bc2e981790e9a1ab439f877d0f160b7430b45d39272249c52840af91220d1c48f8937125e24d41d88a51024e05e449c874d0d5a174c05787e308fa29fc05988f705f124e60bc892d857a097a493c935123d246e02a85168ee3214c3b84835906620d452e8623092d24661b88a6a815f01fc05747e380fe245c3ee87e3015f07ac0f880af0ef9245e161825e82b3025c2ca858d0b22141428e8523099a05640be86ac80570164015820c920b057c0b28a6a92070b7416a889f0f15056603f815909d6294c39f877d12050566130825f034a02c406a815902ca241248ac9dd02521c443e5490d8aa6295c0b98a54920b2244333841f14b20d7c482804b12190566535815f02b20ef417c8a5900960d7a489c7dd0e9a294448089350c5e1f2c2bc8786922324dc49783b0920722443a6878b14aa0b7402484d100c2199c20f835e91cb0bdc264883310a61b0a3bec07f05f2049c0ab85d308f11cfe0c48a548bab01fc0b981930e7d174e03f89fb0e9a224447d89eb12b629740c98a54812f0c542ca85910a0a147429180971206133448988e5122229542e9809302f2175452845d38efa06242e9491394a6025c04989008ba70be408c81490ba5175644887df0fda192c33382650962107c52c81a50caa012c52b835f052e0db42ea491194aa2444471805514b1244610b86e707860ef42ea490f94aa0b7452e86231162083c24b803d121b046417c490b90622362483c2d50739241652c833b150a0d8a481c5950a3a024c52889351122247c2dd8a58920329442f7852a91f7285450888fa91ff256c47eca1113d523be52985e511dd08463e782dd042123ee52e88bd14ad23e601e820e91ef294c3e78a5505ba086434b807f041d23be0bc81ea91cb1d844ee809314a2192a471c7cf05ba13420bac1750d5a062452a48dd826201ac09642d9942215344f541cf90d2073c16c82fa919f29843e988910cf1232e27284e2816f097c05b8262902f04fc0a08a6a8b0b29842a2858480af015c52c47c380f201cc12e456394c2284c2b1431d863a2962390c143080d0f462a583b081af24dc20f83d1124d034606b80d109a10f7652a818d042a08321cac3dd18ea29545298c61101a0e5463e8c908de30f7440b45f39d461bc22f8c7c30e4110c62f987c308610e9675185f086730f742f987c30672) (ReplayFast.packedGroup 6 0x179430188951d920b343c886010c06189c2f288d314aa02446c68ddf070e300433b8cef114e32bc64e86f1195232ec6688ce719f60fb43808705074610a430f88c918ea31f47468711178637cc44a8db91c123adc49b8d790cce24d4582892f1b0a107c4a58a5117b2372c1d78d9910722fb409a872110fa22fc3868787032a194430d85890efe329c316871914ba32dc21785f1106633343618ce30eea33dc72c83d50e46108c42e4791923e248c20f883910a61e1a166c8950c4e296c3c882cd0ccd1e46497891e8e2b01cc3c842cd91a61794301841f1072214c3c3423791d6080c52985010a3e180c010801f00322afc44a850b0a32172413285bf04c206a452880950c321fcc35c891f12460d1c20f82910e2a160c34a80d108a605941648233046e0b32475ca5500aa2962469c5e511a31f3457c87ca915f1f3c3e687550f0d22362ba859b14b9220e6d083731b451b566d18da106de29621b9c37314b110c636a843090cf398442c4203957e080c44a86669087225448e42038a3e1404301850b157e107c586884300e601d41328a59057e080c41c8a570f1a2952101c07504ca0afc301829114b202345288603104e080c52a805500e601d4326878904c9210e28f850104be0af413080790536295c15f8a51083e180c55f8a590fe21d4c3aa882690731d543f842918f9a1f2c16e8af90521209e493859d90aa16723f8c7cf05ba1fb63fc8a5500aa04ba3f0c05514a91e4603c82608ebb1fd43ed87ce8e8b1d1432a87ac8dbf18bc3a2851c8dbb2234528464382920be2313c25f00ea0992312cdf3108637d2311ca571986196c304cccd19c5178652985ef1105174e2ab809304d1173e5288bd90e4107d601b821903e9173624487f08b930a642e445c3892e046c24d44f794ae19543ae84f68a83223c44982f68a3b224c32a84b08987188c31343ef827e05041f78488897b13a441c44b799d2190c6618ccc895324bc44285fb0af20bda19ac8911296199a192ca110b850c7620f88910ccd0c2644285e085e7207440182fa85df294449a85ef0d6d0ba673e8e7f097a130a16cc31d0a8107f612c86c903fa2362145c4c911f908c64758508845f209c49141d3845e08c453541958182030c17a40f18952131452e82f913560c9204cc8c11cc5025e0be84b705de1484287851d0a0a165404b809903a603c4291819511220b620cac5cf0ba6199c18a878b05ba0bcc19a83090fb21f9c2e6809514b617ec17b84b10146251446988d10caa27ac52b828b05d206543048a6d05ce1aea19ac7cb0f0e295419a85d50d59174e52984eb08fa131426382f9006e1b7a2e7c315110a296c47b893d122a173637f8308899f1f844d9868085b30bbc29085050b2a025c04c8315099e165425b85210a3a141404b809903a6148c16c89fb13f21b7452c891712721f3c5298a5505ba0cd42ea862485b30b6452e877f14a9133e17b88550396247a16cc1ad062a0b6225bc51d0a4605f425b85230a3a141404c82ef13b2173c18a885505ee05f44e888af14a613ac23b847d028a133c49e85cc8b9f16544ec85210a0a025c04c81cb123d12de4ad890d14b90bbe29085050b2a025c04c81cb0af1074e4ee81c7039724bc36e877c838f15e448f88550ad105d604985ce81f303fc07c825e813303c404b83150b2a141428e850f0a46148452880990ec22774325409982fa02645288175126a224425b41758d5a1f7c3f687e504ca294c05884eb08fa23bc26282f88133294449a80990d5a0c540e38a51013223e435681750fb61fac0e588910ba5072e3568199062a1f2452a81730baa1b3c4f582ef02521e440e58920838f1f2c25b86230252221452e81cb038e1ae435b809503f20ecc3ad88bf03a6219a47cc9d313e624d449184b70fb625244a2857f11f629723c8c77f14ba267425645d39246188c1798a5d128a15fa25bca59123e0d1c491841f0f9e295416e891300aa145a04cca5100fe02643e782dd096e274c4fc88f90ba629744898937076a09543c8829291f30b7452a8a51126a248c48f841f068e296402a8516896f05d425b891b14a202643e782dd00fe0c542e98a5d1282245447c4941942227aa48dc17705f11e463fa87fb0f21244e4918827923e107c41348f982f2294a2e9ca5511f222c225bc07f096e126c4488a1113d512de25b89a514b905d60be817481e31654282851d0a4603c42e985230a3a1414078817d115e294c27586ad14a62954311818914ba256c23e8477028a0be437380370d2d174e0be817594a2276c4ec8913124e199c1a389410fda1f9452984eb08fa11dc0f581750ba5244e4ad88fb14b924363bf8a5491f7188c35648f794b60c1c41b48af93b6275c4ec80970b2a141428e85230a420c5452a877f14ba259419a82f70f0e1f2c2fd86dd06110cd652a86ad033205cc52b83350cce1e2c20f82dd115e028c25880950efa247c1a38a5911ee246a457c41f14b2015441ac12d152604ba3bec937125e0ed232fc7570b8b28544f540f181e2165448980970a0a14742918521121a03c452883150b2a244c09480970a0a1474291852102fa22bc3f286ad0efa20d452c8a5d0d5a066418a81290d8220cc2b482f714aa05cc0c48a570caa12c42e280950aee24dc49186490cbd22be18a88fb14a61ab44ea89cd02ea22bc0cc8a53062a)))) (q (q (ReplayFast.packedGroup 6 0x186a4e5c8b31786103413e87e90ae518a631483d492db05f44b6405d82ae031c17c403b80760174268407b80f6017c32149c988d611bc1d849c7830a25b24e2c9c514ba3b2450e8eca938b3b241618eca938336dc44a8db88837334c25b44138bb22374209841b09411dde3bb8a58937f0b743e746998a8a29842ad8699162a19e2249c4b915a2124a156c2b1055a0be2377c17b0ddd22ce64e823f193d1d6652b8cc519a222ca11fc759047e295a2c2ca610b2a0e0c2c2486f9b4221bc6d149bb88fe2a8c23d49b7829a04ba4c4cdfd131126ce04c8e74936318b421749af926a215449049a1995e09c465b8608933f061415e8266933b2f0c5f68143084d235e46c8b0d11ad266e27684da93332364051812c932f05f40b945cf94b20d041ad42958b920a52203cbc3080e173a4b4ccb9199a25a24cac56d1b31181e52d893f0c7a181a4c9c545087616145598536932322542c2480189d620024c7c185127926363a4874b05ed1afe0c18260880f101c19886bf17d916be52d892f0b5d13ee17c830709f5262e1ea8ce319ed26261288e5e877305ec23b4077876201dc1dc43d5917a0f52217c8bd085d0fb645e83ec8e1322f438443a3917a0e8a003c8bd000d1d1e50a87470cf924a649a8928930f033c027802c8a8714f42a1890c930b150c2d5498394be111434a45b590aa16d24c0ca5f08660a16275869485030a14140839c92ff17bc529497994a224fc2f786b892ef0d0426b49759b3621d2279ca61110a13ca4b9ca61112219f24b8c183094e11f2404cce7096e196c404496d8aae097a220c44114bd25ae643873d191125a61388ce281e339f473f89ad01e1258e6d08da3033620f2362c9f911fd04460888a548d0b1b1456986848f4f06f40e087a686c30a741b04961800a0bea328c08d0ca1044600b80110716043c0888a5900aa0c741ad429d853a0a5c5354959813e0ca24abca570532063c147495594b20d8c542833a92a736842e88da292a329644a7c05506b51a2e37a868a929b1064028802d01d604c24a0ca57141a1e7e3cf86cc917b341415f8d0286fb0df463a8c7c81e339f40788e7e81ab097c06a8260889308e422488bc927b024c15e825f12372abc12e448b87ee122a48ac92f126e1df409383b089eb29742b384f48f4b298424287a486b306541ac491394b2015420c835a921b086c10b8a6a91fb18c4258472191aa2c1c46b40bf8e421f8414880be91f719646fe48c1886629723f9c2d906b51c96448894b12391c1e66c82ad19b51c0e383870319b2336c6688cc5156a330a391c92f110a24a20fcc6b703f21ae2315cda110ee368a2f8c62b14b9128e2f884a288ab1154251442388aa1c8a1eac3d508450f3e1e78c9486fb0df464b44a391821c92215c8c11cc910a621484a30856362a3eac4291b0d15b62148d848873385c21c42c3944215b452b42bf857e294c16187f314a117963c385e50fa9145e3bd85168d87005436145cd804217321c0ca51027a0654084433d867a0e0442346e594b6155c37248cf8ace233a2eac0a90ba922e650a8a5714221f4c45c47378e6e294a425c0c3109523e621b88468c671d2c31984b086b300341ac478d867e1e3230fc04f0c3d227644987948ee322743b840f1898e03c23bfc4490efd190604a8a4b0c810f3645f83cc8c171bec30548ef9262248a40ac81514ad23ae508867a918727f433c48af942a19e2440c44708920bd241cc74d0be920ce12e818514a51fb65088a5c8f1b111c42247759c2a10e2378c8810ca61352361c44b108917163a385c487e710641f944679262119a099c133150604d2101c5f10e45009e1018027030a294a30fc0c3109114662e08a5c8a031b544418a6a859b0b3432c8a5a80af015c52a432982662a1409b429180d201b413142579bfa09464618e11065106a63f288d082c7008400c8a570b92027c3c640d9925e1922068cc870b0e3222035cc87045a3222013c203157e225428585010a3e14640be8027123e248c1a3877504ae09440d4829114be16442f2806b0e221a54429845d08da13943c3850901a20364535815502c60bba068ca5914aa179420f86c3017e295c05188af0c3e19dc16e84b100aa160c1ad88dd01a2043c535819502ba294431883ae80d701ac46986c314ad0a46037807b04061dd41288257157e22540138923083e296448f850b0a02147c14887ed0e22214c37847ed94aa1e463c68a568eeb140428f87e10a3e14043908abf112a009c491841f14b2080c285879104aa02340348a510eea295c3c68a548f231c84491841f14b2247c13186c300da1e4452b47e180ee01f4131479190aa214c37847758fca20e43f88753104d1c86039807904c51bc633b878b05ba1fb230cc7e10c99009e52f8027126a04ec52840278c3224dc101817d004e29542c68591157e186449b820302fa225428085190e42121452c834500a61a540688667125e11b420f83af0de2160a390c92f14b5009e49a8101020e009c242892f14b51bc61e389048cd7321c64488110cd51b0e01080190b92027c05f46778eaa1d4c17b429180fa01bc148406b80f201ac148c2630bca0a42328c021003e00642e485cc8c3f1fe445742cd9be60f2c6fa42379806051c60042038a3e140438a823711d6080c2858519157e14846618a5314ae317c52c862711a6) (q (ReplayFast.packedGroup 6 0x2a54148870f00aa036448185a70a0a148c1d5c88501b20c74254883506b6145c051806d01ce23741d585bf154718d40ca4aa1830616fc063847c93db2a6c4f64a9f8482064c4f14a9d85b2235254dc113023a0d924acc13b12b10a46148888501b2169a54bca9714b92a66089811d06b92a5e0c684a709352a3e14c8a8e8b6f044c08e895485232a5448185b70eae234c3e587e50fba0a4452845b79522240c44285230a1e295c0b185b7012e2a6444280d900aa2214333831d0d860d6c08e80e7152e0be2148c88501b2148c2828055063a20d41488516953329443f28931038e1f2a54bc19511552a4e52b819705262a4c27c49a7934e39f254aca9106692a4e02685c895230d042ca843b0b4d2a3e0c185be951b19e458a85f495171f7c3e54a8999c60fb2156c08d055a1b32542c331080e2fb45258bd89507053417c4a818fc20be24ceca5117b2267253fc01b14fd181e583860694ff006400e81f294fb36bc38b4a7b9362196c35a46218d6a188432d89b091c32094430484f887616e2191c9630646254a2d5c65511c10a9e4b182a70a01155615e884e890313ac0c2855709010bce179800313810e662aa85aa84a7094c1cc4a79814620d2296c23f0e9a14b253bcdfd0871207640e861287e703141f94a478faa36624c2ca4712a51b1649786c48103091c04042c5858a261253ac66d07e50ab6156825c8bd70c9c2e845e38ba2217a216cd831af2275a0e6ca510bd607342f143fb87f610b2311c623142d29ce6bc86928a5f2b14297416182c229aa538c33107a529be6d7897694c7377c36843df87160f7a362c6c5038d293e6bc89d6947718c441349df995e32dc30a8a3a93b337b470049d78c3a27846c68644929b39c42c046b5995e16844d889d1085d16be49785af15b61ad2428c09f10691cb62158e750aea3a1439688508e13032c1a1894c86b3004c00a835888531c2421443a3874610a2385c7090e1510961d1870a84a7094c21243fb84a60fea38bc9d70e2d264e4eb8dd892ef275c6eb43cf879e277a1bec37d13bd0fb667e83ec92bf324c4ec48b194c62982377c99314c11b0e52c841f00aa0d7a31ec97714bd175600886c2863b106418e45cd803e1732164c2bf0591110e22186ee892718f452d44378926294219ec437067902ae05585d48deb22c452a45a98ea6257c37a85a88bfb015c52785fc92d325a44e7405d80fa0172534c037027a086402480709403205c5008a6a915704f44554a6781420bd2522c243010e097a3d3c08701011a3e04389168417294434787a7041526a64d48e7e9277295c32b893a918b151c29747eb9c02377c6f5431386260bfa3edc4890261177604585dc810b026c042442f918a10ba2bfc7eb0fb615fa375c6eb1cf9269e4d38e7e93a7051c4e94969948a25a2532cddf1bcd208e3ba8dfd08aa094421588668b470e343ad882305f50f562d183d494c715142428536949b0234036825c900f151c403483184fa18522c0ce810c1a1602411c83110461af234bc1f114fe1a5a1cac39513b127866d689e094971fe451b47d185ba1f42522ca4519c5292652a8c75101a001a330cc03029a30022c0c32d074a094c33084250b020e6223fc47f153e11e2523c32712c5291632d8cc48c5b18b421746119cfa39fc2cd84c7098a1842521c61313e9282e16a812c90b339d442c872d1cbe39642e08a0a94831fe43e44a3f885639d2316ca2d0c5928f66ca8a329477273c1388ce2947333ec1f64a378e821f7c3e7464380c2190a51acc9113b128ce6d589e09407090412182f48dd7280c73f46a98de6268c375879b0d5128c61308a9d04c528be13e8cb8945b09f430d48739b42368c315887314d928ae33085809453360c6ca4a278c3626c2512cde7144736ac4f08dd286d736841b58da2889311244f04a219382001417949cf9972273a506c0991d6e28324e7ccc30c4633344e74a1799ee0f52353c27d19723332042c0850d4d09a62e48268941b39d4505ce8510a318344284a0794a6086402d81ec9407131426382f894030b4c09846ef848a1bba4ffc817065118ce329863293eb35e400345ab87f216aa349c6450d2520e653089fd107127b6244858a93cf29841c1899293cb027c17c49e382fa1ab244dc8e911351e863aa865511f918f631e87a090b718c432984b08d8b21fc36244499b1a360c6ca885a82f305e422449c58fa6159c33d49c199b20ab466d469b86460bea0c7c18f0d3521062af8840808700bc02149a9934e26a453646f78dee160229dc93110f623ba29aca610a76157c29a48ef9296249245ec87b129623ba459c55b13f211da433c9c510cd21664e2885890bb27144e0885c90fb22cc5e1887c867327044598bc3117a0ce2349c9c10d25168e5e188b30b451c5e4e087168b1327042c443e997860fa2310cbc3116618822d0cbc311661682206cbc3081923165e188b3118915ce5e188b30ae5109e5e1842686632f0c198427d916609f22cfc8b31786167a380c8b30e01002e459800b19563302129c9c504a516064e2858093c327046e049df916632a24ecc8b3194d275e4e08dc28f4324fc3d04043808600b229bca610a6e2acc29747bd8f361ef24e9c09f025d11ee0c2854708ed05be23b816f08f5001e45989c1178636340034851938a1be442849d184e2330a4e7cce5195e) (ReplayFast.packedGroup 6 0x29843ab88ae834f03cc53081a7008e1d8438780ea841716fc130809512f1069e0798a61041603cc023870f0e221a5422d81a714c221fc1118a11151a181426486530f2a22a42cb422394c221fc52e81970622126c16c82c3049e19e4454879501d5082e220839b0c09073e52e81970935069e5308a57110d044e52887e5127e25e42bd88a90d421a7446d410385ea014c27c40f584460be2072c4b5095e29aa023c30b01e6298443f80e5088203d441c8103142219ec302855b047e1d7c3b0843f08ae011c07280f3020610fc2208a611422181411f887f0cf6156c41c80f506162a3c08980f314c203942208103142218143b0875f01d5044e02a8195084227b2023ca510fca24fc2f788270226015416a866d01de2374098812d15360284332804705f217241938261012a0eb4105411394a217bc49f87e510fe15ec2a8830f0d421a7445484d4820703942198a5c81d7252c07540e5917e03cc53080e514a21f9449f85ef0afa00cc2ce820110c103be20f8419124503ae2ce872281cb135c18580f314c221fc45f837b00aa0b540898a11125e039416a805510fe106441a835b01460b6410088d911d2073a072c5b7084220d4157835b0eee028c05082d9034e080434a88d908da23a43b180c3005a162c07780eb01ca040a089c37b061603cc53081130fba1d343e5411381e6044c530831c8227044c23486948843298418e439194c21d3446141138226297416a8055106a1ddc04f853105f22a5c13d8a8e86f7135c6bc830b01e6298443f86591bbe3ad41268cef12960f641f8873b110e1c8c1428cc510aa214c62f837b1b1a15a454888c91cb21f2c3e48caf06fa0afc3f287e70ffe31d4138870119762f6463e870519a2101c55e842519ce268451c8a170ada36046cc89751b2a1c3438b871908422844546839112e51086497887f117e29740898197084229742ba81131cda3a3432c8ddf0ab627bc4398a33132637ac70084230e4e1cbc12986f70c1a3a1473a8099087237f46f38dd31b920eb440785c904ba11b434a442190f2233c407849b0b92118c230825c8757087c53543a984a228946fe43a79236245a1bdc0f3064a044c52e8a6113f221fc4a58723110e214c2b48679119e1cc41ed80311526039c1bd432594c221fc1924113828a044c188439b942223021c8c4c9113a22a4378438f94d60a7415c826286f7014c2fb42d78ad60b5c004436f81720972188ca5d032e1262185c0f314c2295c3ab830b01e60dbc02a8a6114ae28543ab887f0cf2156c18882af06f60e3c0ca8903062a0e7405483aa871f03cc530836f0622015448188dd0a2d0c2e52887e50f95069e0d3830a86f703cc5308a57142a21fc02a835b05b2226c3ab89730882073c100431181e6298420f887f125e1064491430b87520574188830a839f015445f892f15720314481812d154a028c19388d70e4224240e7436f94c2295c3ab8a40861f1f943e642e1812e19c2157c0e706b50a4616a84f884ff1ed43c580a30c9909364a58666840313b434a40f381e621ec06c40f39566015414884d70b2a03cc49884830b6e0d6c16c80e7061e21ec49889231292247c3f28547087617bc42985eb14ae08f44cb819505de15f441384d90f0e080412687cd04fe0abc283839b00ce0b82187c87b1262247c42985eb14ae0b5446e8516861b06641ce42e1871e2a5418542af94ae127c2b386c10d760b9c17089bd08422012118c7dd122d03ce52884d70b2a21ec21d8ab300aa16dc11880f30736142c28f830b061e0c341bd8391071e03040328abf055e24bc24142af86b6160c09a82d9028204f42448327152e286c44d85d106ee139434a423188761a5421d82910a8e3adc55984d70b2a21ec56082310a0e127c02a835b01ce0b642c185b7125e29442c6859109da139423682af018603040ca85fb123e1d8c18a8a9f10a6167452b831f0cee195428e832111ae0c34456830a855f294402a82af0b16157c40b42af893e24bc528887b00aa295c44d82af0bd20e9c0b68aab0e822aa416e878a855f295c02a88bf10c2217c2da836f0ba215740b6832714ba2aac1578aa4874f2944500881702ba0412157c2dd0e8508c602a835b01ce160c2db8d8d19de2fb419886fb06fa002c5ec8a5102860fa455e8cbd0e0635e421285951c1216342c886591bbe151c21d8241048608f4286819505ea295c6618849005a011c6688c5f0bd2202443e8a39139e15b450b8d9910ea1c3438b87190d2a2704497887b0cb2377c45f84ed08b611bc42f8e8d1cb20dbc10182ab0a1208c41d385af1b9232bc513885c85570abc15582f8958324bc24142c981aa0b2412f46e38dc61a0a55fca570f22166409e85c88f0309043c04abd86a20dce3f48a3486df01541b9836f14011b1e746860c8bd721ec3d085b509b1102e0c6849a880b1b1c3668af914ad042e046810a820729440838103091217ac42f4311880a0c442054abb8b3a1e5a05fc08d017d2ace21d8ab295730b641ad4ab3956616541a085a6956f194c46a4ab390f62aca55ac241048619c2559c94b0ccd2abe2e8838d0bda217a19dc2d906752aae2a3846d0b7d2a56186839095231f744c687ca8c1332dc3048a1686a3182c1a8895e852310ec548829115e21c3c54a8a51126212a42f7857c9553081c3ed4aa595361f6a54aca91110a))) (q (q (ReplayFast.packedGroup 6 0x13a42c782c1073108ce0048a61110e295a0e2c1851259068e20c805505aa04b405088dd0b16082c52e81a30632040a0d1ca5d06220d9402f85d8833f297432e880f053617242ec8317093102ce53084c9055d00260048a51033e02cc3f282ef034624c402a88d10f9a295c16e848313a6145a0d1c7110e1e0714402419f8b2a18f2059c00914a202cc45e40df8ebe12a2059c5950c790026059823f01be01540cf874d0e82295c16a80090e961d240d188890b3a24bc48f41a38e961d2402a859d10f624bc48f874114ae08fc21d8595018a10641f988cb0a5a0fe428640098876165406284191196138c29a858b09d2002440b419f81be068c52b80b3047e151c547843b04160b5402a892f033e120c1ad873b0355067e06f81a314ae21ec0cf892f016608fc2a38a8f05aa015421d8483038e20d422f835f0a0e027c14182f900c2084a0d5c13108be12220d1c0b30b6a24bc0cf887b123d067e2ca863c823f0dd441e40df89a616ba059c0b314a21f943e587110e1e135c0e28595100902f624482f901360ca2059c0b30fba159402a87ab0f961c3c0e2827e8167067c05e8055034602cc08f84d7004e145a059c19f0a02015406f804708be02ca0d1c19f0a02015441a82dd0f15067e05e841f1112159433340bd8a021a2c02a87230f160b7441a80a30186135c2c687770b22117c159835b05b23634497843b04022fb419886fb06fa002c6578cbb0e0633bc2a385651c12050c06f8e59008e196443d891f0cce377c746828510a6252462f8d7906a2109465b8cd3096e28e42b68d990e1a067c578878718ea145c2e584b111fa027c5ec8a57198621f43fa80bd0c36277c46c8629136219ac47388ad1152229443a842d13ea372434085e30e2e264c6ea86d310e606e438c8deb1c0637f444682030eea094404c8e5f0e5239dc41783390b01067e21d85650e4621ec28082850d2a13943338949128a1a2c02a878b05ba20d4051830d0186117c3bb84d70b1a16442a380470f96171c3f387d9055a05f40ca85d5033e027c28b419f8306139416e835b05b2151c21d804714ae02f43bd84d1073a23640ce88e70966068c0cf858710ee0dfc11a8377035608ca156c2ad047a1d8a156c2dd14ae02f43bd82ad0a2d021604282f48ec70db42df4723808e037c28080550d16117c059c0b305ba1e2a22fc45f0eed1a2e4978482893f132434540bd893e285450d850714ba175450140859406065404240b38a8e10ec0988489030611e405e80b3041115962ca84d68a1b162c4208565102d14062d7859509ad134e2ca84d6895f01543e8813088d70d7c22fc11706b50eee23484d281bf1c8c388870f09ae16540e2880501be015413f40df88761c8c412870f0e22135c2ca81c5125e12bc4b788791af233bc1428c5f11920df46578cbb0fe62fb41988351196e334c25b8a390ada050c02a800b0e061094704869508e211ac22f858d0b223a3402386591b1a3664386878b123e199c24182dd0b3a1b0c55c835b106a145c08b82b30146009c301809f00da01bc46e88fd0962148c286824104ba065406f8bd91d6e142415c85d50776140452e8dc91b5e16241988351196e330c6668ce3142e377c38c876284ff24bc3c5891f0cce0b742ce841f04fe04ec28b480594a228ec48044af8fe60154391870f0e22135c0e2843b125e1a54238846b008e1e2c24182dd061a2ae441a8517004e180c04f88dd0482295c0ca85d514ba12bc50d89a30d811fce391870f0e22135c2ca81c504991c8e39187dd0f951d8e32c887d1bbe295c6618a1b0c3631d446c89b10cd622b421689f51b92264c6ea86d10da637ac2188e0310451c8e3e587230ec51e963f287ca8f430b641ad430d85ba0c323b1c92f0fca294415f80550a8e10ec3c5848305ba1a5441a851708e2293239dc10f03291cc6061802c8e47135c2ca85ae8e4308fc26c46f18b121c62248ce6b092239b2371c23f0f951a8637a81948d3b280c3d2468f813237f473a82511d0a397c4a6457d8ff215f22f4c18b05f1027604e879086db17241b6829c8bc723a455745cf8dce084a2d1c84b05e90ace66c8cdb05662704154836d123112be02a892f136a20942418ab90eee12bc2e8885f0bda168a2d7c87b049915f63aa878a8af71e1c37145518fca1a3c528419b946610b41b5819b138226c2279c2d50cd112d61a3892f12490e9e15f83a681d303a409c40098aca0022257ca1b113511a616c891286f70dec2c1446185b2173a079c8a911b1011e079804706820d1c5308308884329843a684f281ef03ec07b43ad94c21d344fe8a8c817f172405f82f88737274c541437b84b6178a157ca110c09082e11c899681ef03dc12e41a785ea17dc4cb40ef8fca1f2a023c0f314c221fc0238af100aa0c3c077844107222284302867b14ae08fc2ad845705aa082c18e83ac81df069c02a80470e1e2bc40798a6110fe0dec16a866901de069c02a837b05aa081c33480f308420abc0ca89ec81df294449f85ef0afa03bc3c388270a2e00041cd43ad8536145a1cdc66d11b90dee023869501e60154530887f061e13b438888bf14ae1d5c450822306f624fc2f787a110c20ad43c3437b86f6132432a831d096222a43f988d886f729740798a61034e01545288903063a1bd454d8aa9055e0652187ca1500620c2e16a8a568447) (ReplayFast.packedGroup 6 0x122c04983b08517224452e8a5914aa1b9c52a8a110e9a1cfc02a819908a6134416e87cf09ee1b3c3b2828a877727ec1dd43f3835a06bc3254073802a005c338884514ba2844448831b14b601d403b8329126e01cc1e588df11b225244a283f30caa297450888910e9a247c1cf88550b3a132414587790d761b0417385de87e71e4452a407380ee24dc19480750e9a20dc1d98a5100e61f7c4918a55083e1fc43c842a387320c0c52d42a18b9a0a841518a6a87ab296418e894e8777224447f439f8fae1fd43e740d381a6039c0768a59063a0d6c02a8a5481a716541cc8a5b01a6024c5288017002a14842828ac7071a2964338884506360c4c49a8a5d12b622440498a51012202544918949128a071c47f89f3073e16cc2bf84b8873f297450886c114aa0664373873e81a70e6429085050a4616542c68591158e28c406980e701da0e7a069c3b100ea0ecc49b81a502b6005c00a8a590ce20c4c4488a591462071c069414f94aa053a1cfca59063a29641ad805514a9084652882bd006e18ea0e9c1990d99034e18e80d305f202dc05880bb14aa0afc02a821081a72964025839f03a60dc453580d309a10e7e3bb8a5487370b743c5439994b20e640768ac7062229521ccc505071a16542908ac7002e005444286c514b229743388844871b06142ed437f94b2002452a4047808e29821bdca5500aa13ca1b2c6190f9d03ce079886b073d0556528808f07fa055408043518df6295463a8c7d15790ce665b875919a62022194c06900de0eca03ac07d00ea0eca188c009050a294a15aca5309d606143738264855f13ac39b418f8bb20be42e4818e827f101c37d8c7d146a32e42cf8969027d0ab61fb83f2851b1d2c258428389ce136a04eca570bee172404e427f998a10ba13ec9a91cf909e60508a0a84cb1a5c5294087810e071212dc2f50692261a127c3070dcd08d65f68143081908ce21985d91001069e33281a683df297c21984de81eb321c6448a55105603d2096c0a30d5604b20e8c7df0aae024415f87e51065035e52881950db20afc0e8889101ad074602a84af0b16227a0d1c05512060c74098416f94c228444b941518aaa294a01aca53057a00d20a7c219009a114a0a0ce6d0e5a297209fc4070df631f451a83d304fa277c65785a107aa27443144113847e1e2a079c79910da0e7a004c00910f60362075c31706b9011e2b3850680130024530804701d6110443f883881d70024530804701d621fc1d640eb94ba002453080470e9a1f7413c80f30012011c530887f0fba18cc01980ea81e70154481831d106a028c43f83910f6a0b0c54b80f3018a00cc25440f394ba2374098813d091202ce2ec83170d49011e0048a61022604fc02a8903008e10cc52e80f314a224c453088850bf620140e381b30165011e0048113008e050453040478012044c09f805514c2240c02380f394c2284444285fb125e0c740e3835b106a2a3405982d9014603cc2584047801229840898141008e2974105800914c204fc4818055063a0d6c41a83190142040a0a0ca510fca22140198804808f00245308a570eae04fc4818055022622142fd831d06b60b640a8813f022600245308309063a24bc2bc88850eae240c02382230ab627e40a0814f0bd629420a8ca5d0cde284c2b18a8d12ce201441a80a3096222a446c414f80aa0d6c18c81ab032a1e2c26141418306129c23c413f8b5e044e089813f00122984481805500621c3c388888b15e210640a08055001229844818207083203140d5414194a225e42f7863103de1e1c0a084690345050640c893f0bde0154004820110c20ad428b88a113a6295a09fc13f14a21f940048a61022610644818055008e25e42f7893f0c7207bc0a08a1108d205bc4688a570346117c3bb832514c2240c4dd816909c2163c2c981d1029e05441cd84c114d507461f881308347298443f8441087a10fc33d866d115226620b7c4ed09d6096c2ff81d105f6207c1bd41418fca106452e843311a2295c0d1820b0cda0c644a8413f8226002453089030832015441a813f142221fc19280c50262050402381ab02de002453081131206106402a8835014604fc1dd887f142211a446c88e9018a06ac3bb83270ba20e3448487b682df060c1198a5701420a640b784410cca181433d8709047e156c132416f8306031411a89bb02de138425d8593140108ce530887f0cde088c22088b2827f01540048a61120610640628131027a04fc11a887f008e297421984130346295c3ab8223142a0f144fc8479030606aa0cfc59d1251044e004811314c228440048a61033e1d7c3b080ea833f00240898a610c0a259c43f8a8d033e03ac530419f8f2a194c4548596822708cc0048a61033e044c3b0875f01d5044e52887e50012298452e843310fe082c42d8751022608ec39080010205044e27c804d04fe29443f28979012a298443f885b1172197433e86791152044c127828d0bc909fe52e829b0b92176418b8310833f0024530819f0ec21d7c075419f80122984119888714ba10cc0cb820b0f160b740cf87d307b6170c18c810304762a4a0cfca5d08661a540048a6114ba10cc11983c5110e1e2c16e8235032e0b5c105804709ca13e431e804d00a609fc3c981030bee0c1404385f10ac20e3c1fa80eb0e1e19cc2e3819e84ff29741f5878c846b)) (q (ReplayFast.packedGroup 6 0x295448182ff0a4214143be8a59028e01540378aa9012e06520bfca5514b2051c02a806f0a2d04563b686cc81bf199c20f847708f220dc26684e502e2205c1858a590652015420940d78012296203cc5230a0a01cc529805103fa294411880af158e16442c685050a42294429185bf01aa01cc529859504620dfc06f83071122199c20f8a55120601e452a84cd01ae24dc1fe822f055612f206bc3b5034a241436140799542035c49b822f00f2296206bcac70b221634282852114a2148c2df80d500e6294c1bf80df0606295448183b50c02035c04b80490702016426840df88ee11e41d884e502fe0ff453540d780ba11e418382f9017610b2057ca5503fa294402888910a0a143c2918595015e04ec08a806d02c61d5c18540af94aa014444885050a4602bc2ca85050a4222440fe80d700e6294c388870f012e037c52a8a511206199c3c5837f0d66098c02a8a58815f09844fd80af0b8a0aea185c4a90ccd0bfe33386b30f15098e333841f04c60d1c28b42638cce107c52a891f09161df448a83b11552134410381950c8603b436141d3883e199a06fca510ec21d5c2b4859d14ae000406f848b03a5035e0398a53136a29540fe8a510a0a143c29185950b1a164456386830072179c3e5874d0ec21d7c3ab85690b3a295c0008997151e065406b8724822b09844fd8263015d035e3b882d910a60004528811514ba12741f7810901ae296208ac81b036a0452170c22b04110aee52b82d51171098e52a865f061622e20e9ca510532074a057c74d015d07f6448807314a6165433981fd0ec2192a0fec59500e6294c33987e500a2224428285230f9e295416e81fd104e199c20f86b3028e028c3d6860283fb16540398a530fca1f3c16e8891126a2954491891f083e29641a3890a83a702041da83b105ea049c17c802f0701047e339862f104d01fe16a895880a3060c52c811f04c629440e985210a4607f452b87a700fe0bd402882bb063a052408c835c8577294403f81950a46148452b87a70a1e0aea03fc50f0a46025c03f807d051d0aee52b8a5506f6058c17a86710553010c17c41fd80e6294c1318a5101260bfc15481d31122148428282bb076224dc32481fd06ce122215dc11f04c6294417f81d300e6294c093848903fb1d5c3c582dd14aa015455181a2823f098c52882ff0552074c44885210a0a165441b81fd0cce1d5c29080930a0a0ed449b8a59106e22440398a53083e047c324817d032a02140288aa505ba1e2a0feca590b2a2244290852314ae19443d380970ce20bd40ca80510cce107c4f6411f883e28543ab8a59117e22440398a530a4214142918097032a0b841a386710f8a02041ac811f01460aec0fe805514a907f654c835d05f2122416c800302620b740fe42e194b20b841b387e285c3107c52c8aa505ba1e2a131ca590552224403985210a0a165456382e114a61f943ab878b14aa0b7402a8667083e24d4324869506b611b413142e185c21654448866685c3165420f807314a62244287852314aa240c02a816306a60be454c82e108bd12a61b28a5885c30b843244353926a08ba18dc0ad016a08220a3ca5900aa20d40978a510fca24d41778649028e104a17fc8910b2a0932154c07314a629540048a5884ab002452c41d380e6294c0e98a59001229520e9c303095227540398a530f162b1c00a801714b219c429082ff06260c6c25489d5139a0004448807314a6141428785230b2a16342c882dd14aa074c3d9878704c6248c46a89370146195412a83b083a71e945288837055224dc3d28a5107420ff40e987ca85531e9452880930761098e52a841f12961b0c1a9851706520d9441a814705dd074e52a805505ba0afc3ee80b70fc2098c49182f90912069432686c301460dc40308a6b071e082415481d284ab09543c844a9912201cc52985210a0a16545638303095e1f9452884a913d612cc52c44af80e60c0c44885210a0a143c2918595158e12bc25489eb142229743c68a58895f295452983030002294425789eb0f9e136425883b1126e12dc48f44b3802e005433884b2896f0d1c2598a5889630254258825501461e0c3c844b3908a1fb2257ca5114a619cc3b088268953024c1d88937038d129e49383470509120e4ee81c680f30be42e4807900da295c3ab87f082570184095442f94aa0be4373842d81621cfa1b3c5b7106e052408c8954853b0d9c14e44138f9e0fe616e85168733295437382f9031a1cfa151c3470d2901ce0398a588517023c36e407380e6295208ac89111c901ce2ca80731122199a039c399051601cc2908523158e107c44882a300aa2a6408a84eb12960154448841f07321484282858d0b222b1c04b817b050a03643248a5b126e023c1da806f077e0f1c41a890d1206099208ac19502290fd633885a287e7062c2e7411580aa224414280d90c9219c452d8937010602241ac86e70dba04542684399958e294444882a3926a1924142428b85160e641458a5905c20a8a1ccc92f14b50b8649b85210a0a24d44978a51076201dc04482e08547296414582a3126e01cc2908505125e0ec403b8089012e168a151c93514a10a2e4488a590c922b1c14240838136020a069c9fb0db627aa039c5210a0a143c2918595158e0e6406982a3002e005452c8671108a0c4c039889114b60a2c1f98a5110aa) (ReplayFast.packedGroup 6 0x167449045c780420a2a2e2c17d002e280c2a3862683ef1b3c0fb863e8b8739ac24a8e6c8b7b156c2ab854714b62214205452f835a16742974161921e29620a9ca5f0ce2169a0a5c05f0296054c0b045b790221a6c07a4169912212ca0b0c16902c116ce33a8003061516c62a080aa8b4713240b7459f8696010a2cbc55b0a8a088a2c7c2c30ab114c61a5861e80e313ac0f740378432012409e80370a6201c22c0c451071515fe18185da8ae724bc470434d860e0d341d7456f94c2151421a80468a7f08fc29f44b3942212cc57b867c822b374c08a456584a215565318dfe8a7f14a433e45358b2a0d0423a452f8e221e12296ca610a5e14ca290c43506430be42ec83208a1f294c3c386828a1b297c1a285a689bf297c22284de8a0b0024529447587060ab2093c12702ae11d2109c2d500aa084a216c5670859140627585bc85172944244828b05f113e6317843684c7098c4344247857a20b20c0ca53030208541324245848a091c33840918aae024227bc7cf14aa0b7402a839c89e7231453042c38586287452e44e784e2200c52b43c58a8e0f1453043cf879e321c1be88c918c2317c5568c8889c3297452b8a1f0add100e5288943080510b62168a6083fb07f452a409d802a0272081c10314a9127e0d7849e802715cc00943118622297a0cdc19b14b10c3e1878a5485230a4452a4285850a297a055c95d0155134e1428a5e899b13cc52a44b5868212d2260c44d153d0b161ff82c48977298433f8b0f0be910fe4f48a6082b30e240ac4147868e051a157c2af14a504b616e812c841710fc10544b9883e1e821a1c3430e7112de1a2884a86170c2c6f944b391d62982258c59514bd12be00e801901e912a6011801f01e912863a687df0f9511f652b85f702e10bfe23e82ff03e1127621c8dfd1bfe19646e586d0890717d422085a68903256c475445f864e19d2216c7d3119e2c4c33e441387e2296431e440b951a29821f7c3470b4d0e363c38a9086ff296c04983b1076a02dc09380be86f3155c181838c86ef29743528aa709310d6621d87a286a70f1c4864321860e11fa18fc1850aae246c4e3431b88660be42ec830709010c2e6fa82cd0f7d0bfe0f5883e857729641a0891285570134268429594a61b842f0428f8832015446e428d8866128429f409181220982131cad110c908c61818478827f04fc52e41fd88a6083c02685e8807b083c01e839c82ff1f3457a87c882e30a5452b416394c222441118b13114105660448080828f0b641ad413f862e13d208fc091146104566f6871f04061c9c39782530dee18347428e7501321dd406fca651c05035e33885b081670c6c12e80bb01620822057c8ed11e229b2055c81b02b1025e310881d136100460088a548107297405982f880e713344aa405194ae172417c85bf015a0a3a009c13f142d00460398a530022296c0048a58802322440398a530b2a0044182805111221654333841f00e6294c4818011002a004c29085050a4602240ca80810106295c4438a5900aa296428b8aa9122a1922028ca510ce6192a008c89100e6294c29085050a4616540088097015601440108019002e199c48180d7083e0cd44a2894914b201541bd8635073a20d437a830f14ae0664051806f0c0629743ab839f0d9a25043be83b5065e03cc536864907fa0d6c1958777063e0ddc1bc832081570c5452889010fca192c49a89270bde047c33389030d6e1d841a3841f0d4629640bf80550c69014604a808f120100460398a5302e2058c448807314a6148428285230b2a2b1c008805113b60bfc06f80ab0b2a141429080731122058c008805113b6294c17f8a590ce201541b38903028e145c0fe80ae815729444808927023e240c1a380ab14b2045423685ba83fb0c0c19440df812a024c48040118022037a090c0950126240206fc505030e01cc52986ed0a46240c0b188910b2a048417f80ab94b219c40bf401182c622440398a530a42141429185950b1a164456380ab13b6004404a8093120100460fe801101bd07f617a804f05fe061c52c867108be07f45288901023e240c0bf41fd815e240a0e9ca5d05f217642054171801229620b1c5951122107c33341219122143c29185950eae295c0b18a5905aa19c402a81d30a2d02ae0558051112201cc52985210a0a143c29185950b1a16445638a590ce2015406f81210eae295c0b182d503a6145a090ca5900e6294c028818711221414291859505fe07f42ca807314a6224417f80ab00a21484282890314b2002408a83070462296402a839d0332081c0b882f90a2e04840224231828e0c720fec903063a05fe52c80550a2e180c0a341718146027c52b85c5061e1dac366411594b20ecc0bf831c81bf29640048671030e0bd4181847708f20ecc1d8833509ca05c449b815b14d6120c169817f063902be0ca82f5009e2aa2055c07314a60254049890080f337fc128405183fa294404980790b2a01cc529874d0a46141402881fd14a208c40578a55112214842c68591158e1f2c06b80df060e0c0c1318303060e22442ca8667083e29543a6807314a6240c17f85210a0a1334055817f0ef902ae333841f0e9a1e2c52a890305fe15e43c38a59028e01540518aa90a2e0e74186828d032a027c055811513d5098e131891f068e1a52131c8910b2a199c20f807314a6))))) (q (q (q (ReplayFast.packedGroup 6 0x49e0938a5a826f027c09d8136806b0bd401a482994ae3314138862c904f16544f347b390e21eca412c2710c11208e666881f84e2262a40eccaf0fb1206623b82508217294409d810a8bc3110421985e0902f25c427d43d181260f421d3c7dd074d060652984eb030113e63ef84f887c70d1c20f83e312390f5e1a3893707ae247a407c6e1195e0ce2404ca59068205820fac2bd030a13ac0fa47d58faa296a0f7c4ed03dd05ce007873302e520166c1861c88f713ac23d447788ee15521b7c34706822482063c0c706dd1fce34988f3130905c652b89e502e107ae52984eb03d51b26364830d0d991f8e2ca87e28ecb258c52c473f8fe61c5a30bca550c2e086416e88290e7d1afe5388a2c85330a6435f411f8536047a043c765010d200e2db8a2c8ffb1ecc3f9cd8d1b291fc620c88aa8b33028402a8489018216623f6c93511dd1f9e364830d08091f8e52f8349054903be3b080ee8577296400b80150ffa0aea020c6e700820be20f6c4410509010602081ec8f9308fc16e87c8880f101c4af8c7507a512c64ad84b114c11f8620c8a5914aa0a3c0b047d99062262c3c887d784e21eda3eac3f70dc91f4e51a87e906611f4621588588a9b153425947c5945a1fa430d44978aae24f2223c4470632125a3dfc59d0ec5091653082450add0dc62428720853b0a741b885c886db28e435c429d853a0db23acc72d0eb117e652c86710bf20bd2390c567047a1c820d4c78703511ede6618a2c8f6b295c66282710e47333454443318662257c63a8a708927124c52d46078c1628bc3918c5e89272094504860709251ace38086b28f4f1bec39687030eb21e9a1f4c7a107d11ece6d889768f3336c44c947179b621c5a352c7d50d491e4e3ea8d9a8adb15b435243ed99ca0fb23c8cce5142d0f3e1e78cba80170f3c005437d86fa32ea396c37d19791bee1be800a8c2b21f430a461b90fa186a305c87d1971101e203860a8db3101c37d43318662182a2f5c5eb14c1168e2d18a60869b0d3452d40d781ae297a04ec019013917fe3968a5e85070a0c52f45dd8db229522e2c84f14bd12062408a608a43148453044df89be297a2cfc2bf0bfd133e50284ce8a5f06bc297416982d229822a8c7dd0aa1033606685dc8a6714cc53043df92960f7a067c0cf0b3d14fe220853e8747003c2e2435199de101c37d837d06a21e4c1d18a390f221e623d4c541049902ae429888f01551e4663a8a5517da050c4e5478399de31d41e78a5719861e0c54283a306a21e423a2c8990e891ace38186b28f4f28e41d146b38d660e8a3c8c79114711e8e52b8cc504e21c123d0c3310df51e6665e8cb908351e5652b8cc504e219fa370ca571986196c33f449f8e8206cc38786e1093d1e4e0058cbd0e051e4665e8cd110111e36244810c8f0b0f3c657800b19761c0a3c1ccc314ae002c38287030cb632bc65d45d58baa294a3c0ca5d086612923bcc78709a6294a3b8c50d11611d962ad8547087d16861a08a5e84ff168413f4763926a187a2eec3850bb91a163428a52824f0c1c09383b28ebf08f454746a38d462962282c7a30a091cee049854b0e7512ae16d841d09551cee120893884ff29ec13f47398e0e16ca1dcc015001a280c043424f94a605ec1dc824f04c91cde06385be8e6b0b4c16d84bc85ff051417f44778da623ea0a2c14508ed062616e878a82ef05dc0c484510d591cb627586628aab372c36985548a4f079429341f994a217bc0fc4723901a295201fc03f00be162a023ca610a8e10d411e80468e43152c29cc5330022111429c464593c23634322470d93621c26257896b14411bfe52a80550d1514a6291852907dd1b6e52e831909e91a260048a548bab175434446d980aa1342362c023003e006c1cc46c1899229822f3ca53036206b44da85e70a1d0a7e3d4829f14ad0e46530887f07211ae63528d790ad904e609e804b02710da61b4829c8d6f11042d342bb94b21064337411794b20aec1a0841900aa045c2c141d783ae084a359c33914711aae2ca89228a6714cc5638506841f083c52a445f88be0c2a057c0af1be5129652e8317094a0dda226c44d0f011a963868d8d1b311a8e02a835a87a7101c1e9469b832e0e7234bc23f0f9d0ede52d808f077e0ff41db468b94aa065c483468798fa28d2341ccef147114864ad816e823b01ec244811d075d14260108023003a151429040e594d614244d280e514b905d604a81748cff3344673467b8cc228822dbc96b0b6d12362208199091a1b02107c18b042a083a259c4b314c119be52c831912a117962f28a528cd7275c6e9465f94be0d042d3425994ae1fe432b82588ca7295402a864d94aa064c1ce463b94a617bc34343df91262ada189c3df14c10c0618083128c7324d444886488c67087439a8a528b630bdc2ce85b08c6337cc1e08df48c5329646c689630e25189e530875f02dd187e4908b0d123d177e220816f0bbd02be0578df48c3301244db45ff8fba1bfc4b645fb8252249a29dc53b126a296c4c888ee8beb089453540b58c5e1ae2056c0b5015a083a08aceb502290aae52a8219055517c6529870f052917ae26484b28bd318bc44e45e58bde1a0a2f1cddf0cb2379c7008dfd02831dd412884550281137e00884de8bc305bc52e45df886629722eacaf10d0d137622084dc8b9b295402782908b97) (q (ReplayFast.packedGroup 6 0x16bc32b86fd058e372c4198ddf0d92374c519832301e6286412c414194ae058c0698a591af236047468a5d0d8a36346618c75101a38243ff84490a86050432c871b1bbe37ac2f18dd50d26209c18d41418a8635e47468a5d1b96374c6f680df0e3e05042aa8693104e0c6a0f4ca5b1b92124c2d7800917b22fb463083950db21ffc009860b0e5a360c224841b0e461ff46e9856d1bda162438f85e31d6e004435d41e194ba034c52b874102c6042c09181e11d6e004403841e194b200246e5878314ae058c0698d7919de2f6436c880d0f5a1cb43708a390ada16243ee8e8d14ba1b140a1874117da1f4c31188331b0202146e981e1055626fa0f0c30b0bcd048e3a086df07aa1e92085c7f90f1502166c68d95096e28cc1cc844d057a1214042833f0cde260c0f481e10216048c2ee431b896e11342428445050a0c6c19f80848bcf1c6c7048ded01be05046fe8ddf1bcd161e3a087ab0f0e2a4217bc41f0355034e52c858714a61f7437685e705ee295c16a8a5f14b2002452d805502b20dec33880d30e1e1ea42a08667083e20d404f816081a7294c3ee86ed0bce034c055898d0f95161e53081630776295c52e86fe85ef294c3ee86ed0bce034c52c85a900aa1ea42a08667083e0bdc16a879c85ef294c3ee86ed0bce034c2d480ab05ee263432a851d14b2015450d876f0fcd112e10684d103320b7440a40d394a6297c52c800914b6112c52987dd14ae1d043e78c5f1192294c3ee86ed0bce21bc38787a917da0cc439686e114be034c6778a390f06004475b858d0b22150452c8a5700aa1d046618c750012372c52d8e8d136a133c70482dd0fea1fec18684d10cce1ee4057841f128a20d46c686b9014616243cf88730b0e034431d8bd90e961ffc41c84490e36374c6f680df028229cc2aa479f94ae283c3cf40d390de21d45298a5d054a297c52c833f0fba1bb42f3870f0a82295c3a080090986035c434830501a521d652b874114a61f743e740d3942a034a437ca5314ae1f74468486d80aa0d14398444b94ba173422547b994a617b43dc486b8ffe1122434ca6114be2974222850d14b6298452f8a5d088a130434e41b798be294c0db896b0ffe1a4a225c37b02b2112a3c7ca530bda1e3a3ffc14317da33bc310444b94ba112c36d82f4873306e41cc417f8ffe05fa432c3c7054121860db845e90bb13ac1ac834114c213743a689fb0975216e27585bb0ec51c8e52b8cc30cb61c8a2c7c4a91459020e52e84fb0b1e020a3d1cbed18ea29c2005c00b0f4505ce228817290b32f6411a484f82862fb411a87c490971d044254803900626c2425c7f90f1521265f68c7514e10b1627782c4858f1d043fc82c68c5b330c31645e982f619c227cc2dd03910dce36c8c7d06e610342f484f8908b165431e461d902225ac30e4841928e24ac49046cb98061b2c6004399904e0e6241fc1b70d25070e66d829f19b106e601180210ec906de0db81b912a507060e081c312a5209e00c801b0ec9208e52f84330bfd1f866bc8d8086e70dcc203461d92c203d22a1cd79149e18743cc43b594b624342a186e7011e0f1c1da44cf9266133a364cde71bd6037c38f81411bfa29fc18540f394ae368c43980f3141e1b223e9ca2f18ea10323cec2811069193e52b87410c9e1e743f3436b94661914437836b0b6e18823d6c6d9146a31d463e474b97b2101c52881430c1633bc31142ad86820ab235fca5318be204435f47438b2a17f43e746bb861210ec1f746af83be096a356c6451ba5194e63e87d28c73295c50d874283af06440eb86ac8bfb1d3453045f1998a208c52b45e98c161fa4517454d8f421d642a6880d18be182c3da45a5880e05645eb43bb8e9a0eea1f9c3f305f1153651787b4862729842228595062500c652f8a590a9a002452980310e9a29843a587490f7e0d661a0859506b11536018874114b6297c3a68a6114ae1d2c3a488270f7d13e6666881e826f031409b449f94c2132424f854c85cf055c23f40b59b9629ba018c03114c2297c05a86af05ce165456387630cce2a2c1a3885311261de2173ca5914be0b9c1a084d685cf296405a86af006229842e289350bd2297c1b787bf133617c205aca5f0062298405a82e70b2a1d8c1a382f085cf02d401885c514c102f60ca80bc816b297c0188a6105ba015c52980b505ce296452f834109ad0b9e52c8a5f14a6002452d803114c20b7402b843b0a1a0b9c52b86df07aa1f7c3e544f1868e1d8a05ac7df0b2a1d8c54587ab126a214c38785410f0e02d433387ad083e29e21eac70f0f7d0b9e530843b0cd222c20e4ca5906821f82018ca5914be0b7402b80310ff220fc0e487450c720c740b088dd09ae0044173870f0f0e1efc35d80010ca62972173ca530bc20a12018ca5914be0b7402b8a571082072431c869b14ba135c00880310ae2168a018c05705ba296452f88410d36297418680310c7207242fe831d02c20f54278809f13a60b644e1883509f2169426482e68ca7194c33648418fbe1f2a41fc7df0f950cae54b8082815f17d419580ae907b011c4074839948e1eca419cd810ff917d66f98df508be0f241e085f4904728bc411482d945e20c2415ccb70e451ac63588bec8ffb1e4c3fe40b58bde02d41c646bb94c215343a284c885e3297c21d828485cf1aec17382f113790e965158e8d0749) (ReplayFast.packedGroup 6 0x89c2ea408594ae1d0404282dd0f1502166e58a5714b2138c20f878317da1e840a1848302462f640a0872d18ea08d4303841b0e461ae42c48d8d14c2297c25d8839010a286c02a864f129225145868741198601c470487dd106a177405183330fce377c1cf8e8d12a635e46c08d951466374c0db859b04fa17b439e89b912661a04324876b05e217520dbca610876372c52d8e59076e379c2498203077639ac3ba809905ce094c170860d1d0a0f4472f825700f219d42d986d10a0206da271c48314ae1d043ee86671126223c3c387ca817b008400f8019017a054a196c3d1105e1834170832d04a512c6258802309f5126e3d0872d0fa6106a1b5c7e90d0d035e1708252810b297404286ff14b1021663a8e8d00e229742ba8e6d17da1e840a184831c12372c72c8a571af2377c04282cd02461e0c6778bd9028208d4303872d08361c8c311856d1066162424d408594b629840428a5f14b2297426080d6800717d400183aa810b29840388a5f14b235e46618bed0f42295c32d839918ea3a3452e85751cda050c2418e091b96296c72c8cef084a048c5ec8141046a181c396883d0e46188c2b688331b0216246c68d951bbe124c6e9808518be0daa267c33f108d035e1c3838914ba10ec242819501ae19c42858043065512ee677862289270edc6f382030776124a258c2f9040d087e10f84bc82830cc43f4814089371c6410187c109271c9c3ba8a0c80f729742ec835d0932063417c807b11ed120e52d8a610706297c2ca82ad14b111de52d808f079615da225ce8508960fea23aca5f0cfa2112233c0991419112e30682e0865b0cb4223c72b013215d4735444584ae183472f882e8873397c1e843ab9be637d418583c907820eaa1dac3b71bce080c1da842b8e4e1dd41b289b304a63a141f7c60d06350fa636b8e8287ab10ac394409981321ca21e8c0991ced0eee6f68e02876f37ac38e43b59bd6380a1ccc6fb0e090e563808704870b1bec38143698e021c0a1b2ceb50e5d0d4e75a86f886373ad437b42e79d6e1cba172ceb70df10b8675b86f6858b2474172891e8083010452942a188a6112a14ec69d14c109a63f18a5e83d300840f4425988761782128c69b14a908761e88a5a84370da414e409d801a027210bc58d058908562238a5c82ef09040bb42138c2a0846203860a83b7076c24d40138c3a004a107ca570b660c2c3cd861683d3006415e8185011a08f42a3826883c30af40c28a030ba5075e17388f680e301c452f414187d228d2074c5890e35020602682e080e301c40a080810b2a29843a689fb097612c452c86ff14b902060eb808103c201c41a08a58810301c40f4853102820b54062820f089e11442c085d7014202041088a59083201540748a7484230d0452c420f8b4e01c41a08a5883d3075c529800914b10786530887f0e9a282424141d780e2296c0eb8a5d03c20eec53041e187060ab452c41d794b601c40a081d7070a07842e6888083c301c432f8a5883b70b0c54e837683af296c03882ad14b100de16a8036828301c452b81410b2a058a0a0c14100e22964004885d14a505565308a150721050652b807114b629641a0847502c504fe32a87868203110c33884d281bf29740cb8213042a0b5402a84b7088a13d409f86db0b9e1664399809f07ea20d40eb83551305034e297838c80e3297c03880d303c2034c03882d501be0eec0558a6102b229640a7820f096e0dec2ee867107ea175c242821b042e0c0417c8489011e027c0f4885507de16ec4c685910b1a04043ef836508ce05041a982a08203076c0ef808f02020554432884c83d31d8c30f892f126e040427185910b1a05041da41e194b624bc52c86ff14ba0c9430f834705e1050620a83b701ce1a8a080c1df03b60402079c7ab0719037e0388a5d0dfe2962038ca5f01a6296402a8a5700e2286c327874101e6254c1dd8eb71b1a050c6618c75101a38247468d7919de1e0c0f08a5702c6034c06f8763068e0bc206fcd8d01a6296402a8a5700e2286c327874101e6254c3c1871319de05047358d791d1a0eec75b8143198631d44068e0917b21b643d6872d0dc228e44ca8a7d03d219642d7800917da318431080131b0611242a186930e3637546f680df0eea128c3e882511bfa377c6f341e994b2015452b807114361d040f486570ff21f9c3b387ce83d3034c52c805514ae01c450d864f0e8203cc4a98d8d1af233bc5ec86d9101a1eb439686e1147226546e58a6f0f061c4c53e81411cd63a341dd8eb70156050c6618c751c122fb43e986230fc236545198dd31bda037c38f877509461f4412885550d261ffc63085870a3a19543b787e683c31c4c52d8dc9092619642d780090b122f645f68c61072a1b643e9862100261cb420d872308921a4c4198dd30da611dc38d8ded1c06094421c842b0946219c2188ddf0da1050652b816301a62964222885b01a6296452b816313020d1c362861f012624dc108831a81e7295c3548639043a0b742ee407194ae058c0698a591af23a340a18cc318ea20347048cef0f0607a452b816301a629740798eb7002201c2079ca5702c6034c52c8a5d088a03cc42d8bd881e7363452b80d314b235e467781e118c223241ca872d0dc228e44ca87830ada3a3452e86c500aa1d0463a880d099e38241e98a2f0c46360439f8d950282))) (q (ReplayFast.packedGroup 6 0x203472c861f073e24dc4958933007a03040ca806f02f6147c4218ddf0efe2524735827d092631d44358dd280ef297c52c80710016294c53084eb096e01cc142833f0302122452d854500aa00ec52b8a1b05f21b9c1278a69032a0d3c09a80a3054101ce52d854514a60084032824f090901be52d808f14a613ac02a80770aee0c0c03783c7077e0fd40bd8265121a107416d883480cb296c18381d68077297401d843314bd00ee01d894b00e229740058a5314b6296452f84eb0a0216ec33186950c6e0cd419f8345112a298430f82450a1224dc52b82c703e6023c2bb807d03c100ee52e803b0866297a01dc00b14a600ec0fa8a5e8077296402a800b14a6296c0388a5d00761d344488a5f09d614042dd80830cc61a5442d84df123a0cfc20f8073032a064c27b830f00c901ce09d802109d6015414588dd02660ffc1fe82d305b6026c2f4828c80cb00ec3a688910ee619e201ec01f0b8d00ee038800b14a6298452c8a5f09d6377c63088c917da0cc439681430b760d643b18bd90422106c704880d1b963964677835114721ae42c48e8d01be363446483310e5a2f64108841b147229742ba8e6d0c4620e42498dd30422188c6618a57089231d4310400b80161d3401d825914bd00ee01d800b1122093452f8a5900761f74005874d007a28444a5889114b60fdc2d086370c7a11d42a987ab0f1600441f283eb0b26132452b82dd0816227404984cb112e0c1c2d6877b08ee0f041e482f9043e07f201eca5d007a10cc52f403d94ba2964005874d1122296c01e85970ab2295c16183db05aa09440e7835708b21a5201ec03b0fba002c3a68a5d14b201c44a5889114b618dc19a83f7067a18f42a9878b07d6295c16e8197094a094401e805300ca116c0ed80a308f9019603b85d905f202b423c403b8016297c52c803b05aa015418e84cd106a027c050807a8077002c01d8a5718ea330c4488a5b00e21d3434c8a1114b2015452f8259065e050c5f68dcb1cb233bc3d5878312061e2c18e839f0c9e081c746830d0ff620d46bc80a306661f9c4a089530b66040400885c50b4e18f403980550dea20d43a6825902a6030403280f3155101ce62f83471c12048c1628e6b06621e8c5ec8d8d01a209f451784bb0c42126c38986930e4620cc6c08a4f0b1201ca080c5eb08161db428e40bd899a01ee338816080e71c6c6e9820313b21b4c39387750d1d00ee52c803b00aa2974345403b8016295c0388a5d0aea39b452f8bed0f42050c6e58e5919de31d43c1803b00e60b3403d83eb002238240918bd9028208d43038e8d0e5a106c39186230d4a16246bc88330e36080c393836504a60c6c3068e8513661dd46ef87c080f701cc0058a5d14be29643a687dd00f60b743e7407b80aa1d3412c86f5017a00540a940738076002c52b878318ea33bc4488a5b00e2165c50a8cc314ba15d47368a5900aa297c3a6825917da1e840a18dcb1cb235e403983eb002238240918bd9028208d43038e8d0e5a106c39186230ada20cc6c085890c9e18746ef83b51ba6275c3108c5f07ba07d4190407380161d343ee807305ba1f3a039cdcb0016295c3c18a5f14ba296c0388a591af233bc5f687a118ea015450a81430076193c30e86870e5a1b8451c856d0b1207bc66185751cda1d3412c8e590dea134403d82ab00b2317c4368849090a121c5178ddf1c12048c3118bd910663604746807280f7295c52e8055073a06641038a151122165c3a687dd05f222ec1908005030e1ee43de82cb02a61b3c3f3806707c604b2039c6210cd60ed201dc00b14ba297c52c874d04b2296c267803b0276240c02a86f5032a068a01dc00b14ae01ec481800b0e9a297c0388a5b04b2297452c84cf1122165c02a86f5032a01cc01d81a280e701541038a5d073a296c19582f90962123c47b814900e501ee005807b120503ce47b831702920d72069c3bf14d501ee52b800b14be296452d874d04b2297426788910b2e015437a819501a6107c09888dd027a01ec18b8aa881a7297c52c8a5b055a002c4488666815f377c1da40858e362764211842a80af0fbc129400b8016252c52f84831c1201c452d8a610fba372c72c8085020204ac42585910b1a199c6778cc5112a224c4478c7501e60e343c380d3047e1d2442a89af066e1f340bf8d8d00ae1ac42b785cb10822f643fb869f0f42377c735893304fa300c206814106e61e9c2a688390d4a16241db82030e4e114c05787c10eea26cc74282e504a60b84746860c8257021452f800b0906296c3778895049904064a58a5d0cce2254449888f0ade08fc079408594ae212c005ca5900aa29842418a5b0a8a02140ac82d50016023c04f807f106a030c20f8667112a224c44787871522215430f86690f8e2442005c2f700e2296c530854514be296402a808505aa10ec29b800b04ea0e741438532801733bc2c6859102b2377c5f687a1090638246e58e5918ea0a4433482070bba0e740058e6b0ce2080474681010d2a317c6bc84e50662212421280030eb228e42b685890e32080c0db830101ea0be409585f1044a20cc3e0877513661cac173825305c2183474282e9082a0d7a17bca6114b60e1c44a8a5f14b202140ac82d500aa120c33482070ce2065417b8666836f19c452d819505ea21b4022803905f20c1c47b815707860ef423c84bd030e) (q (ReplayFast.packedGroup 6 0x3a347048e6b1cb2261430e8a6f1bbe00ec6e98a331b2a36043ec8c7507a501061988cb717ae2944666898b0f22070c0684007822a29540038a5705aa296402a8a5f0416010420c85ff0682045c21e866d0115010608a8a5f09d6296452a8185018235e40038a5705aa015452e8bd714a2382449a831d027633bc020888501b2071c205835f08d6015c0bd8a071b921b9c2e488b703a2019a045c28f007e0fca033c9d3086d010652b8a5f041613ac0c282d514b2015452d8dcb0aae15fc02b83450ce217dc13c80a10116019c0488299025e049c020405794b233146578bed18c20cc465b8ccd1b1a1b641be87950f6a26540918a5704e2262c6c08d9502aa1c2c2b6811b14be13ac746880d05aa01541af846b140e0fcc1668237084e1f14414819b1ba6015a09dca550012240452d8095063e07742684115800e295452b811514aa296452f82d502fe072208aca5914a629443f282d500aa0c7417789d30ec60d1c28b40c194a2296452f8011012f135c31e84f0800f030452f84eb035a064452a8a590eae061452e8a1300aa39ac528831d035e0b7416a89030f9e1e246778c61027607ac63a8007078a01a2003cbd70db232bc0aa8d79084a0df45f68331067228e42b68d8d132a29544068cb707a61f6408d8cc3012e360c7468a5f1cb21b9c3758117000e382408a41af94b204d40e48a5e826b297c12c885a80d31f0c0348134835b05a4060408582320d7202bce590e36080c7358a5d010a015c41f861080db180c38a812e80d301b4034825c832329640608a5f14a205fc0c8844110b50646060875702d22974509897282ff0fc431e417b8276238a0b4ca5f00221712060c0c114ba297c094ca5314a21f94468871114aa1d5c52c80550f160c343ae8673063a26fc00485ef142624d428182ef025207e433e86490ac6102c22089650b061a8c0b0820103aa0b644e986cd11b20ac413582ed0f5e174413b87b110be06f42a483cc818303040088a5e8183294c52c8a510fca19cc46887110c7a030426b407194c2396452f8e8d0b2a01c4704898882ab0df41c2403d9cd6297472c8839007904ee15f87e503e1015e72c89d90da61dd412b89b31cbe1cac4178056822b330c52b8bd707a6372c6c68bed195e1f6404b8a470f66112408a40079af22fb404b89d70a86382432c8d8d010a37545f68006807f012c01f835e826f06bc0d6864a826722fc04a88b5076504b611f823d1275001e04b8caf17ae2944349800703820c9c3838a42825726140df8612824b36344ca4007995e1a4c0dc88270eca2704003412394de1ecc0dc88271382262a003c237000d046e431873e812f32bc5eb83d3145a025c528410195121f5c1f6409b8d9619ea048c29b0121025e04b81bd013503ce219855707a6103462f82370cc213ac40b40df8cc21b2c22f40d18c26186a061c5750a3103061a385fa815b070c39c409b995e26c433d827e811f2984448874681132fb40a1821280ef317c5388a59089201dc2c789b080af0d9402b408386d6101a03fc6870c1101f644888950add01ee11684fc806f0b9c12b803680f30ef41e18a6a80ef112451989b10d7e0c8a001c30b0452000a039cd79149e374c6f383bb0eea115439382e707f60b843068e85147e095c03c8df5059a1fcc3684037947e112a005c00b10f6297c01b894b14b212d40398a5f001629640048a53006e252c43d84b505e101ce2108441062100de52f800b10f62964004805514a600dc52f800b14b20024529887b05e2036201bca6108420eb40aa83910882297452b82c307b60a1401b82d50f02074c1aa885080e33964196406f9cb22974736857508cd019606287f08017002c52f8259087617f201ecdd30077124c73e8e7f098e01f2005c00b14a6296401e803b14be13ac2dd807303d2297c0058a5314b2296c03884eb0b76060401d894b007a15140378065029e0be2039ca610cc61c9201dc03d0016294c52d807114b200ec02a8a5f09d6060425b85bb00e60b5402a809f106a0c74530844300f501ce03f807314c205a4448874d03da198c42d869907c6093c245807680ff29640058a5314be060401e859905aa01542e781910ce20a1203dc54505aa0154047807f00f501f61db82031bce0eec3ba89b30e56124c1738e7f04a626b417085b3088901ee09b80c3032a187c2428303122100f60058a5314ae00f452c865700aa297c01d8a1b054208640388741127606641ce818109d6252c52d84b7024a292c142866306de0cd449b8a6100e60a2a037c383108500f6661800b18c2232452b865b073200ec50d874114a601c452c880d1b9639645f6814306621cb4370803d1122297c27581810b76083c74685b90cc6216c6bc80111c122f64385840b042227dc4f887230d7236342c4899500de18ac4d38a6f0e36080c67786230fc231d46ca862114661a4c6e986d313b229dc12b80991cbe0d941e8882f00ad01de19f8a5b0ce2065404486dd09120474183835d023611fa037ca570e8224741cf84ac807b002c63088c917da0cc439686e114b2050c5298dcb14c2297c27583590b761d8c5ec82110e4612ec74682850b7235e419f883300ee00646e5800b18c223245f683310e5a1b840a18a6100e2294c1ac8a5b0ec62f6410887231986295c32d8399085212ec35285891c12085c2a287410076) (ReplayFast.packedGroup 6 0x297c01f893500ee296c01b854b0a5a225452c82a50c9100de52c8a5314be01cc01f803714b60dec52f843b0ee100de52f803f14a62954677800914a629446bc8c5f17ae31d41e98caf080e32dc6618ccd0136360436c837d067228e47048a5b1b9620cc0338dcb1af22f5c36c8caf02aa0df462f840706721c2c020856d0b122fb46c68cc3000e29742e08e6b1d1a294401d8dd3006e37cc06f80571bbe01ba03bca530d122962039c00914a901be1db8072806f29742e08e6b1d1a276401b8ddf1bcd00de3ba871b08aa1c9c01b406398be294c6bc89f50d2612a4408832280af32bc62f8cc30c36295c529870d0d6900fe52f803f0876004452c83410b4d00fe0088a510ec60d1c26b40338606280a003ca59000e00fc5308033086a294452f882310b500ce0198a5514b2294c0048a5e807736346bc803b1b0236545f68caf17ae066c02b82370c3500fe52a800714a200cc0318a59104600fa031ca5914a6002452f4057995e2f5c2038cb7199a35e452c8a5100ae28cc30d81c1025500fe4428927068e297c2198310806729640198a55007e001c0798a5a807f001c0198a51007e294c0938a58807f294452a8a59000e296c0198a6100de297c06889350ec6046c429823f0226136416e8893045d00ce003806300ee294452a800700de018c52c804d14be10cc3f2865f0066297c52c8341009a064c106841900c2160a019c03f110e00cc52b82510ea21d8404540779046294a01fca5f0022018c0378a55000e208c52c804d0682296c19e8a51083219b42c1803f00be295c09882dd015d018e0378335000e297c2198a5114aa296403b8a5914a20c7402680190fca240c17786f5029a18640d180630ce2058203bc85b14a501be0378a5b000e296452a8a5100ee04840978129024d04be5288a5514b2001c5308a5314be03440798027008e295c08580970ea606c43d4412194aa29640038a5b00de01dc53084350aae205c27681210466297a094c0f314b5049e530843510b6297a090c0f314a2294c2f789350512025c52b8047112a0932079ca6114be165406840978afa06a203bc077000e208c0378a53000e29644438a570dfd01de19a806f80ee01bc52a800714a2208c04b82dd05aa02bc52b409780ee025a057ca6114a61f943ab87ce812f296452f817f039101de5288a5500de298452c8007012e294c481800714be10cc52c8a5114aa015437a885b17ae1b6465781551af2296c0378a6119de10947468a5f14a224d42bc8a59063a382452a805517da372c00385751b1a39645298c5f080e31d43458cb701e6295c6618041199a026c0d481290d7226540918d81060a39b42c480af1b2a19c46e9846b138201da04bca5f0866216a037ca5f14aa001c52d809714b210d46e58bd70db232bc1be8a5101a21654677885b14a6317c20383390d6628e435c858914aa29640038a5b012e03446778bd70db232bc1be8407067228e452887e50b2a24d47048e8d1b96363472c8763068e214c6ef811b047e08f427b84d919860634449803b0616248c41c8719083e1f0410186a30eea1254037411b8b2a29643b18347126a16442c68557022a295c2b3807d032e0b54149892304361b0a08ac5950ec6214c1a387e5126a29640d485b511261f3c27b892305ba107c0b086a3004e123c29c40d1898210d428680d0812f29645288011012d034621a829d090a133a050ccaf18be101c65b8a530426109c04dc98b114e32bc3ec898b0123139c30e403d904e2182003c09b14c202446bc800714b229545eb86d9195e05541be8a5114be16545638cef084a377c3b1824d10b6252c429889318ea294c0d480830bde14ac3ca8cb70079026e52c809b0122297c0088a5d01420d040f68a510182001a04dca51013622f400340a194be026c52c868914a5026e0508a51000e026c52e8a5914be05a41a081ed018328444b986270ec2022a050c335000d026e0488a51000e297452c8a5514a6297c5088335110e295c3398a5b0aae0f64090808b129622441f583e507620c141ef89290606069c02981468123001c048809b14c208f452b87f90226294c2e2409b800e296419a863c8123001c52c8a510122019c52d863d0b5d0246003833514b218f2045c94b1122067a033ca6114be161421d853b068e169a02bcd8d0f22204c0cd4041995e2fb41988cb71986333452b8bd70db20df419c8a5115120fb404d861a807732bc5f68331196e33345eb804113161e4400289c10cc2186a003c00714c200ec02b859514bd015e52c863d0077296401d8ddf083e001c5308bed14aa2f5c36c8caf02aa0df45288d7914be10ec42d8a5318be24041988cb706721c2c01eca5914be298421d885b14a600246e587e51d1a24d47048d8d19de28e435c85890ec626bc49188530a82224c38784d9035207fc52b8cc50bca09c466688571316368c6c08a3d007900ee5288e09000e298452a8a5900aa2fb46c68bd70db232bc0aa837d1af2297c746843b10b6294c62f87e500120cc41778dcb06721c2c6778a390d7216243b183470eee11ac2d3858d0b220acc01d82370426262c6c08d951bbe00f40cd861b19860b544e9403b94b2294452f800714c2295421d885b14a61f940048dcb1af22f5c36c8caf02aa0df45f68c5f06620ce43858a5d19de28e435c85891b1a265465b893503f2)))) (q (q (ReplayFast.packedGroup 6 0x1f0408f8df31bea0b3440988f30c3a01fa0aac22105f105360dc81c10256200a0a0ca23025626c209dc0cf01e604bc40541379d0204bc1f440d79bce0eec3ba845504ae0f5451f80d6826b262c384812c82671dd4098c9b3019d04be0618e58825b20b440f87b70f2104ae0dc88271381047e3e0804b0cb2047a034c0690096379c24e4129900a1ab2093c5751cd6202a06bc0cf01be035a08fcdcb1445046e40580f28123377c04840778db200143968077147220cc3e0804b1be637d41668a2311e6187435a880480271b64002872d070a01dc3858a390ada1bc40478df31bea0b3441988f30025020e36c808314a9044e52a87a10ca503ce74386c681cb3a141a940df9d0a0b92067ce850d8d03067308e70817b360c3c940af9d1a0b9a04ece8d06c9026e74685f2812b29f41db40918e2e0eda047c589076d022e53e871880ef084420d406f8c8a1e62034ca331ba900de05e8a58800f00dc003403f8f8a295200bc01702e500ee010809c806f00143034031800a31d4206860714aa20c43f48212800b050452a400194b2297c0028001047e2944018803714a617bc01d85950a562a2c317870f0f7d00ee0188001156a135a01bc031000208f45288031006e16543b18853068e037c00240378b8a00c60028001047e29445308037126a22443ef85df14aa15e43e784a700620244529403786820014000823f14a21f7c2ef87cf05ba022c0bf81c8800f207440680a0800b001c000823f14be00dc52e852114b22ad4178803f1c1235e45eb86d9195e0df452a8c7501060ce40008007047e00dc52e85210d06297c52c8ab5196e08f46618ccd14ae0554385856d19de39ac7468a51126a294c62f80770fca24042d483d314b6372c04d85890ec614a442a852709ae146c2c685910d2e1aac085869505ba1b0c01d85dd045e05941d58ddf000900fe0008a5f000e08fc01b8a5d0a42296455a8a55047a295c50d824304822ac452889350b2a00fc14185a71336136c2888525089e175c277805300d2295411e8a571436090c120812d03321abc10640698832045c23484ab0cda29d412d80cf0b0607240ae81e303be079c16e82d300d208342178199091a097407281f70eb602541d0854f039900fe01b8a5d0002001c11f8521047a295c52f8a530826042c0578112806f2944000823f14b200dc120824304d204d45288001047e001c52a8a59006e09041218a5f156a09a47048caf17ae1b6463a8083196e08f46618ccd1af205541be83390e161a0c2b68cef14ae3a3449a8a5318be01dc3f2811507a6296c6e5809b0b120a9429186970b1a16440d4810b09ee0b744c1889300761774117866702ce0eac20f8ddf000a19bc2e185f8806f296400381630dfe295a002c833007e374c01b400194be00145308a51126a0004047806f14a224d4002808f01820002037c0070fbe1d3444885df01e6129c4bf806e8183298444881c70a41023e52c8a51000a29841a0808f0fbe1d342ef808b0b4e05fc0578742811f00140038163011d02be16e81c8811f001c1a08a55000200145308a57011e0c7416a88910236120452d81610ab6047a047ca57000e29540008a51000a298452987e505de0c7402a8a5505aa29844ad80c113a62022000ca51000a298452e81270e9a22442ef8a590dfe295c047800514a2298452c8a5d126a22440578a51000a29840938a5914ba1d342ef89351122192404586ff14ae0004529408f894e023a045ca610ae2022c0da87790941049e003800502c6296452b8a5d0dfd04860338438800329843a687ab0e8a28dc26c849f00022974261866d09f1046e5308a1112b627e443f843e822b26d440d860e81e7298409b85ea811f294c36f8a61112224d404786490c9613fc1028294815f26043244005800a2962039c53d0aba14e2002c005015e29443b1834710aa214c528893505e2294c3f785ef00e5037e52b8a510dbe1d043ef8ac70ef21f2a068c53d0abe14ca057ca5f0b2a18f2048ca51126a1f7c2f7852f00e70e34037ca510c5e1a4201bc7c11bce1dd422a8036800b001452c403784ae28fc39582e704a60b8430680c31d09001601b8a5f14a216540028ac710b5019e3698564809729941dd403f9bbe0eda01bc5c5000b00dc0038a5314a217bc52f852b126a01dc3f28a5b05de07e401f859514b21d8c42a83470a96294c4da85ef126a0a243f28005022a2952002ca570e42159c44a802712ae248c20f807301220bec13b800510420b4415b86bd05f2012c28a403f94be297400380370b2a01dc52d854b14a626d452885ef126a0a243f281f905de16442c6852b007e019c44a8027124e248c1a38855083e01cc3ad809105f609dc41082b70d7a17443bb8a5480cf14cc161800714a626d452885ef126a0a243f281f905de1d8c1a3885514b201bc5288a59000e294c4da85ef126a1f940fc82ef00ee296c04a88bf104204cc1d8816b02b6100c204840f08ca0b3c27082c9030e17543c78a5505f60b54033406f90be01bc0d981d903aa07943c5892314aa0b7420f80550d86058418685d104d61ea44e984048123294c374850f03b20e6c0b0407394b2294c3f289b50f1e29540ff805507f21e2a037ca530fca24d44da85ef0af62aea033c0550c66134201bca5f00ee00da020c8a7012100de01f803714be161452d403794a2) (q (ReplayFast.packedGroup 6 0x396421c8447024e02720f0c4d50972235a0efc6590fd503a641980e883bb377c04541c5830a0af448d81c482ff1b5444182a7150e0e3a097c2d504de20d2090c2bd12f625f443c8806814b294c411812f035e294c000800b1af232bc63088c906fa0e14677842503ba296c04982bd063e330c52f8433055e091c08d80a50cfe28e42b6817f046e155c4008625028a372c70485751cb220342538bd902f6262c09b81d9040609340008093057a0c7c6618bd902f6262c0c2855704ba39646578bed133a075409489d90eea026404e80cf149204820eec12f14a626041a38110825f00040058a530a8e1134060812e81e7296c0798a5e825f294c0c2800114be260401a80ed0bb5046e0fa8000816b204c5118de704ae128c51f81650e5604bc08d809c812b1dd425181308117022c04a86590169076e00f8e088263396452e8e6d0aea04c20eccdcb1bbe023a0ebca57198a20920a4c7bb029104ce62f8a53080e0f4c09940a599b2229c12580a483ab32bc4e085c90c59074e19185b30751074620f85410ccd0526677898a810b0524042411d86f6296c0ac86710a960d9c2358895083e199a075ca590912047407541cf94b20cfc33740a9873a18d4054825e839b286c2d541c99b960242098c727026106d60d38cc281cb1c9c072413182620272099c7bb02690396099809c81bf033c04e40af836a037c072409d836a02bc04e4107857e1a3408341c786820d1c48f406380c62962079c0f30001001e0038a548387151c2de8a60837f14d400041bd86721acc1b641b5836a094a0ddcc7514aa002c3c241b798ea29540058caf079d06d618d801105c1032600880c88327064c53041b3942a29820b4c01102d1059600881648123004404840d18022034206bc01101ad02be00880ae81bf004406f4071802201c20d8c011053903be0778a60808f004402341a3802214ca0bac17514c1068629f8a60833b00442794179912229820b9c1a314c1059e00888b082b715a4530414f838e29820a5c33514c1046618e8a6082230c2453040e79206298206cc67314c1032e0088506819305cc53040a58aae22ea008c01114bd01de16e87f90832031402a87da80db02dc540403b832a1e32011c41f0832248a008c00114aa00440118a5b10fe296406c843b0a09008e52a800b19de032452b80110eae050c6ef8a5900aa32bc50a8cc30a96008c29a8e091122029422882410e76294c62f8009021623246e58bed06fa0cc440787bb0d6628e46c686b9120631d4326863514e239ac2df81351072169c0478d79068e0f8c493881300da20d45ec814d0eca028c02b80770fce1a4c3ba829f00ce1b4422a85b30075029652c8011014a00542278152814b29640528a5314aa002c06083f4814f039c19440a594b2295404980c914ae008c2a5875700aa002408580a5068a0cfc2428195014e22441f140a7814e12240d140a594b2029418e40a795320ecc0a4811906b9029652a8a590192295c01180550a96024c29a889100121d5c08580cb002a04444818667106a1b0c337835b01ce0ecc1948643014a029c0d0819d0411032e52a8a590192295c011805508d612243ab810b032a068a05fc54708760e8c05f40c981962964064801f14a6002452a40cb81922964000853514b5032652c8001066a295402a82d501920c7441a809f0a2d03260648a5b14aa0e5c26681590ce10326008887f01b210ec2d340bf8002294c15e815a8137059c000403b947e10c401d4087847a2984448823f0a422974216819705aa08ec11c8a5914ba085408140459026053201dc72b0135007e00f8a548043032c022401f803e29841ac8a58803f007c52b875704b229641a08284803f007c11f8259047208ec1a48284803f000400582bd14b20d041a1808714ba05e418988910192006400f8021011a099c05f855b00760004005801900420af400f80bf0ab629740bc83430626065c1a083e707ca0f8435b883b138a06c201dc03b14b2297416b819702f200041a18341057a0bd44408215063215844e2837706c6137435b81e309de0fc41ec814a8193021c52e8a590192021c3c08a588193053c2e481bb05f100ee064883b07d60e2c35b8223138a00ea0a5c14b021906c610a82f4810f000452c83430682021c142414589d606140a28800810f0004220843b0cca298411d8a11112212cc043400597da050c00241af912229820a6ccaf029906b6179898a833700e42b9414d944605340ae418d94ae09c46628caf0f420df43ca818c83272954011c02314bd002e00580008047000402a8023003e0ad4481820683230afc3e7418d866220aa080ca5b06061f52020ccaf151201040804045869601120bdc4070f761a9c657817b07a5054652984eb02a105fe2ab823282f7002c63941379af220ca079ca5306f200d2060c547077102e605c873681370304079813701350556114815482e710ec279409194de288c0484127819e049c079416780162952048c0910096059a037ca2900dd05ae6c6883880df35e403741698f821dd44d980cf05c2094c06f8727040621c404841659066204c3e08a230eea379c12b8455147e0f540b2416784061dd439389b302cb02bc0b2409b81360e941294165819e0b84129415d9af204a2068c0d114c104b6538812c82b713ac0c282ff100101fe62f88c914a6) (ReplayFast.packedGroup 6 0x25b4031846d09ca13a41c48387090a225405b865d08762964338805300f624dc033815280f7014c52f843b0212151c00083af034a14342c8824d0cce107c361819502be280202ec0c9034616442c6805d0e221c3c2a08d7918be2324084809b195e0df41c28cef084a025c51c856d02da297c21d8dcb0022000472c8e09049a199c5f6841f02860cc452c8d8d054e01544ca812f14de295c66181d90f76080c63a8a71008a04d402588130eea049c40c802317b224d43b181c705461a8c22e84911cfa072202ec09b00220004049865d14be151c0d1816d019216342c8825f030e091c3e6868511a20b7452b8297053609b452c821b00f6026c00880010126197452f8547034605b4064859104be118c10e83b3109a055c03e805c80f7020400083fd109a12f403d408181020dfa03ec155009a0822037c84d0439019e44a809b004e1aac20f846b032a0aa2031c38908762964338869480af297c21d8a59005a042452a8a5f14b22ad411e8a57048208fc2a380010d2e042c37182dd0e221c3c02a836703a220d455485170d46029c0ca402d8482147c286848480232964008802d0482090c52f843b02a500ce0198dcb02d60762019ca5f00122962016c00119de042404d8caf057a317c464837d0022092466c823d198619fc51c8a5714a608fc08587a317da0cc43dd813518ea050c0168bd900ae02f41c284290d4a295452f8e591c1229646c68009145201bc6e5814d03b2018c025806704061dd4093402d80020af4529801114aa147c52f80e101fa03fc52c8ab5001201540168a5b00661b92008ca590021008e661809080230004084809b057a294c01180b500fa330c0a18bed01a602e46c68cef11a61c443878c750a82004416e81910b6a249c5ec809080230004084809b057a294c0088023016a295402a8a5f1c12034c0568a5b19de372c6c68d7918be025c51c899517da0cc4657807d19861eec091804b0eea3964464837d070a10942b681d90406164416082070bba000c0388ddf1bcd024602b8090816b042407a407d8212382406980ad14b6372c6c68d79000233bc04d82bd14a6317c00880971472265405a8a6f00961dd472c8a5f119232bc1be8385084a15b40ee82031bbe379c0ac807d0046000415e8a53111e224c3c388d280fb199c20f8a5500e2015416a82cd006d008e06980b9000233bc084809b057a317c4648caf06fa0e146bc842514a6004404b8a390ada36344ca80ad14b6297c2c882b90582151c72c8e0914ae3314138875f016a1a4c4d880230212382406980ad14b6372c6c68d79000233bc04d82bd14a6317c00880971472265452b80b514de012c3ba8e5914be2324657837d070a10942b681dd0406377c6f3859105720b04126807d18ea39ac08e84af0d0e075c40981c900e218c4174411d813600042a3875f061601c2011cbed02860564198861b14aa075c5ec820b00aa0b5440980e1126a19c40d5841500460ba403e8e6b0391034e0568dcb14b63634084800114be00442c88d7901360af462f88c919de2a1c15c82c10a8e32bc06988d31af20424000809b057a317c5298cef0e221c3c52a8c750f522fb402a833114e20114661828105aa20d40e840d394ae1d7c05a8a231026075c1988a55080e31d45f6805517b21a1c12680ff095e01ac08e88950aee0be406880d2816b026c00085470ebe02b452d8a5f0022164416080b4808b32bc3dd8135008902e60008109057a294c05c8a5701ea02e466180ad021238246e58067000233bc04d82bd18be2324657837d070a35e42128a53012e28e42b68d8d132a39645f683310f76048c0ec804b04061dd409340f5849a15f4469888f0f0d02e60568dcb14b636340008a5f0022164404d82c10a8e1d7c05a8109013638240338d79000233bc15e8a5318be025c51c8995119232bc1be8385084a39643898a6f03ba012c1018775024d02d63b2817f078e194204bc109013632bc464837d06721e54198840717da2f64126888f012d02b600082bd14be294c0048a54812335e465786930256018a008c1090136000452f843b033a05046e5813f1cd6297444a8ddf19de0af462f88c9195e0df41c28d79084a294c2a38e09015a0ce451c856d01ea024473e8e7f017226b44d584c5064616cc2db81dd14de1f043ba8d8d016a075c00881ac81eb35e409240ad8662101c5f685a717b20d1c3f640919b1a05046e5813f1cd604240008ddf1af20af45298cef1cb2382404880ad0de2080c393809d019e26cc3ba87c114de048c0dc81c10b6e0042056c14114b6000452f843b033a33bc54385471be637d41668393069a03d400880ad1315004604d800114be10ec0ce814114b60e241c382bd18be32bc0bd81090002297c21d819d0282296c1c48387057a317c52a850d0b4e069c1a38cc302d2004429d417b97da0cc452a87bb0a1a06d20b4cbd902f502460848e0910261ecc048803d02d105060008a5f057a294c0048a54827f297c21d819d0596297c1a2813f14b612142608a54827f000452f82bd14a6002452a412d827e234a084c10914bd041663a811314a63184096405f80be002c52a405f995e04ca01fccaf007e001c409814102b9016e026835d00b60dd402f8263020904b652a8c75101a04b2084c10914b606fc52c410994aa007c12a8a52807300e42f78108824f))) (q (q (ReplayFast.packedGroup 6 0x2f62022ca5f028a0114027406b800202344cf81c5047e070a034c0271069019e00184be80c7000c0c9405f800606ca02ec00301dd016e001817480af000c29040518006168a027c0030341011e0018162808b000c0bc4043800605ba01fc00302e500ce0018222805f000c192402b8006053a014c0030295009e0018118804b000c08840238006039a00bc00301b100560018604801f000c360400d800606ba002c5130007000452c804514a6010c52f809b0a8e29540028015022a24d400181a9060a01540068347156a19c40e3879702fa225445f80f904390036012800e800701140dd8d7919de10940068c5f1192010c52f843b14b6026c2a381b718ea29546578a570f2a08f41058167151e28e4242858d0b2215b4068817f1b1a26540ee800303ae1a1c2d28c87191201ac17a8227060601ba001c10914aa010c52f820b001a296c1b88e6b0876059c2c8858d1bbe00146bc8dcb018638240b2830b000601342294015837635e467784250086296c084809b012600340228c5f14a6297c21d8dcb0a8e06dc63a8a55195e38245ec808307a60ce451c856d002a295c66281d704e208f4105816706e22a3c0198833090a377c2c685911cd603440bf815905ea0c0c10e83fd071e01ac6c6882910260574349807f00d22064011401597b200a40228a53000a26d452a804314be296c084809b0126003421d8547002a0d1c55a833f0056042404d804314be00a400a8ab5037635e46778425195e06dc63a8083067228e42b6804518be0f4c52a8a5b14a6372c00280c30a8e382418a817702fa130400b859f0b7e29747358cc311a2017c38881370066286c01387a90caa1d545f68d8d0fce050c01f829f1bbe16cc06b402b890a19c40658305005e187c52285bf126e24440e5891511a6013c45f86010e221c3c17c8027032a07441c08a5d00b6123c015402980aa295200ac04314be296c04d8093001a10ec2a38005004a12140078015048606c42c8802914ba01cc01780d50d2a139442689c8805f297c21d81090a8e0014239847112220a8c30f40298212090c182804514a6297c21d8547000a16a4055859d0ef2187c468891108e61542012ca550086297c52d809b01260114529843b0a8e0c54120817d0982005c4f1859f12da16fc52e819911a21c440228a53000a0424055812d143619dc31f87e703a20b741588160801f010c52f8a5b0212024c006804514a610ec2a38005090a0bd447c830314ba244441b85a91436187c2ce85b5112619540a9878b0d56078416e841f07960582006ca5f14aa0034007802514b219c402987310001009652c804314be10ec04d8a5b0002024c012802f0052295417e804514a6151c00280470b1a164402b88950a3e142c02e806308e211bc27285bf01aa0ebc03c8601034a014419584bd120a009c1e086c306760732031ca5f005210ec34a405d8a3e010c52f800114b6026c049843b0a8e001407d825f08e21a5202bc04314be011c2c88a550136296c00080250052151c002805707fa017452f843b000a11bc34a405d906e017423880f7034a12f439a80db09a1017652f843b0d29015e0218a5f005210ec52d8001012600144e48694809f02ec058820c808f297c21d800f001a054a022c0010136010c52d8a5f0e76030452c867105e1010e00080050136297c21d804314a613ac0a8892f10f6296417882a3156a04840cd404394be29540048a5880471154011403d995e295c6628271029100d642c8a50804f009c002402d823e00f43e040278b5216c2011ca3f0e5604ec04e40118246023a002c09b000a294c52f843b08f600040608011017e00d407680f314aa0c4452c400594be001452d8a5900122952002ca59000a297c0048a54800b297c6e580010212026c04985471cb232bc70480570fca2bc45ec86d906fa0e140138cef1af21094016823f047a090452b8cc30f9229045f6800514aa31d4021814306721a0c3dd884f046a011c2b687910c3e20cc019834704063634178804500961dd401140478802244448a83030912065408340238212026c7048d8d024e008c40c404394aa10ec000809b012600442a38183018e02cc118804f140500b604d854714be009c02b87e517b200041238011012619740d180430212026c2a38a5f004e33bc02b87e517b21b64657837d070a00046bc8425048e317c2038339147215b40d182c30192004404980b70cba372c72c8e0910660764101802d00961dd40988ddf1bce01c46f98df5059a16cc479829f01e2026404e80cf136639ac0238a570de6101446388cd0ccd010e62f840719de026c65781d704e6330c63a8132805b009c6bc8dcb005a010c6e58d79104e288c6c688128087297c084809b002200040498547016e097c32e843b05f201b403a877d08da0a8c30f402d8372288c6c68812804f042404d8caf00ae1f945ec86d906fa297c6e58001012600442a38e591c1222541c383891bbe00b428f802719de091c4b680b70eca317c2428d79080e025c1268a3914b236340de8bed133a0224338899502860654003804302460774409830b0f82080c51187751bce01c2016c05d14b2297c21d802c80bb0e24000809b012600444b68a5914be10ec0a9405794aa015c000809b012600441238547016e097c32e8a5f00ba0044000809b0126151c02b825f14be) (ReplayFast.packedGroup 5 0xc52e8781014a065c04381708007000452f801b14b20d0400b83e50b4e110400f8a530012296c1fb800b0022016c00a83e70072104420b89b5000a295c032804d003a0064006808700261c442298155045601643b485d5021a045416080210006056a010c74f06c1004e4a5800d00261da4229401794be006c52c8341000a295c026835f00c2114a009c0170025006e000800514ae2964014801b0032297c026802105aa00742cc8036804329640134015827a0002009c05d033d00460008a5f0016007400c82b514b200246e58d8d0236317c41380051af2004c704802917da06346ef899514de00440148bed0662002c0028caf19de075a008c813005a1dd40008e59002638244138d791b1a00140058a5f0236317c0148bed031a265400d8cc5195e295c138839511920df43ca870b003218a452c8ddf0116080c198801114ba007415a80091b9639ac09389b30e5602740678e7d1cfe26b40e9803d1025004e0008a5f003a006415a8a590012296c0028a57041600842438101019a0bd2008c0110002001452b8a5f041600a40108001018a0b5452c82bb004e299c09c40118002001452b8a5f041604f4024800714b2009a003c001000a295c52f858b039e0652002c005002a1e2c0008045002a008c006804b0cce107c52c8055106a028c52f800900c6372c6c689451c12017c002804700160f1412c80331bbe32bc5f687a106fa050c72c8d7918ea044c19c80110002002c657804517da1e841be83691af231d408983390e161fd4006804b0cce296400a8a5f0012018c20f8dcb1b1a25244a28e0900be001402383c51bbe050c72c8937126a24cc5ec8035006201042b68995007e2974735827d19de001a008c91f038e21540a384d30356235c62f8cef05d629c451c81bd132a00440008a5900aa11ac351800b14b6024c07180e101ba145c0548477021e00ea008cbd9006200940098123102600b404a80510a3a004473581cf0d4100460fd8caf0f420df463a8113067228e44ca8dcb14b62f6432080310c8e001c16f8e7f01e20b8c1e588f4800f001c09180111026080c01680e4807f000452d809314b2015401180eb039e1bd40ca803e8097297c025800114b2045c03b806280970054002878a808b0054002810a804b33bc050401594be294c00f800500be011400a802508820d1c1424045808e00040058a5b0126372c0a18caf18c223241be836914be294c406801f057a076c002805f1af2396408d82af048e06142ab831f19de09746618425008a07cc4e082cd0cfe00a451c8c7517da15b4538810503aa03a441981290406012c3ba81271032003412c8a49094e)) (q (ReplayFast.packedGroup 4 0x294c52c800914b6004c18185570126001452b820b001a000c005823f0476013c2fb804302a60bf4029800f07ca11841ef401180222972005c00b0b92098423684570cc5004e0008a5b07ee1b941f5863c802308fc11d81890205001e000800514ae0b54001800b14be082c52c801114b6024c2ab80130032000452c80130022296c0028a570016155c4c78a530126015452f820b001a000c00b82f9002a39ac013800708d60f5c075401994ba1e040cb84330bb2172417c832b0932060c54785610ad60c6412e818f04f60654160815513fd005e000800514ae002c0c58183151e0e9c11f84f6802b000452c80130022296c02a8a5f001a000c17c8307022e005472c8057005624dc0138085114500560018a5900260be452f8d8d022e0004001830b1bbe35e40028bed0016004452d8a570aae263c62f818d132a372c52c80130eca29bc3e08cc5195e09c41ca87a106fa1e54385856d0de21bac70482030e4e1dd44d980de8027000402a800514ae0b5404f80688023000452c8ddf000a33140058caf14ae09c41ca8d7917da1e841be87950e16000c52f86590012294c630818103b606140c684970ada36346e486f1132a0044017806b1cb202943b286eb040639ac537872703be1dd44d980cf015d00460008a5f001206040028a5705aa) (ReplayFast.packedGroup 1 0x52a800114be001452b8003000e00a400f8a53041629640048a5b0126155c0098303060e002c008800100ce297c0038029003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008806000080040000400000000004020004010000420040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008806000080040000400000000004020004010000420040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008806000080040000400000000004020004010000420040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 58, 76, 86, 101, 110, 154, 174, 187, 205, 206, 215, 219, 234, 250] 0x400040008806000080040000400000000004020004010000420040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j15.mp hpred)
