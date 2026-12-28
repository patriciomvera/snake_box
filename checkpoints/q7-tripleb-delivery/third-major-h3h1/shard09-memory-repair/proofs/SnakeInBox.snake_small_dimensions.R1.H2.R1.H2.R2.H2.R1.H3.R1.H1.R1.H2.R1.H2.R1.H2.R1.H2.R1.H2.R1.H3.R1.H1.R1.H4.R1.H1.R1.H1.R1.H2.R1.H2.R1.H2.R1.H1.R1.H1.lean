import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e638c69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea19431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x109151) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10f1d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2944682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x11718d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744680d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x134838))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12689c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcd593242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220430841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x6604c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f88e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b924c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba56d236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xce595242)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6565234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x13625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x112a23)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10e1ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239452865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122814)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0xea19422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e43a839) (leaf 0x138840))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0xe619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10c145) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdedb624c)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0xd219431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x109159) (leaf 0xcdd94242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc658523e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0xe618c29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1181cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x103163) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10a169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc78881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x77e3ee87c283b728dc35f860b0ff6064a0eacc9d1965074e51b86bf0f9507464608a3c839f291426a81c8832f28d440185e30ea6065a0e6c94b1632253a0e5ca45094107262508a4481973abc0658eb0838b01a40534181946e093c0c041c39c0e0e1c70441bf9cfe3a044b5896d016106f66ec8dee818f390c0638e4483733b3c0dc41bb947e0ce41d340db81b63b620dcc0db1dad06de4ab895514a106d647c83e3147505b635e869d02d906ce4f889eb14a106c63218ae10c8906be50389f11002286a0d6c949164a25320cbc197146906ae30385c083530ea451f41a78e3e1c8c52841a59cfe11cc74041a39d86144c76240db9da6036c76a419d9006065e4fc86a10efd064e3e28b130f95063631e8af30c7d060e56383a8830328dc0f5816e82ff01bc03e80b082fb1c3c582871082f70e9c51f41798c562bcc3144177875628fa0baca310dca2c1437140a7814e02c20b9cce9041233aa0b8c22b146d05960b28a3c82df089c51b416d81761d1c33f867682d7243448780ac82d3148c5008a3482cf0d0c1a280aa82cb026445e88db0161058e38c8b010e25057651a8521013607ea0abca35040a2a4c1004099947a22e404c88bc82ab28fc0a88153865e0cac0554151947e04320a6c301060e02ba0a5cef51e0904160828d4c828f04146a54145820a35220a1c1051a8d05060828d4481c7038c630413f81c6317a09ec0e318b904ee0718c5a8273038c62c40ef81de314a09bc0ef18a104d60778c4e826703bc626413181de312a07bc0f7186904be07b8c32825b03dc618412b81ee30ba094c0f71859049e0058c24824b03e45e6412381f22f2a090c0f91791047e07c8bc6823b01445d540f181e22e6a08dc0f1173103d607a8b8c81f703d45c540e796fa03ec0738b6e823303ec5b54117878628fa08ac285105a2902089c9dd0baa1dc2088c9f7108a251a087c899147e0f5c1d3410d87720ea2085c33b0155042634b8716820f357c6b08847053228ea082cd410002350a081cc370d1a30e2010ca3905ae008416f410197462e9407fc5d7146502862f580a1146903de61480bb185503be6238c490d4903b661b8a8d187103a66318c6501cb06343618a3081c731540628c5681a7184c0698a3681c330546098be7150d014e5fe81028017002c6078bfd01be002c07580f9181e014c5de8bcd17be002c07c8051181e014c6088bf517ee2f9c5ed8bcb01fe2eea06fcbd115062f4a029cbfd176629d45da400b8202014c07c8bcf01d62f0407b8bb101e22e8407180e101ca03a407680df00163c0c7808b308017002c59f40df81be2d32076c0ed16ad03a60748b6481cb03945ba40e181c22e12071c0ef1725014e07c80eb00a203c407a8be317ca2f4c5e68bbd177e2ed45d68b9b171a041407380e316da2dbc5b48b5d00a62d6a082cb7d16f218e2080c0f901d601445fc8bfb17ce03f45ef8bcd177e03fe5d58ba314de2e9207ecbe717a229fc5e940fb81f62d640598b5a81f7038c5ae40f9978602fc5e240eb80a203dc5d7405181f203ec07580e701c62dfc5c08b7916da2dbc5b48b5d00a22d6a07dc0f5171d03e60788b9c81ef03dc07a80ef172103de0788b9e81eb2e1c0018b8881e32e5405a8b9681df03840758b8281c303940708b7281cb03a40728b6281d303b40748b5481db03b40778f011dfe2cba077c00b167903b606f8b4a81d703840738b7081c303940708b6081cb03a40728b5281d303a40758eff1dfa2cb2075c00b167503a606f8b4881cf03840718b5e81c303940708b5081cb03940738efd1df62caa073c00b1671039606f8b4681c703845a780e301ca3be477b8b2681cb002c59a40e381be2d0a070c0e101c63bec77c8b2881c7002c59b40e1968a037e5148b4080172894599400980122b7400540dd80122b6c00540db80122b6400540cb80122b5c00540c780122b34005400780122a9c0054005800a298400340c5800a297c00340bf800a29740034003800a296c00340018002296400140bb8002295c00140b58002295400140b38002294c00140b19456289c52640af9452289452540ad944e28ac52440ab944a28a452340a991fa002a053c85f000d029642e80068147216c003409f90b2001a04cc857000d025e42a80068127214c003409190a2001a047c84d000d023640f8002811720640014089902a000a043c81300050216406800a81071ae400340818d6a001a03fc6b3000d01f6358800680f71aac00340798d52001a03bc6a7000d01d6339800280e7180c00340718c02001a037c5ff000d01b62fe800680d717ec00340698bee001a033c5f5000d01962f9800680c716dc00340618b6a001a02fc5b3000d01762d8800680b716bc00340598b5a001a02bc5ab000d01562d3800680a715d400140518ae6000a026c0070ae20012025c0070ade0012024c0070ada0012023c0070ad60012022c0070ad20012021c0070ace001201fc0030aca000201cc0030ac6000201bc0030abe0002019c54f001100c629b8008805f14cc004402b8a620022014c3e90011009e0588004804b01dc000402380ea0002010c0690009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x9ee0838d8c827b357409e413b9ab604ea09acd59026909c66aa8132820f050413d82711aa6041c6b1427184e235c213dcd7b1afd0416691810482573484095411f9a3e047a0cecd1b02350506172814104f634640ce8d2884f709ec69b42e59a060b8e67682e199ae0b7e66082dd99620b6e64d8139990e04c60748c748253306408040e984da03a409c81311876305c09440e981d2319a136cc0103232f545f540fb96d203ea0a5cb6701f504960a5812503223baa092c1251de5052e0a5826d03223ba2136c1251de1032e0658ead04da3a8a065c0cb1d6d09f613e8eab04da3a8213ec0cb1d6909961328ea904da3a7a132c0cb1d65051e0a3826f1c81051e0638e4c828b05141378e3e828b031c7254143828609bc71d4143818e391a09ec13d0286041c6b5414384e235e209ecd7b1b0d04ee09d813d020e35a209ec2711aed04ee6bd8d84826b04d409d81071acd04ee1388d74826b35ec6c14133826604d40838d64826b09c46b941339af63602082c10502660674698413384f634fa095c14702560674697412b84f634f208fc145023e0674696411f84f634ea08dc14302360674695411b84f634e208cc119027a02e461f8134823303a46354101820204ec099812b187904060748c6881f7047c1328101023603ec08c827c85b31a3c519415b9d4a03e475341499c5a045c71540858fea19040428710817702ec0ca815b0291096638e825884bb1dd43b9894684b7000412e420194621c8412d41fd92aa255c10081fc85af06d40dd41af816a06aa004c009035d07ee51a845508b607ea16ac4a114890b4e3168ae90c6505b6487816c8327064c51b42d18ed628ca167c7811469001e003880e859b1bb451842cb86a228f2164c00110450b1e4958a40858b21c451d40dd81ba1542161c3b1147d0b063e18a36857f22ec51e4273800209ca15ec8bd14790aee00185b8857321ec51d42b790e628ea15ac0bb02910ace1ac8a3c85630b5c51c42af89522912156c4a314890aae2538a448553129452241ff83fe28d2101c20314690a9e16f8a38854b0b6451c42a389562912150c92f14810a7e3758a30853b1b94518429b9262290214cc0dd14290a2e3e48a36845f1d9c519412d924e2902090c22f146d03d63e58a3681bf1f0451b40b9825a02e460e8c13182a194a05cc28b02422ff406f812117fa0a2c05c80f517de2f5408f82650202046c07d827d02322d9c5338b6881bf2f9c5f680df01e902e65e880b917a5033e51b87c316121f1a064c0cf019202aa14bc7d70baa18ba149cc970e4a3262084c71d0211058e0b180790e4202c2147c8e311ce294213ec27d16f504860908c068347068c764428d83463b1a145c121181104060808ba684cb09945db4289830e063c08542879b6a0c246db428599d21e4c675427f9c0e237470442558e5e077405881f5800a02ba0cecd2701da3492093ccf719f233a46758cdd154a3352091c77f1469047651f83a714fa0ec207ec2db147103e626f8a3b131d03de51c82df14ca0b6a077ca3d06460ee41ac40ed8ffe28dc12a8a35100903ae0fa81f30155038e52084b7086d014e519876f15fa1daa028c19d1469002e076827f01c603bc0788c4501ee048c08e800b00a203ac07c8c251826309c5e880fd00a62f4c60a8ba50c35014e5d58bbf00a62f4c60a8bb50c6d014e5e68bbb17962f845fa80531815047608e8bdb024e03845f84123824e03840918bf5181a002c613427f81d231ba076cc83190209fc63880ed18e509fe0788c41026e04fc097c0e918d903c6097827f02423034078812317ed09fe6118121180e2ff46108c151512304a090c0f117e62fc407e80f581ce2f5a078c0e7023a2f72073c12104fe0a1407880f504fa039a142c101175109fe1328bb884fb2de42d08b7684f734cc0038d3484e335b40028d6e84df38dc0da8e3884db28e4137826d14823a6c4bf8e9c84df28c474d84c91d3909b674d81f11d39068e0d18ec5044e3b0a0d1c1a31481064677280dd1dcd049677680091ddd048e08e8be1024a09940758bbc823b048c0c88101023906461328bba81d3318c0c88c6301d228dc3648c64832328c46328191148909ae0fd8a3484d328cc4ed82678d161d9a132cbb301422ed2131cc13182a19ac33280b084c302c412fc0bf015d0976148827284b7161c37642598d2e1c52126c00104ee09ca125ca330d1628cc4ed87e70ed909262e78770848f1db45194243910602c2120ca41014a025c495423f8d4a02843be81fa847b181c30480ac847728cc4ee8768846f28cc03d80770ed108ce520892d162a24ba118c765146501e638780790e2508b618e8315015d08ae4e28b1d1399042e19b810a840b081451a42298dce28c2072c0e50d9228da113c9e714650896320806504431934058421f93b223fc4e7421d947e03441d5421b896212f45274217948a13040c384a2842b057c0fd4213896612fc5274211947a22f458a88be80cb1904032863c829b053416c420b917228f2104c50d0a05081e4948a408403199c3348a5083fb256c4ab895512b202c4330866314a107e673f895d1d0107de47288e9016107c625d8a4483cb2914251419799d20844675416b946a065c35089f902d6251a0f1cecb0a5a3b320edca370fba076a0d1cec31d8a068c4ef8a3c83c328dc3fc874f0f8d) (ReplayFast.packedGroup 6 0x52c0d1414982920c7a0a1ce4f0292050a132c14b04c9031e0a480c685f3040c17c419d8716067209ac38b0269098608180fb04c2342a09dc38b02750c2e1c5830a8233040c08c40f1820603c2027c0fb0206013a05cc1030171041e081838b01f6041a09cc10301f604e2099c0fb0716040c099411b81f6040c1c5811b1ba10b6e07d810305b509b608180fb04d90fd607d810304c23412074c10301f603a2059c10301f602ca094c10301f604a2070c10301f60382098c10301f604c466f42ff80160bfa199c14b0665032e0a580ca84fb052c13e426f829609ba194ce4f06510c867278320828b05240a24147829238a40a343f39c9e39521f8ce4f1cad0fbe30786110159057e0af82b487db0394518818b14890fae0cf81a1015508a60938cbd198d080651882010b0e1c8411443e98f3e1e6c05843e787a605ea029c78f00a50f964c781c887c7225444b80ac87bf28c4166822995f608a212acdb504aa36da1eeca3b0b3e263416243a7874e28fa1eccc150ca6304a1e8cbd117a618321e6c34511fe07320f0ca370e9e28dc0f087f9160e1f02150c8ff068a0a8218ac315076602b21e5ca370332093c09043c9905602c21e3ca310b0a1f9414e43c581f6040c059829303a90ede260818b05590b3e06d82f503720eda091c2cf1616048a1e1c73d14650ef651f83c10307060c0bb43b39482276417ec829040d002e08182fd077a32140ad83b300150ef608c800a82b7075c6384103986e056c61b8c39077a040c51943bd829e28c20adca4105b230e20a5c15b148903ee1de80fb0b12052a1deca311472052c02080fa87170e2c51c4149829228e21dbcee302490ece07880b88763062c1d7c4d309590eb61498c728127024c4a743ab95ce18b208aca3d022a175410543a995d207421d2c0a3012e0afa1d1c0b10b2a08921d0c64b0bbe190a1cfc4d5095906be2f181ae83e307c4520407d845e01f4168438194661f941c0439d873a0f2c51c439d91de28f202ec06100ba18a21cdc5e90319024e04989468713147c2814101946e093c1c440e78e3a02c2070c0e701c204021cccd931b510e5e64b87331931044e34287e50225075e64b81d719310e4e70383931c110af67308e7283ef325c3978c9883d332fc66340739c0e07dc704406b80e601ac15e406d83a201b410541e783ce07a405543958cfe02b2123c07f048d0e460728a30871f37fc709438b9a9e0a0c6a84257946e095c1c4c19902dd0e1e3c780b0870b1af436080ac8707331c66e4343868629121c0c685045d0dfe522818b06fb291425c81e486f7192c2f0864286df0dbc52243798baa1f943154373948a06640e4436f833213740e4436b946a1a842f489fd0245089e4f4822714790da6117806b048d0d9e52084c114621a2c4bf82a081831f540e940bd817a0304055436581f20aa2141c115050628f2121c2430f361e7c1b242438f321e7c3d0879b048629421b2c88701610d8e0cf81a102150d6e36686cb01590d6636782ac86af07f41a2858705a502de1eb80b707650d56032864100c20d121a9c6c70d8a02b21a8c6d90db6081a003c07100e6001a1a7c5d10c9618ba1a6c68901610d2e150809f040d0d2651e85d305a201cc15e4347896e0d0a1a2c95912b602c20efc199030a28c407281de840b28d41018a7704090d0e1568a9905450d0613a8272867709e4139433581a20f5c1d94227844e144c520431d91fe128c25b8a40862b241c48480ac822b045451c42fb9c2638540e18dfb1bba379a17bce5f1ce90bce72f8e708287394c717814285e3382c70f42ef9bc637f2176cde31bed0bae6dd8dd085cf363c6d242719b1e36aa0cec19d04e10b966778d0485c733bc68542e19986336216fccc319bd03a60748cb2809f013c64742dd98ee323a16dc04f191109ee63b8c88828304cc1788e0c826704cc1778df8826704cc1768de48267046c1758dd28237041c1738dbc820f041c13d8da6820f041c08d81330282355a083c1071b21046e136811b05ca3472136c26105c6341a130c13905c233c209cc13105be336a098c13105ba3312098c0e905b632d2074c0b30272327a059c04f0262322a027c12901d231e2016c0b3009e00b212ac31d1102222c18a826083571cac0ec8254832328dc36687fb0c2e1f0205ac89d0b9202d43a485e50355039e07382fa8203039c601810104da306a094c0e70252064460241a385e6068a065c0cb05ed0cce17982f6866339ec746432f9cfa3a2a195ce7b1d150ca672c8e6a86433964734431f9c4e051a18dce031c310c667028e16862f380c70b43139bb237c2188cdb11b8d0c3e6d98dc6861b36cc6e4430b827a366a082cd1102090c1668981048607339c67d430199ce33f217fccbb199d002e0058caa85fb002c65442fb980604a2073c2fb01ce2f6217dcbd517dd049676e8124827f3b6c09241379dba3b82097cedb1dc102e605c8c92823302e4648400b8172002c64a40f1823231ea05cc2fb025e04fc09b80b901e2310a17dc11918fd0be608c8c7c824b3b7c09240db9da2036a0d1cec103450bde75f81a2851b3af414642f59d760a32065ce9901950bce74b80ca84fb3a5413e426f9d2609f2132ce9104c9051e71a8146828b38cc0a240c79c62031c1378e3c818f031c72442f19bea0bbe6f082ed9b9e0bae6dc82e79b46))) (q (ReplayFast.packedGroup 6 0x12c0e643a187420e8a1e1ce071c120e4c1e180728947011402481cc835f172c0d74487948220ac243449390522104164448f9052082a040c72b0e5e02c203dc08100f5046e3fd811a839b0d144a881cd10761a64058444399d233ca20ec2210c5d015602a805f0e250fd605f80b087e30c8c0a843e788720f9a1e8c48f05850e2e26d8432846b28dc11a824502410bd644080b080b7016c388414385ea06e20a0ca3f07ae0872081c49307a2107207dc44307a2124c1f88143071603ec08181411c3d0f1624983d107890bae22182ea84c30f4424982608627110c18941bd888606f2027c3d1009d04e61e88493027104ce221849307a20fc409942db87a20b6a136c3d1092609b217fc3d109260fd2074c3d1092603a2059c3d1016503861e880e083ab124c0ea413189260f4409841e389260bfa005c493001632ec66840db83c6036a0dcc1e3037112862218dd4893f124c65c449d892632da236c4431bad10ce51f8433149e0f3c16140419472010415343db83522a041614041873a01021c3c3db01a205ea1bdc69712b611b201ac78d070d00b601a802c8237182c479837b0745041e249844307a2041c175849b02350b3e0f180cb059d0b8e171811e8937367c20c8da083c7078c76589ff1d99078e0f18a34824f338c093449986b61fec3e642478106091a24bc793041e28d20bfc761052e18ac02c817e872b16141ca4495845e05fc1684493995a07746574491948a13041a14229946a33546708228891f0ba4153414d8076053223dc3d308f6167c51d448d881239da243ca4112b20a6a071ca410502038a172c2e503390106020862a890b0a04153448387d60ab2240c2ed05e111fe5208959080111f6674820d19d510561078cbd19d6331c20a447b836a0f4c51d898d1076101c05282b6887f0f445fe83d9016504a61e88128813f332466e8452811f023c04f840683bb077421f8a3688f30edc6d644779a021ee467f44758156026c1b8412982520f62239ca45096e0a8a238c18b08df1304154446d929a2c6c4a74167832a066c0b3436b946a200c1b54433876a10ca1f4c38d11ca0fa204ec5290139033e51b87d7019d11ae51b8743019d08b66da822d1b6d11a608f8cf31a110e966da83a51b6d0fde51e85d507ed047e1f8811e833b0fc40ce412b87e204aa182c3f1060904161f88104820f0fc4083411b87e2046a1fbca3d13ba082a1f4c3f7015d081623483e90f1a0812234c0b107d21e3c10244299466175421440dd8a160372233c34b010602c2155ca4509720aaa011c023004a09aa232c9dd111e27220e5c4dd039507a667b8127050a07a20b4c1690a3e2522231c3e91465118622884b70465117e52284c103160ab222bcc970e6a326203cc59f0ff601e222acdb5111636da229ccf5197a0b82223ca450d7e111c1ac412d88a212dc0964451898628e2227c94716422522226c59711160ada0a7c14f146510de51e88d7086d112652284c103160792223c4c114610f263a3874901590d3e1e48adf069d0fc668b83151a2902e61f880b9088a323205cc0b91949111664b8c99153e3212221cdcd0872372a220ca3313b608ba103cb21040d0fb61f68359146d10fe3a28a32804328e41dc8281004110a651989dd0fca1d1c214443b947e0c8c1e9843a83af31cc16e8a311942328c0eb8c8504f510f6076859f0e25045e08b8a38887728fc2184439867a28fa21bc82b057d10d63bd894688670efc527443187720b0a217c0c307790f262e8864b0c610e6e52089d9068a0a84202868707910c0e479839a86030c0c1808ce919d6338466a8aa519a50ca652089db040d052651989db06d1051e0a48328826b051c194411f823e04d208cc11919490fc605c8ca686530fc4194413d87e2399a09dc13b071604f46ce4421827636621dbc13b1b2d0516712814486930354210431594661faa150c2a11481055e18a8a40812b0d245194027946a14a404a8157004e0dd214ec4c10539068e51b87fb03450ea61db8a4486cf12dc1b340c1818228da1a3ca45068d0e96440822d11160fda04bc097147a028c1d483a4885b0cdc14a824c85bb0be416e4123824628d2215c251146910a633f822e884f28cc2ea87e504d1109625b82ac8847388c0a2442181ae02aa158c5890561107e0f58388882f28cc20b822e86430524190441d816603a40ea81d719090fce70780c787e6388406340e78e42039a20dc277054d0a664f18298883336d45608db685e30bc40a140df946e037c57a828a844f089c5194417961608c220accdd19e5104e0cb8173149d10465208687040d103e52089db0541049e67c812719a63372206c3270a42082210fc9f7043d102e67483e919d5053e0a7868d146110261f88e6485070a0c51c440188022902203c9511602252a202ca4113b223fc20044038fae17543154401858e2bec14d43ff8e9e27e44e843fd91d20d141e1c003071a02ba0a6ca3902990b664ee822e80f701ec38a41d1947a20a44ec81d082232634088414f829e0b6452041ed9b3e37046c582e683bb0f0c0f68a3483b3325c64c81d903ba02ba04ec09d06e10886325822087f71904576864487f3167c3204325864a0a541a0429d946212dc520868b12fe0a721fbc0c50161034e06880d301e90c7e51e89dd02290afe51e83a9057d068e30580f48297) (q (ReplayFast.packedGroup 6 0x23dc004410382520732064c3c5020628c2038ca3f02160322034c07100d2144a045c60b011503c608c8c97017203c46398c71153a326208fc4e91465017e02f8a3081d3047c04fc0e9013d0da6074836885830b0451b419b833628da276c4ed146d11be2378a4488ab115451f44a7894e28ea0afc1ef02bd096e19f825a8a171fb414c428b851628da0ebc50b03ad08d651b81eb0469006651f8454802b006400a81d88a9b007c00d81d88a9728dc3a187d70515070635281c10e29152652281c9152e0a8a2a3c4b7054511c652284b708e112d605581ce888328cc34583c90fca11020e6c1cd09690b3e7418eb9059d15163f28a328a8728ec41c82b711020a9a2a0c22101621784322453f94821a2c4ed834a8a7b276c4e4453b948a065416a44f3948a12dc1a144f194661d0c519868b0faa0522242c4f3147d10464fc84f0814728e425b84848123024405182b6814f1044053829a83e325fc0f843098612222c51d4539948a11441564387870e28fa29bca370c16033a29ac18b0d9e28da1f6c3ed055912d66428a3118e20a4c25a453381f211ca298c16d0159113e4c6844e86d3027c25d40c79c22031a16cc2d9146503de1b48a32808303dc020414d9472130400a8017029914be345832886d31d0c3ea8268848f0da412380b083d3331c1148ce303d1129635286a104d50a5651987e5094904c60bd860c813f04a417c8c8d09b63324098809f1465027614a809c89d304e4274420399aa080a296c8f30bc2234a0ecc1d9052628c228cc519147d14ae4fc85df0f11149e26083b0897312e41d845258c32030c0c94523873a062223fca41105611fa28dc1bd062d0a664be82988a3302f40d4451594821a1c4ad8232834f23ac0d344a989520de2280c74313ba1402289c64515ee18fa160c7dd05810fbe0cc84ac85830fbc160421f81da093c0cd4207911e087a0cdc7dd0c16064a096c207025902ae0cd80aa84df3a3c137405f8b0e0b4c02f83de8a23279408a450f868a0d9a237c18508dd142e16e829309b514164bf82a281570654055413f997a331c09f8a328a03272c59289c685170b0457b828a89ff33cc09542498f1e092227ec9511606253207cc0f9148913ee6e1831289f30b941428a3289ef0f040c444f5808601ca270ca3b1b420a1c27044f382a6114a278c74f1391130e39d8464824b0ea451c40db81b6049203ec07d146507566d481d509863652277ca3b108a23cc1ee44e985c613a408f41459c1e05120c0ca3706920602235c4211b59110e708814480fb17543eb807c827f0b7c04f40938d42024a045c7d70e8611ac0d189ad06b6022c4a8412f825e04fa1acca31148a28e422f8a3714661d0c26083590fae068a16bc2d7069228fa066c0cd0885015602a80b089db1f5c0d144d981c209ea236cdc3093d1156196845387720622217c4d7082a1154173840b05c90c0e2cf88030605083e7008e12819b335451a820f019a114a185c4d9192d06ee51f83d303750c1651f842e82770c1409d4105820a04ea09bc3050615036e06d8136825f036c097431388da0c4a250c46d1bd9127e2368dea8233046424f40b98172127a095cd0f02551276651849c892727fc2968a34812b026404a417f8ebe05fa238c483148903260648a3e84c3098451f416f8e8605ba1f8c3f1147d11364808492887b11c452243db889a28ea17fc1cb14890ba6127843c847708ec51f418987b628fa016c18900590676250819c823b0ba408e429991da0a62101c2ff033906de3f087d3036d03f61018e7e8083010407e423799e60b8a04fc237013d0986196810c823f098408f44eb83aa0b7a250ccbd05fd048e51a89fd0bd2200c350812283af075c24e44159b82128211dc339051908de2748cf2819b0754002841503b1020e03982f0805b0334016407f9466277411b894f00fe020c11d44e9850a335212fce7f1d0206fc245848904bd090e674824319d510664ac883b12a10d361a68232841f335467984530832102a106cce919d6102c107820d03e901d603a822e89cf04f473b428d851a28fa272cd8b147228ec6d08287092d0bd66da8db708aa0bd2271c84107b910660fb81d487f716541fd41ed894210640f644e19b52135a26fcd0d0255136e650849c88eb042c23a44d98356326226bcdbf094113464ee8749138d12d613d81d4840712d474040c987ae03241d341c7838e080a266c1d5199113260ea82e087d3381c704839307d10a361eb80d1074d06e614681b885d70b9c1d282ea898f36546d443e991d20fa2108c5d111d20842262c3230585130e17082e4817f36fc2508de68103325c64c81d9017e020225fcdfb07e512ee684811e807728e401d830701f909ce148827284db09b40ce44b58912122c0574183830628fa259c2871b11125e17382ea84cf28cc4f28266885733a424b8cea82df28dc0ee873b085605ba04aca330fca0e0404a80b082ef20ec15b4133875a2b1c0bb40fb81f604cc6f9827f05e112be4f589ce89570944068816e895316141f144a38b0e193416940b786720f0405b40478946011a0b1c1090162164c0b144a79076220415b4257946e034412b44a58d16105a0e6cc850399011e02383a0875b0e740d441cd85b607320bbc39d02ed0b3e13e82ce87470e4c057838d9c0e0e3470441cd83aa0eb40814047808e) (ReplayFast.packedGroup 6 0x1d402f81b505860e74203405f92b228ec420898d0832167c11f808b147a276403a8829057e28ec420898d0b3e0adc0548955147e28e420c803702d600040f5845f080e0eb4476860d010a2564110860d01aa143c1aa81b107d603b437d81c502420c5402f408587f202140d9423f889e28da030c1ad07fe0ce403081b505860e741fb8a3280c328ec4c6859f147e0ce451e89d900ea20a415f8841083200dc0b582b70122018430683ad080d01861108061036203b437d8395047d101e51e882907ee28ca045ca3b131a167c51f8a3910822434000832d04c20ee416181b509c60adc043860d01160d543fd8a3701aa117c1f58471146214e41e28a328117000401c8407133e28cc1b3808b055a03541f5449b947e00041a48a39147628fc5208841093628dc3fd860b0b3e2104520898d0832243401c84a112b2022c51944a1810e023451f8225036a0b0c1ce83b907ee28ca24dc3dd036a0b0c1dc8a3d089b01d4226444f8ff611b21fcc841089d03ae28680ea817b28fc05e83bc81cb039429a8a3080ab167c02a83f888db182c11241d383a628da17ac2f514720a1c51d422d845a28e21efc12907be31ca1fac3f50991118e2368463093636a2148c291147d127e11b8398892703e4151429189260a440f2449d89520c7a148c49d06c6067c1a48291049a28e224ec36307a605ea079c31501e612562c38178892712dc51c41638ff61afc0b143778a420ce41bb440d83d61032222c4d30a8d038e0a7868b1482143407141298252136c24e844504f511ee65e8a3308d20be41428cd509910ffe249851f12a10b6e5fe83d905b50b06264815b05c10a7e4ec807507fd074e3ee81d2852b28cc2ea89e50529038607084db093a111426c41e383c60a7a082c00b05be0c0411481048117022c51b404f8582013a231cdc5093d10866e284a086273714189430d88420c32224c4211b5d0ede1db830c88670edc6d7412b99ea04aa17cccf5097503c60788ccc817302e466542df81723332005c0b90015032606482de85c3032417042dd81923322094c12905b90b8e09482f881c3038416e409f813e0b8a096c12d14810e061c08a44823f027c08f441f889228fa006c00d147d0e560f5852c83970ce451f41af83962912032c897035d0116022846280ab019402a438183320c7214fc301053d041626f8104853f0a7c08242c181c20be20fac42b002a115c0fa41918172002c666830080eb26ec4e182c100ea0f8c0c88a3908bd01d61c082c1138626ec58e807508be28e203aca330a9617543eb807487030b0451b83a914710d4e265843285b328cc2ea82d885830b04518842885830f8c51889af1382270c51f8b1d112e225421c8a3905820c142c2823d146608bc21385d50fca045c1d68a4107020b4c16180d5044212cc23d42c19462270c4dd8897112a28dc1a982c0840704e4101422f94661f942ea8379072a08ba20ac339083d100e4ee841081bf269c4d180de840713e410142e782fa28c2166c217146101b651e89d9105201b20f6c0e70599015e02b82c4821b0394154401189c207b426b400d802200340a9810c852f135c20a849b05cd016614b840301321f5c02c8494835f1d4c0d7454f836a0b0a1d5c3ab0c6114b60ee84ed146512ce51f842d08e1118e026846288cf368451d830d062212cc1db4215946a147c10a42bb8b260aea224c3d7066e05ea1efcc85052601ba14fc1e909bd08ce2338232836f23c40db406b813201ac073422391b614b2074ca39148a088c0f280e9148223fc224829e8207040c170405b8b26016a187ca310b0a0f7a186c30d061e126c6d6427b825209ea08cca4509820462066c0cd0975115622a8a3889ef13dc51f44e389c628ea037cc8d09b5019e033806f036114fe1228253149d0bf6520890105f914be07c843c85571afc36782ab14610fd622b83f4874b0e9426b450f81d2290411182ad11fe291451c84c1053d10664ad869703590a7e5188451146614fc14f42b992b20ae21d7c8ff146613c44ed850e8573256c1d0405780ae0ae2193c8ff08310b8e65e811e83eb11f40fa840a83af12dc1d7413f8a1a0c9c290850281df0a0407740e98446109451c4005819232f4170812903ae04fc51982e301d210ac205800503b1144e1e982c2884b1094522441b81f2152202ac07900a906ae64c8c9719d233ac215879f03550e462a4839103910186032864100c202c2157c283050229041a288ff058d0a866d484d7055e36da057c42b015d09ce13b8272815b02b4522429d81a2043a056ca3f112a02b41ce8a3907821f942ea81790b0a1102056ca39112a10e444b81a9015a28dc3a187d506a618643fd80f4815b10e451f81a911fe1a2c4ed830501b21f9425180ad03e212dc0968513054102b60568199055902b618285d50fca10e451f81a901aa036416183d3147606d444a8897070a05b44c6859f015a09642c2829d0c66088423f84a7083611c2289c8a7069d13a652284b7054504b60f8812c815f0a142058a35000611f4057436b83ba07ac1b543f5872e0fd40ec40eb81d6140a23aca3313ba17541684389844e27641c4832d14790a7e51886bf14661f5425b8451148213c434580e7053d10be2a68254878b14bc52042af89ae10bc4408db4839b23fc1bf8a408233291426a82ae821714a423a40099312)))) (q (q (ReplayFast.packedGroup 6 0x143c0a840f5819e28c422f8a3881db29041a38a3881d328f413c833b06ba0aca06fc4b707dd00d601a852a81b30fd417240cf83b628e45188490817b090c17240bb948227942438345069902de66a8d9f147637cc01784c91b260a846d484211bfe0bea008cd951b520042055c0ab013d007e675804519d1007600f801d04590136025804d05e902ae22b80048153362c03c40a7947a377c0e18480814b145c28140a193ee1192048c2971bcd023e1a48182805f3354017408d80d20a1427f4069899a01a2009c0130909022e26b842080d3335466e80690255022623481f508f5018e66a8063146901e66c98078805f13340174085899a13aa03cc44908c5018e65e838300c501de264849e80db28fc191845280d332f4264405781fe015a031c47b03ea11a2030c3b90669017e0dc8e8f04c9015e51e82810a1a0b2a028cd0101d233fa01fc2e105ca362c51c8497085e041a01cc22b00ea274201bc49708fa10ac116402f99ba11ea015ca45030e0df2013cd930865002651b874309d90006004800114820d1c51c402385ca07d40ce4007873a0ee41054001800200ac0048343147213041d78a308003001c51a8a3f0012000401b8039007e28dc017819903d602ec0a78539068628e425b8157147a0cb401183b90585008e51d859f004500966ca8270804706d451c8007146a00244868a3b1082008c0ca81ef017601440a782c5010e14e41a383291465008e51c8007146a28fc0048001005e009c51d8001001228fc0038a35005e06d451c802b10820cb40a883490046002451c80f908de28c4015800100c2001c51a8009147e28e407c846f1462151419681510056009407c80570721009602f8025043e0ebc0864025804a0572030c0ab075e0aa2011c2c5010e018451c8347121a000401184f1068a25444cf840080c328c40c28119001228e41a38a39003228fc196849b02a1009e51e80751052276415f81b5147e009c1eb8068804f28fc0048a3b068e2764414802b000e28d44868841068a009c20282c7012228c40588185023201dc0d6405f8012001c3528a39000228fc1968151147603e42378a31004600ac27883cc80af26b44d8828a804728d425a86bf02c2147c10f8022805728ec4c6802a80a303e429d4027931203e4000882914720d1c29d846f146210140178051004e059c1f240518a8a182c1ab8a05053100be51b8199030100ae0158a3900120d1c043890d068611442608a31078a28ca015ca3f1476210402b81b51472113451e832d0861001e51c800700ea28f421c89c3011226ec51f8009121a28ec1f8801907720b0c0da802b032a085c29c8051146100ae0008349146e182c0ef802e800f00240038a37033228fc51d8a3913f2243442084f3039e017c10b81f307ca14e45188257128e1a9415a814f076628f419683b904c2153c06c8047005603b412e824b0241017e0038a37147e28e4000834904c228f4414813307ee28ca003ca3900122434000860b000e1d3c3058a3f147628e40048019065a0ee413082c30ff206d4287802f01ca061407a87dd1461001e51e8829053e27645038a0509e6017c05e82bf00c227643ee840512aa07f41ab82d3051e0d443f7800680c328c4248405f832a14e4166805189e60f14519402f8ff2182c48688410572014430587f9057227e4486884103c2268c27981cf0802252c413802e80a328c4260836509fa0e7a017c699074100ae21a80468013002451b8a3900561d0c519402b946e111c2768a32804f28fc1e08518801328ec4c6859f00c600240ee81eb00a228d457686a1024a0b9a004ca3b147e21040048075011a10e451e83dd14720182004ca3b131a167c0368a3b147e00240138253048a00bc0da88f300be0ce420a837706e200ac51c8459074e153c10c83b5043612b2017c027048a094c0768a3b131a08ec2cf8009121a138c0928087147228c40be86a50d4224f40c680a103fe28fc19c8415044e00bc20084e90a120d4a036ca350d42200c0be8a391462117a031c51d001101861dc854e804f00244868001004e017c2718125010e28e404d8a3107d614e421283c51465009e51d898d0b3e1294013880302fa28c422f8a38804f129451f8009121a0004135821503f6056422e8349067210541138027147626342cf890d108213bc479808703060e442a48a39056e0984151839d0e2a28c40318a3d03e212dc52089d900da029c0e8402786e2009c1ba81b509c6021c51c8261054611cc15f8a3d08a20184520405f947e000402f8a410672026c1c483eb14720b5c2a7815f0772053c51e82fd0a7101861fe829a8013002411d800900c228fc51b860b14762104486833914661d0c06789ad137601e4164808f010a28f400c8a38810b28cc3eb874305b211d40bf852280f3021c22a8189073a0fda030c009147e02dc51c400980122904030805f146628dc3a184ed088e28e2030c009148228ec4c6859f147e00dc420816b121a000427182b7011a021c51c842501ca0ce403083eb01aa05440d4839d07ee28ca030c3950b3e263451b860b0ff601e411280df014a025c1ff820880bf000451c82d7033e1092004ca3b011628f403a8829131a28fc01b884102d624340308a3b147221044c684190b3e256402f8305146e182c3fd8009088e11b40db819280bf28fc19c808b147a) (q (ReplayFast.packedGroup 6 0x1d40058a3d007329140008a39014e28dc5228a3903320c7429c89d9084a11fc28a82211466291451c8a3703320c7401c87e50baa28d40f5810105a6161422040a789e62902052ca39148a12c40704075947228c451b845e80cf28dc0f58235014a0372005ca39146e08ec51f800b148228cc033802f03760aac06a847080cf28e451b845f146100be51c8a450a6612dc1f681090fca0ce451d817d0b3e28d40f58521081a140c000816d147a089c11e85d5094601d404c81170a9e0a6c033822105a20b4c2c283c8801728dc51f800b037603543068a3904a60e7421d8a3d056623fc4ec8075146628f41a78a39148a1a2c1458115068a096c23084828017340451c8a37047632140f78be717fa0f6402782e305be0acc149812709be07e40058a3f0672291470e8df31476367c519818102fa1f943458a3519aa00bc47f846b13b605dc0e183f107720034124840d0c1a153c72d8321197a0a5c6c580b70732108c0b3845f18e2067401b82171bf60fcc0b08279029604bc02f8e83057a099473680a7064a128c10d80ba82ef28dc11d82b31466291451f833913b6000403d40ff871e05647038e09072637ec47480fe80f728f451987e502da08f425180ad0baa1a2c51d859f131a110411882450d8201ec0bb8066856728c451b8a3908bd095e3268632849337cc0e18249050e095a024cddd009101de1c781591c0e38241c98dfb11d20c2c03b80be8563377451e8be717fa0f6407d41fb9be605140fd844284a728fc19c829e8493367c1298d8b073107d6520873b13b6092420741b194720a5402b8268807f00dc0fa803e817b28ec05f80111b6e013405e40918c9606c2012c02501210aae19f8272855328fc1e98a3d067201d414f8131073a0262150c3f3018e07ee1c9838d03f60bb20d9cdf307e6031c7038e09071a0bb447280af037101261508049036500466cf80108543377451e83f309ea06ce6cf81b31475026604c841c853f144c51f410984b22b84084429b9476025c41d82b70a9d05de08b854e80cf28ec03380b1012e05da14cc2651d050a5e51985cf00ce08c2059c2f103720bb204fc0b3009e00bc04f8d01019e3212147c49501290a2e3f284a2842f362c10b424b8386092a0abc1571479069e306823d0266069a108c2111479055e41588e5057d010e2a48157148100d6021803480fb28cc3a1807c80df0b8c03781ac81973a24065426f9d1209ba13ece8904f90a1674380ca84f33a1c13742719cc639ca132ce6105ed053e747814e82973a3c0a5415d89f6057212ec31302b906f60de815c84af13ec18b425386260c5a125c3130631049e2668126842f0a5c6f440f581ea28ca0e9c1d3146d023e0478a3e842b085451f405380a628ca104c21703d903e626980f88207082451f40138582040a007c00f0025060609d81808487137c0f18180834f28f44f2848e807f367c01f8a3a80d728f40d3806a83a729143058a390ff6074c0d186cf048628c2089c73b0f1a044a07aca3114821a2c3f28a3908a20d9c1a580f4806f367c0ce8037037103d607a8174847f28dc11f408f885a023a01fc03f0371003651f80d50019091e39d853c848b16141bc422d912e1342027c04f0359076647281d90459061e19b81e6813b0f5c26082ad031e061c144809d00e1055e518868b072214141e381568487130415641c9948a28fc0e483f1064a0d2211fca4509aa066416a4233876608cc11e84a28473077413340538b9e014a116c0af020d08ae6f981c3071d08965f38bfd07b20b82053cdf3014d087e26982aa800b00140fb809e84370fac29c41198232337201ac04b0e7600d20d5c2e50356067201ac6a1100600d2109c1f9148103765278213077608e406e40a58a0e0292080c60d0c16040210cc1c3041d03e607c837a842f2f9c5fe81ef0581085651e80ef06c20822105c64d07f5066e0cc80e5033508261dc84c483fb193439082ba83af02e400541b18bc206c20bdc1d7033e0f4c1b1817b04e60d22092c363024907ee0ec810683e7275425741ed97ce07b2083cbe717fa041a0f7cbe705b507461c981d083db2ff41ec8102802300446f341959cda39742468a4107d2097c1f98e871cc239745208e6d04be06520f0c60d0265077e1f584248393067c0e441d1871a07620e2c41f00e1064e743819280c30c8c03040ed947e0c8c076410787b2041a0b5ce6302d5011e47f898d100627e4023418d9d0e06320dccd8b020d06360658e83031906de15881ec83670fcc063839305d60bb20bec6a1131a167c401817c835b0b8c1ef41959ce6064e0b382ce8073277439d89f90071063613e8189828604ba06cc0af01b100460088a3880df01bc094415b9d0e09f2070c4cf07dd01be0ad806e809f03840ad804e830b050c09741838662059c0d28e6c82c339840b041819b160eda0bfc2f31d0904f609e832e82d704f473c416788120cba0b0c4091cf1057e7008e1482bb37fc18d41599bfe3852005c00b0601053e75c833281973ae406541439d72050a096c4b7025903be0778a3c80c7018c5194125895628da079c39d01e504862228a448193032408cc12905b9037e26a80de809f013c26d410d837a0c6207fc3a51bcd00fe1cb803e81eb161c12340ed82a2143a03ec9dd00f9033e51f80ed01ea1d0c06784271479033e51c80cf0646) (ReplayFast.packedGroup 6 0x175465e800b1be62f9c5208e5b01ee0c846808203004a37ec0af80c90846058401f404d948a28fc5198a3d13ba17541c380d106c604cc0b78094805303bc518802903b500c651c806c8053291401480ef146205f40cc8031147228fc19183b900c20fc42a7860d041601345208346809b291451c831d14661cec3f289db00a60d141b38342809303bc518804902f9007600880bf003a013406c406b827a012e13c8285031100fe03780d71cda069410940399b1600fa014c0ef18e200c45188a3901da00e40778a310526291451c8031147e03bc5188a331b16367c5f382e3197a02e4638812903d203b468084df146a018421f8cd50706022423580b70486092470e8423026a0e641ec822517fa070c6f9802907e637ec01b8c85033208fc070804a8073377c5198a3517ce28e451f8061087e32f40948cd50706340404482e3017207a426f80a90456090c6cf846b04923874211813507b208945fe8323038637cc01483f31bf6004401182e5190a065c0b98038809739b4078403799aa28d40118037042d00a60058a3900de39b40e480290896396c73f80da809303bc5188074806328cc51e89dd0baa03bc51887e5148a28fc018828d02820a740688363022e05bc1474031948a28e40778a31147a00c414a880302fa29040cd84b7055900c65f380ef18e204a4519843f05c632f405c81e914620a4c042808d03ae28f46c58137076e0f645fe8a391c3a002c21485d51bba1f946f98cd5013e02a40de8049006223fc48683811cba00a411e8c851cda017c07480eb037e09b4025840a806303bc51882931c3a01246f98be718e204a4519843f05c632f405c81e9010a02340eb8a3d1b1604dc1db8ddd07b22ff404f80a9037a367c1cc800b147201ac72e8321005239b40748e7f1d02122c4b68255078602fc1c78126805328e452284b7146a28fc2168529055a0a8c0d0819f07d60d8c22d84590996079c047810b01360dd40ff8029077e09ac018853e80d703bc5188293147e387452280491be62f9c6388129146610fc1718cbd017207a4042808d03ae28f46c58137076e37741ec8bfd013e02a40de8cd5044a28d46cf84790b3e263400589dd0baa1f9451c80f70d1609a405682391a0208c405b8423026a01ac4d580bd1472291425b8a3101be10b429482ad05460fb40cf83eb06c6116412c82010692026c1ba8133014902f6736832701d60b940ce840b027e3212035c00b147a02b46cf83991c3a27742ea8ddd1be628e44e7850b03e627c405e806b1bf6051c51c8a45096e037c4a283ed0e29051e736806f01d60fcc1728e07071a055c057413f8202128a024cdf317ce03bc6388129146610fc1718cbd017207a4042808d03ae28c451e8d8b026e0edc6ee83d917fa027c05481bd19aa367c23c85d5001628e45208e5b03f203dc1908d01016e108c0b380f1029e39b4097823f0286321413c819d00920582093c423097e01ba06dc16101ad029e13883310196029c06d411582d602ee19880ba81af04f406b4071831e0a24038827281ff28e422f40ef946628e40778a370fae1d0c0d1844681e3367c23c800b1be628e45208e5b03f203a42468ddd04f209240a18321025e0cac0a740ef948a062c51c84c1055903ae6ee80111bf6057c2118147009201be2738331029e04bc0a1827904de01bc15e40e99b3e11e41cc80a904ba0c84195814f025e050c13c848d01fe108a070c4251471010651f83d30fca28e452285d509820a7c0988117093a0102024cddd002237ec02440dd946e1d0c29b40d7829e09e40c240d58016182c28087d70e86225424c40c9997a28cc6f983f3018e381c7048393071a07641764057997a015c51940bb84e2032c09780a7828609f4741806f02fd029610881570161017e2c3825680b32914000853080af0fcc0e881b2806728e421d8a3d0baa1f94154400b947200cc21d8a3f04a6045c0dd833907a604c40058a3d146617544d189bd13760c7c12d8057148a28e41a4819f084a2904213835880af016451b403380be00cc0678a328073029451c8a4506860dcc25e838a806700e451987e5147e0ce451c8a450016268c02f8057146e002c4de805f007207ac0198a45146e066451c8427084a2902019ca3d1bbe04fc0198a4080af28d403a8a3d1bbe038c1dc8033082e015c520407594720a541a38a4080df07e472e406780de03c202fc0390016011e4db89bd1346017c51c8047146e117a02fc1db148a000451987e51476263451f8339147208ec017859f148203d4345826900f605242e483b9070a153c084820101620abc25382a6807328c401c804794661f5c3a181d31472117a01cca39146e28c422f400b801628cc3eb8a390c161d0c22387cd0ff5002e51b800b06de28dc51f8a39014e0fc406b8103077201d400583390072377c0198a410a1a03bc074835f01d500ce51c8a45147e28dc1f88a3301c61f9451d833904760ee42a7860d033214e405d81f9148a28fc51c8a3703320fc40528103079e0f5451d833904760ee42a7860d03862f9c1718bfd07b2013c16f8d011c3a37cc0f58521081a019c1e585031cb628cc65e8c71006607a4121843f0192104c26f851b01120c84054822b0846059c0e78e6d091a09e40a5812f00be3a0c15e83f31bf600441728225008e335205dca3504161cec0d881f4814f))) (q (ReplayFast.packedGroup 6 0x1c40186a11466002c01a873b13f200a451d8a3f07a628e4522843b0a5e073451e89dd0baa272421c82c302620e74293809300fe0884058805b0755001e51e8ddd003e28c463885d50226109c0f184df0fca0a4c6c58a411cba0c4400a83690406009c03c8025092e05ec039815d1bf60bb4736838f05e20c840a283f30229000e64281ef1c3a28fc5f382e317fa0f6402782df197a07a45198191147229140148a3b050e36840058df3146a33541c18013025604ec2338003018a11f411b800718e231cc26087e503b610ec51e8ddd003e175400a80a9037a0b946c584e500e601dc01282ed05e2108c6fd80c702d604d405d8e6d0761001e0148da117ce2ff41ec804f197a33541c182e305be07a464281ef002604ac51a800308fa08dc235854d0036005c0c8813b08ce38745198a39148a28ec1438df304da131c045815d001233546428a35000611f42a68a33000e28dc3eb874303a500265208e5d01fa0c840048e1d147e0f645fe8a39005228ec143800b1be629145f3843b02f628f46ee801f1cda02fc1958dfb02b2015c2118048801328dc67f80090876087c6ee8e6d1b16023a01dca39148a00a451d800b146e002421d86cf0d961b3451e831d07c6100a003c1f91be600a46d08be717fa0f640278cbd07060b8c16f81e903de004c095823708d6064409d8467147228ec143826d098e022c0ae8e1d147e10ec51e8ddd003e02fc0dc8dfb05da056402b8443026a001c6c580fa800f04f45228a3f005228ec0058a3902d60a1405d812f1cda050c0bd807080072f9c1718bfd07b2013c16f8cbd03d2064466a8383190a07bc009812b027600a42338a351c3a28fc5198a3914760a1c6d0800b1be6291400187e502da076c21d8a3d1bba007c2ea80631b1602a41cc81bd017e37ec0ac8423026a005401d8a33005228ec51c81db087628f451f801f1bba05b451a8041000e014a020c1f9147e1f940058029147628e421d8a3d0baa00546ee8e1d1be60e8c10683f305ca139417682f102d601aa01dca411cba05ec736848d0076001c029403b874608341f982e5017613942404007947200a451d8307147a17544ee8a3f00820cf400340158b0e128c0f08178800f28e452284c1029a00ec141800680072f9c1718bfd07b2013c16f8cbd03d2064466a8383190a07bc009812b027600a42338e1d147e28cc51c8a3b050e36840058df3148a28c46398005087628f46ee80a9037a007c0d584c7017e37ec0ac8057084604d40288061147200a451d8a31002a28cc5f38bfd087628f41ec8da1147e007c6398e1d19aa37746428df3050e001465e81ef002606ac26380bf1bf6015c027838305c60b7c0f4812b0152056421181910276119c0de813500a214bc03a8003001623fc5198029147628e421d8a3d0baa377452284c11c3a37cc0a6803b09ca0e7428882ed137226a42938e6d00fe139c04180ba80eb00a46d08be7190a2ff466a83d918e600140278cbd07060b8c16f81e903de004c0958a3b147210ec6ee80a91be60e8c1c781910276119c0de8e1d084604d451e8a3114660a1c0d584c7017e37ec02b83a3001600a451d8a390876377470e8df309ca0bb4178816b007d01865208e5d02f60584736818301760af4065812f028609f47418e7f1d0225ac244896d010202bc1e180b280a328dc3eb874303a5007e5198a3d0baa27740148a3b1a02014403e860b0fae0f9c0998098802b2f9c6428bfd19aa0f64639800514620b8c02782df197a07a40c8838303de004c095813b0052119c70e8a3f146628e451d82871b42002c6f98a4501ba10ec51e8ddd039a01840548d01037a06ac26380bf1bf6056402b8423026a026c0018015013e026c00a8df3005236845f38c8517fa33541ec8c73000a013c65e838305c60b7c0f481ef002604ac51d8a39001628cc06e843b1bba02a41438a31148a073451e80611a0206ac26380bf1bf605640c8813b08ce06f470e8423026a015c0fc809500ea0f0c00f8d8b0561027e5208e5d02f6058473680a7057a064c73f8e8112d625b420580730165026e6f980291b422f9c6428bfd19aa0f646398005009e32f41c182e305be07a40f78013025628ec51c800b1466037421d8ddd01520a1c5188a45147e073451e80611a0206ac26380bf1bf605640c8813b08ce06f470e8423026a015c1d18095148239740bd81611cda065405382bd03ee0bc40c982ed01fa10ac0dc40959be600a46d08be7190a2ff466a83d918e600140278cbd07060b8c16f81e903de004c0958a3b1472002c51980dd087637740548287146229140e68a3d00c234040d584c7017e37ec0ac81910276119c0de8e1d084604d402b81f900ea0bc427282ec80eb04f40b58285014e04bc7368143097201c60ad8e5b053100ae51f8a45147200ac0388074811f0f645f38bfd023211a40058df3004a37ec0af81fb026a0a84037408d947e0e1c0924085947a17540d34075884a28e2030c00b045a0352024c48d057a0632014c0ef1462076c0148a39087628f401480ef0092017651f8a33147a17546ee8a310fca014c0a0829d009a045c2c3805d03f9014e518829318e229140298c8503320bfa029cdf31466362c5f382e3197a02e409481e9087e01a41ec8bfd013e009c0eb8137061a28e4143807902ba33545228e1d05222ff45198d8b07b2) (q (ReplayFast.packedGroup 6 0x28c4009898d0b3e00442a18021014623fc1ed83ed1cba097c0848006802328e451f83b9148a000c51d88f3050212dc422898d0222167c34b82b70a86028c18485410c1a0042009ca39068d00461918150801728e422f4009800a28e400a8a45096e004a003c263197a2f9c0d6838305c602e40f48c851b3e28ec0048ddf000a28cc0018bfd023607b40f78d0102560be46c5824308f202a41cc824b0642001c2118219001600445188c730355005600a8a331472117c51887e5148a290447f8a3b000627dc002898d06f60c9c00b80e50342067c1008155090a02c430688f30121005e5198a4114621a2c3f28a39148a23fc4ed8003055a14e407a812d02ea16141e4808709dd005652088ff1466276c0028003148a28e422f8a310fca1a2c009845101ea04b40ba85850792021c27740139472291451f800d055a0a8c0d0819f07d611640a98340800300040028a390a1a002400182148017367c0448399003900060028a390876004c51f8005147229141308a4114660cb44ed800b01c60ee416181b50c1a00645228001000602d452088ff147621143f28091131a167c02c8385056e0c3c12080e6802728e422f400b947228c422f4009800a28e421d8003000a28e45228a3f001a002408180e106460db412683ea8013000c4fb888f147621141118009085228cc4ee87e5000a28e45228a3f001a0ee42ea8a410d1623fc118847f046607c40058a3908bd002e29c80e507d609d40db4009946228e422f4005946600140048a3d148a28fc068800b0342067c0e2400b8006291451c831d02de0282004c23b000b28cc0028009001629140cc81ae8017000c51e888f13ee29140cc85d5147228ec4228223001628e41d4400b863a28c405084c30fca077451a810100be002c1cd853880170d1c51c4009800a0dbc0018a3d111e000c52280051466048c1b58101147623cc048898d108a0c0c1278a39147a17541a38a4113ca10dc0048a310fca1a2c02f8231068a02c4022869702d2071c1b940099472117a002ca33001229040028015147a1f945228a3f0006223c4ee8a39096e175424981e507da0a8c0cf810900160d8c009401580122904518837e802728fc51c8a45096e0e741d683d104ee0d22005c003092a0592004cddd000628cc6c58be705c632f405c83d917fa013c0f48a3d001228c414a8c8503de0a4c0348c71023e01e413f813919aa048c2ea87e504ce002c10384770046009410789e5111e10dc21481d7026e0edc0868005147e38742118135002639b403783f305de041c042805f0815004e0018a3d016a28e4522812109a6010a005c005001229145198a31147a28e400180b511fe10a400580f909d2010a005ca3d13ca00ca004ca3908bd00160048013000600246c58d9f197a2f9c1ec8bfd009e28ec1818cd507060b8c05c81e9190a082409581d7026e0edc2cf88f3131a211415b8a33024628f413f85d51bba002c5188c710fca0a4c133800508ee02a41cc8039006e0434177820f028a04d45198a3d0baa28c43f289e50d1608c400181230472099c522859f131a211413f8a3913ee223c4de8223012e387407383f3007e058472d84b7055a0fb40e0820105d20812009ce5d002628e41d44013946231c40018a3d04fe362c5f382e3197a02e41ec8bfd009e07a40eb813714760c0c66a8383190a082409583b71bba367c5198123000a02a408683990526167c479898d108a0adc4fb89dd111e088c04b8e1d02c60c846808039006e0bbc107814507e60584023803e801728e41d440098016290472e8003147a09fc6c58be705c632f405c83d917fa013c0f481d7026e28ec1818cd507063214104812b076e37746cf8a33024600246388a31015602a40868399147e167c479898d108a0adc0f789f713ba223c111809702c638746808321003a00e4177820f028a0fcc0b0802f007d002e0048a31147a000c10381cb147a28cc4f28a45000201ea004ca3908bd000e004800300610026004800b019e28ca005ca370026002c5194013946a005451a8003146e29140148a3b147200b40094015802e28c2005ca3d13f2277439d8003147229140148a3b001628fc1c38363053a0c744e44009805228ec0048a45002a0a440ed4017947e28f40148a3b00060f845228a370026094410e80d1053a06840b8804d146617540794015946200240018029147600aa009ca3f070e061c0464009947a002c52089d911fe000c51f80090026002400589f9147e28f452088ff00060a741238a32802728dc3a787f70822225c44a810f06b6034c3eb8a32801300a46d08a3914760a1c5f381ad05c6002467f810506223214033822909be28dc66a8a351c3a28fc52081f91cb6377451e8003001637cc5228a33197a01f42ea838301ee28c4639809d04f639b406680a9037a0c84195814f025e050c13c848d08460e3c0ac8e071c120e4c1e18dfb11d20c2c23e81d5017d002607f802900ba28ea003c48d02ce012a001ca33147229140148a3b001628fc1e98003019e137451b843b033228f418e89dd000e27e439d8065139210e444a82c302620e74117846f1461001e51980291476000c0678a37148a13740148a3b147210ec21e805c8007387451f8be705c62ff41ec804f05be32f40f48a33147200a451d82871b42002c6f98a45190a000c39d803b0876) (ReplayFast.packedGroup 3 0xa33000628e400287d70e86111c00081a2800b000451b4003948a000c51f8005051228e426082ac8007000c51b8a3914621afc3ea8a3f000628dc3fd8525077900165228a39000a28fc1e08003146e033c16184f7036a1fec2238009007a130420d8549054a047451d859f000d00260018a3714721fec0028a310e860302003c4a700a9001651f83c1000628dc30c81a8800728fc06183bd147100060008005087628e2000c001002a00145228a39001e00340ef40018002000c51d8302800300040028a3900d900060018a3b11e600247368cd5146a001451c80150502291425b8845000228fc70e83b90016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800400100000008000a000000004000004008004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800400100000008000a000000004000004008004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800400100000008000a000000004000004008004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 87, 98, 122, 157, 159, 175, 204, 218, 231, 234, 243] 0x804800400100000008000a000000004000004008004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
