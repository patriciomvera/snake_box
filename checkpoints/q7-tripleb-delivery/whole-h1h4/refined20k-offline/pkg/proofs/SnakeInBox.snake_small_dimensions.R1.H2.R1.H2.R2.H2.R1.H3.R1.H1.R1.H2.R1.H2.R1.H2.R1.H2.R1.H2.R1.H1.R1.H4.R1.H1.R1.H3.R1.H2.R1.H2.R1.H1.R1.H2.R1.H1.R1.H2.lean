import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f478881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11b806)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xd65a5348)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758730c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1a631461883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xe25bd24e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10e1e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xc05792f0)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdcdb2362)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xe75c7250)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12581a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0xe45c1380)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1d9)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045f8b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xdfdb824c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd2d9e33a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xea5cd252)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb956b236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0x110197) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x120890)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1f63cc5d8b3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b448831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf37c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7506a)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11e88c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101bf) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12689c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd159b244)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc59893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x129822)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11d80a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xdbdb035e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e2d459833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe65c5250)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10d1ef)) (.fork (leaf 0x14227c48821) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11f88e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2023045c8a1) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe0dba24c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1171a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xd4da2246)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e2844f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8569236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227448821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc8589310)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe37a)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc157b2f4)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdd5b3364)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122894)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14685c))) (.fork (.fork (leaf 0x13224444809) (leaf 0xe7dc8250)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d45683d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a452889) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xdb5af24a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x102159) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10616d) (leaf 0x121812)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2023045f8a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x123896)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb4561234)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19623445883) (leaf 0xeb5cf252)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x85)) (.fork (leaf 0x17e2e45b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x114197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10e1a1) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xca58d240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x11419b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1da394668c5)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xe3dc037e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 7 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101153) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f23c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1161bf) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b724c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10e195) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19226444809) (leaf 0xe95cb252)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xbf57723a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xdc5b1360)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1be36c6b8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xc6d8623e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286))) (.fork (.fork (leaf 0x10c177) (leaf 0x12781e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4246)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb6565234)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x148860))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xed5d3254)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e478881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb7d68236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141852))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822c456891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xe2dbe24e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc0d7a2f2)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x108175) (leaf 0xdd5b324a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1422741081d)) (.fork (leaf 0x1762cc5589b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xe75c738c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12589a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcbd9031e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de39c678c7)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102a03) (leaf 0x128820)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xdfdb836e)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b452825) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x123816)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x13623445883) (leaf 0xeadce252)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb9d6c236)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846e8d9)) (.fork (leaf 0x111197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625c49883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc9d8c240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x10f19b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ba354668c5)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456831) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc024e)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x79072)) (.fork (leaf 0x1722dc5a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc2d7e23c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1111e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x1121bf) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x143856))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1121dd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1298a2)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 30 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11d88a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xdc5b124a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe65c5388)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1101ef)) (.fork (leaf 0x1822844e899) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xc658523e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x202304588a1) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe0dba372)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xd55a3246)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f88f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xecdd2254)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb8d6a236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10d197) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x120810)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x17e2ec5b8b3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xe35bf24e)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x73066)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e80c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12681c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x15224444809) (leaf 0xe7dc838e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x121892)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1a233c668cb)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe5dc4250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f80e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b9370)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb4d62234)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2d452895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12a824)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbbd702de)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x202384688a1)) (.fork (leaf 0x115197) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x1422744d895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xe45c124e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a839) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xc357f2fc)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x118a2f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xdf5b736c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x111195) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbfd782ee)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10115f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xdcdb224a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xced96242)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1161ef)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xc758723e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x18e31461883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12789e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd5da4346)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb6d66234)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xeddd4254)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20541d543b1844a089c13343a187421fcc1d5c819051507ae0f5826680b7016c2fd43a9818a031c14143a59362288a1d1c7a50f5209d21d0ca210fde07fc3f9439b872a0e6610e821904cd0e560f682fc8443088c1108266846f0a6c11b822f00a50e4e7588ec085c30b84685438d85c234221c5c2e11a0d0e261708d04870f0b8468142bd857a30821c2c2bd183d0e0e15e8c1c86fb0af460d4379857a3062082c10518250dde0828c1086eb04146074373820a30321b6c10518150b161628bf486d70b145f94369858a2fc21b3c2c517dd0d961628bec86ab002c5f2435385b22e321a8c2d917150d3e16c8b88868b0b645c3433f858e2daa166c2cd16b50c9e1668b58859f0b3c5a642db859e2d2a161cb3d05b60b0c597432585b62caa190ca0d0aed0c7e50884848637284421141d3941e074a079ca0b01e50c664c884650c090c3651389b10dea23ba185c1e706810bfe3d38a2285fb09ec13542f98a6a14dc51b42e199fe000468042df97ee15cc5fc42d180b2014a165cb6316ca0b262338a1a858b2fa414e8bea820b301c60481039432040c0828a1d0b06289a160cbf714d22fe215fcc23024b049450c42bd982a0a8c60b40998972026450f40b597aa2f4c5d38a62815b02b45df400b80162f3c5df82bb00160b5416c8bcf016a2df45c68b9f00160b641638bcf016a2f445da8bb7174e2e6c5c582df16f50aee5c88a61172502d65df8b7314ae2dd2005c2e1016a0b645c782d517020b445b882cd16c20afc15e82c1058a0b2415d800b1d7e3af4578400b80162bfa15dc2bb16190b261648b16858b0b1459242c185822cd215ec2bd16890afe1658b52816b0b6416a82c7059a0b3c5d18ba517222e4c5c68b7d16fe2dcc5b68b5b169a02d416182bf165a2cbc5948b1d01e22c6a05acb3d166e02d2170c2d905aa0b1c5dc8bbb174e0b745cf8b8d16fe0b7e5b58b6314a62d9216ecba7172229745c942db85b62c641488b1a85b70afc58e42d997060a7c5c242d5858e0b445b742c785aa0b6416382c3057e2cfc5a08b39165a2cbc5948b1d01d62c6a16cc2cf169d0b561668b5c85a30b4416782cb16a10b461668b5e859f2d1c0018b48859b2d5414d8b5685970af41638b42857b0b0415e8b3285830b141608b22858b0b241628b1485930b241658ebd1d762bba165c00b15f90b2615d8b0a858f0af41618b30857b0b0415e8b2085830b141608b12858b0b141638ebb1d722bb2163c00b15f50b1615d8b0885870af415f8b1e857b0b0415e8b1085830b041618eb91d6e2baa161c00b15f10b0615d8b06857f0af458782bf05823ad47598ae68583002c57a42bf85762c0a15ec2bd057e3adc75a8ae8857f002c57b42bd960a0aee5078b008017282c579400980122a7400542b980122a6c00542ab80122a6400542a780122a5c00542a580122a3c0054007801229e40054005800a291c00342a3800a2914003429f800a290c0034003800a29040034001800228fc001429d800228f4001429b800228ec0014291800228e4001428b942228345194283941e282c5184275941a284451742679416283c516426380162824004426180162814004425b801627fc004425593f2002a129c9f50015093e4f9800a846b27ac005423393d2002a116c9c9001508ae4e2800a841f270c005420b928a002a103c88d00150816445800a84071c2c00342018e0e001a0ffc703000d07e6380800683eb1bf400341e38df6001a0f0c6f9000d077e366800283bb1b2c00141db8d92000a0ecc6c30005075e360800283a31afc00141cd8d76002a0e5c6b90015071e35b800a838b1ad400541c38d66002a0e0c6b1001506fe2cd8006837b166400341ad8b2e001a0d5c595000d06a62c98006834f164400341a58b1a001a0d1c58b000d06862c48006833f155400141998aa6000a0c8c54f000506362518006830b12840034183893e001a0c0c49d000d05de24d800682e312640034165892e001a0aec495000d056e249800682a31244003413f88a2000a09ac44b000504c62208006823f10fc003411d887a001a08dc43b000d046621c8006822f10dc0034113886a001a088c433000d043e2188006821b10bc003410b87fe000a084c3fb0005041e1fc800281fb0fdc00140f187e6000a075c3f1000503a600383ef0009039e00383ed0009039600383eb0009038e00383e90009038600383e70009037e00383e50009037600183e30001030e00183e1000102ce00183df000102c600183dd000102be00183db000102a600183d90001029e1b68008814b0da4004409f83c6001204ec1df000902460ed800480fb0764002407b83ae001203cc1ab000101de0d4800080eb06840004073833e0022038c10d000901be085800480db0424002406b820e001202fc0e9000101460738000809f0394000404d80fa0012025c07b0009012603c8004808f01dc002404580ea0012021c073000901060388004807f01bc002403d80da001201dc06b000900e60288000806f013c000403580960002019c047000100b60208004805700f40024027806e0012012c035000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x288a2c2c67b143d114e2fd8a1a87bb0f7451143698536114a1a7c67d143d0b3e3398a1e857700241eb408786d2021c5ee80b517a62f545ef852d177e2f0c5d682cf172202645c940878b0a0d3c5df82bb0b0a021c1678baf172a0d1429c82cb064e0b6c2ab8325164e292c59442bb974e2eb415d82ce810f2e440438b928b33370425e8dc28b2f287c34584ca8b2b286c23289910ae617ea04ac0950126099a143c28710a209b22c9c5c90755164651186f507b5163e0908a188b1b104c234458b93b2275c13445898566099a2abc55716750d3e1a78bc6887710ec742458788763a0a2c2c34f17910b2e1658b668a7314e45bb45839436118c2bbca1b0c5617fa109cd6f042635c22bacca90c5e32aa2b8ca1b0c5215ac301456f943628dc16c862d0bfd15b66e0881b1b8515a61cc827f04e1159e1458563800a0a0a2adcce50336338a2acccb7197232a46558c9d14ee3252298cd6f0f2635c2267c619143910061348a5b04e50d7e342867486ab24d41af8a2686a30404184433f837208ea0b5c1b9144100fe50e816b02ce0c2401f8502860b118c43182dd877e14c414542d99316261c51b42d5944a26444ca8a2103720b92163c817102628da162ca1d08fe0f9a0cdc19b1431055e0ac815704cd0b06125881b14410af651282af06920b92082c305144d02b61488400815728742bf86290c39002e1608559057a04141668c05058a0d4419f800b058e0b5416c8be517a62f9c5c882dd01562e4c5ea8b65099d02ae5b58b7f015a2e445e98b73015502b65c68b7b17162e845da80ad17950cfe19f8b9b06aa02d45d8435186aa02d41a88bb5179a002c5f34559857e30b2160cc41187e156461782c08ab30b346008377070a0dae15f8c2a859b0dac2ac834f179a0b341a88bb68ab32f8c1a78bc7177e2f845ea8a6517a50d3e1668bb317620b74167c2c3172d0b36161833f17390b0e1a785590ab60b3416785570585156e1658b688ab314e45bc4557966e00c459c455599e2001c67945539a56001469645519a721c5469d454f9be20a646f9454d944a39541a68e568877289421d454b9d420ae475143539d5200247554351867e2e841a9853905aa2df219fc3510a960b2c19f454b8a722dea15fc2bf143e168c61145499446347437b8d1e82cf059c50e4547944a0aa40f8453996e601a45ba453797a62f542a2853f051514d61458533853e0a0a206c40d0b7114c636c87568a5f217c42d8a368a4718ac31483be836700040f481b28a4306d411d41b3836606ba28fc45f0c0914763008a1a8a3738e41958e3a863b38e418e8e3a8a33145c31f84048a2f190432283be8a2b32a46558649143514264bc8adb130105b60b68a1c861728a41ad830a824b04942d18a1e8a0f149c14545058dea203a018c0311431140e18984f7862a0a0a27ac7ef1441138e1cb82af071d0fce511880f07e62012270c53d146d07360e68207146d0d361a68a2889bf16a42d584e489bb151c2a48a3689b7116c27344d98b8e170c51b44cd8b8a172c51b43ef8f8a0fba265ca1f0b3e19d221dce7f1d0210ec4c98a2089930efc14586d10ea9130e50f869d0cf113063458674897b20ac412828a896b18e451b44b1920e243451b44ad9362059440744ab883225e2253c8091445128e1df875089433174639449f88e6187a24eca270b02125a24dc80f155a202224cc7f71441111e4078aaf10190ff622383fd09c9075e51186d103ae0a2c23b88048307060c0bb84e486630cc451a4497944e26cc1e2842191e62b4c47b419f833e1082227c18f018110be50e842f089e1882244c79d0911125673482a71cd5124e4e989fa87e705941f944919c7238ec48889130515122629588908893288c37a89b1089112160c980c089070a2c36c87f68903295405d447984da2a2413444719b22369a237cdfd054a37fa235ce8b08d511b63118a1c886310c474a446b88623a4a222c44514410ffe4d589a7146d077e0ef83fe88d31a2c25484e883c707840f1874c837706ec5124467936615fc47744578ee61d943a8445593a626ac35089fa88a316cc0d385b0888f0604223444f835a06a42d74447888e0a2a21cc9b10871113625384528897219c42c826a889310644024447888208043a64445847e29fc120444183020fda21fc28b077e1c3c3688752887b38e418b8e3a887739fc1cf8e8088731bd440244378eba1da43a844358e9e2b5c3a64433904e28da218ce8f05563a42217c1a1034616ba20cc7bf0831109e3c789230ea1108e09f8274884306442d844198f7a09d220bc18303520a2a202c78d0f1e28da1ffc19904e90ff60c283bf051607fc3a643fb935226b451b43f985d229fc17543f783fe0a2a1faca23101a2b7c40343f384060a2a1f8c78115ae1dfa1d0c3a114410fbe3e1827480d301a450e848314450fb638783eb8da61d3a1f4c28b077e1b9c3c341f1944a0b94176806f06260a0a0f5c1f103d5016e02c805b132228820fac80503ea202a1f3ca1d136a18621f2c29d0aca15721f1c10106010f862de85c307550f7e51186f110090f764068ad510150f6e51189b10f4e20121ecca1b0f1a1e3c2fd86031316261c51b863f07ab18f41df43d38f062b4c3c343cb9322265411d43c5913e228413a43bf8f221e2c14543bb9446087c40289b0876710443c887528757) (ReplayFast.packedGroup 6 0xe7e4d2839f14411af608f811b09d105de22981770a391aee045808d04cd1ae634286b30cfd054e0aa81530c3118d62bf85ee8c470e5c3114617877e18d430b46b7859e2b042ec46b5881202b2210c421144d1ace2d0859f04e91ac620580ac8d5f0a2c1df86e90f111aae0918685024a0d3a354c3490c411a9e2368abf0bc91a4e1cf839712fd18fe0918125098118c61548a248c470e7c4bd462194e20d022c4c2b10b11187e0aa815304cd18760da81ae82771a6c34085d8827304e409d82828c370e5c1c7433f94420e7c5128a21073209ec19f439f873e289225dc4bb06d118660fd81fd04cd185e2028631077d0c2e1a48a2905520c2a305ce191c550e267068de90711180e6e28dd68c03366c6db45cf9b3636c22bccd751b11156e6a58d5e8aab352c6b245518aaa15422a9ccaf198515366578cc88a930d7c64c453599063262244cc83193d0b461688c72870f30d462742a5854a31221b9cc3518910c9e19386231b8d0c9e19386211b650c9e193861f1b390c9e193861d1b150c9e193855b1aed0c9e19385531ac10c9e244832706e60e1c68a44898a923532193c489064e186c66d448986f21864662437986da185c658436d86be182c64d435f86be180c642435f85a2180463a42d185a20de462f42d1854a0db462542bf8536004411082d0854b0d9415f8c36842f048c50f812906bd022642e82a50911014e14d808900b205340294215842e1e5c3cd82150a6911363df8459053611ec226449d816602bc24e42b98d260ae442f892d133e27b22a5c6af0af1123e444848e885b2224216442b927a10aa245c9c1091512564ee892085432774418419d93ba173a07bc19d01ed075615081d485870b0c31f42db85862f0c16d854d17b50d9616183650a962f1221dc495087518e624a86388aaf155c31c46a59c6e391a351ce351c8d1a8671b8e448d2b38d4722467d9c26389233dce131c4519e66f0838c8cef36fc6e946759b7a374a336cdbf1ba119a66de8dd08ccf36446d446659ad635fa331cd6d1afd195e6b68d808cab0e0c6ab42e1999e0b82329ccd105c119466538cba8c9b329465d4649994e32f2322cc7b191d002e0058c6a8c83002c634463f97860d92161c63f05862e6231fcb95175d0d4e74c8352870b3a5c1a943779d323a721b5ce971d39021e0438c52864b021c628400b810e002c62a42cd864a30e2043c63f06d60e141bb8087059a300a31fc325187918ee1928c3a86a73a6c1a944319d1a10c221dce7d087518e673d843a8b0f39e42c346379cee161a24ace530929155e72884948a9f39342ab45399c9614e21c6cdef07190e2e6f6838a88df37ac237854f1bed11be2378e028c4736bc310cd990c3f361c30ecd730ab735742a9c5491a910e0e68d838286fb34641be43759a2e0dd22a8cd1306e515261c385510aa634442a48d208aa7154c69745518aa234f2170cce105c10d9e66f8366868b33741a2455599b20c9a1c3c61b070e155466b855b19cd15562aa8cf48c37330430cccad0c2f325c305cc810c0731c4300cc5b06f3311c1b6c2bf18650d965ec82da857f153415f837906da2fec5eb8364857f0afc612454d9782152e5ca8baa85972ca41654393964e0b2a1a9c39306a6152c753435386a63aba1c9c3930a9a152c752454d86a63ab224ac4951cce153472e4495892a39c22abc5571cca153472d4557892a39ba29cc5391cc6153472c4539892a39b21c6c38d0a9e37ea1c6c46f1c0d0e2e1c5854f1bf10e2e2378e0487130e242a78df4871311bc700438387060e242a48d288713154c69b43838aa235121bec37d0706152469343838aa634d21bec5511a850dd61ba837d0a9234921bec5531a650dd62a88d4086e70dcc1ba85491a450dd62a98d3086e7154469f42e185c20dcc2ad8cee86e7155467e4367871a0d9c2ad8cec86cf155467d434587160d142ad8cea868b155467c432787120c9c2ad8ce8864f155467b4325864a0e0c0438bff06e90c9615f8c2885b70b6c1be837306ce2ff216dc2bf184d0b2e1a2853905960c9c16d83250aad0ad615a8a248bff397c1aa8e6083af220c51141d183a2075a176c0010e361bbc367416b944a26544c8816b05d90a6614c883304dd17f614d808100ce014a249c8751106021413840098012124a26dc4af09b511564d88a27136a26dc1f18a1c87af002422a436183361a9a149c36100120a4c1e383d6804f00ac01380c08bf313a455484ee8beb286c3018aab0c01120624080be83eb07d451143f987f228922f8c67d143d01fe14f807e86030c0451345ef8c4228722f6c61d143917ae2ff8a1a8bd317f450d45e78c06286a2f2c61f1439178e00386bc847708ec51045e180021b3a153c2a7129d177e47c8a268bbb23cc51342ab8556272a2edc0050e19176633c8a1e8baf19d450f44a5853e12922eac7f51441174e4068a228ba3201c51145bb901e288a2dac7f114410c7e034831e835f00040d745af8fe62882221c003088516b6152889085cb0b94512423d847a288211fc23f1441090e1218a2084830904510459d854616722d5c29b00a516a61768a2485c70b8c51242e985d22892173c2e714490bae1758a2486070c0c51343098612289a183c307144d04de09b8a188abb0a742ae416982d228721a0c3411451169e15c89ec8b47202c511459b900a))) (q (ReplayFast.packedGroup 6 0x2f243dc99112fd21e64da897e90ef103c3aa486f8aca114a223c447144521b66ee838a90d7288c3d389b50b4515862b086290bcd21a617385a90ae60d342d848079322201a05fc0bd149a02fa20ac4150cf521364268a230ada288242bcdc910a71fb46ec846e90a3315c0a48c588b27315c62c87830b25213e0de828a909b37041288dc290972f545e980d08e2f36e438b838a909310f42488a268c0735bc5438d708713180c1c4484384f62882167ca1f059e2acc2c2439f873e286a41fc47d0d9120f61d186d69077370408f8dc28fa328746498575193a32ca380c4130fa10c062a786e10e0101fe1d4807e81230c04048830884030d1c1004559997215646498c9c880f101c0564323864628d2198ce391c76146c19840839952190c65540818102020c13347f3862e0ccc513828312221fca41bcdcd1c8220d66ee8e31071620ce3708e1e906329ec11f482d88c20a2a40dca2706ba0c02407ca2706ba0c22406c4c7098a09d2405c0690b35202603484a6900f26d44c248059442090c528823c8983287c35984c08fff02c405487ff143d200e34e84ce90031a1c23284e68fff1a1435985d68ffb26444c247f793662612076c0ed14361a143fac99108a51fce001828a8de31bc42f0450590ea14123f8c0bb007a02da211c3c90729076e08581db08451f2e2988d788a4b09fc10f86de8a0f149428340cb879606e451240c98192032c51a47c587321c0a25fc4bf0b42107c35844b982fa0d3c25c479d90ba219451b474783761b942f045b594421f142da4393944a0e4c3ce46f987261d1a33cc3930df110563e58678871310543e583888a730e4c29c446f8f9611ba31dc2df0c75154639d855086eb1cec1ba437985be0b2c1bc8cc886fb1cec1be46558e761952192c2df06490b3616f82cc810f0b7c043454985be0b2c2a4436d85be0b2c1b642a585960b7c15247ef85960b7c1bc8cc285a30b7c16582d086cb0b7c1658364816b0b7c16580b486bf0b7c165835f193d191600586448aaf0e4c2ab443b872610ea31cc3930c71153e1c9854e8cfb105433e467b882a19ea1c5c7cb07150e363e58de307191fb620a8e0e8dc310547084359895e12cc13a42bb90ca169a0ddc6e1037628820cbc3b506b20a5c0cb83c705751cf639e8a22825b288413a87b30da613d2095c12b025a099a323c55918fa321a321c6470c860a2a3f0c6ef061d16be2da8acb0b5d1ece3d887b304e91f6e5388136842b35bc10a8d7083df049c51441e983d207bc13347d7936a25e23eaca23136a1f4e23b84a68ce7288413f84448a5b2f542968bd28987287c261869d158219ca3e8c6910b611f3616582df188a0b423e4c87510951dde3bb8a228427084c6b18d471a9d171662b85c48e7f10c431b846b0f911b96387871304e919063428a1a8bff075c43a847880170b7c32085ff188604f4372800a8bff0c94005413d827a30ba20aca291c120ad470542df85be286a1c9c5ff14510b2e165841507251cee39d873f14411f2e6f38de510cd1f2674f83528dcb0b3404346c58d8a288236ac08f0e051b3636886e50bc11b1e3668a1c83c307fc0f085ba8a4f149c20786c70a572a9c2744473943a11cc36a45298a5214ac51b47c5955212623e1c2c908ca11123ddc34d14490e460da83908f731d440fc874e8f6b286c348856502ed1ebe22981a90bd50e460e781ae823f027c12882828237047c08d84e4871f0e441c74731877e1cc23d6ca1d136618d2397c72f0ead1e8e3c887628c4b11fc31247a1875e0e3a031c06700a50156031805484030d0c51a41658b3608042dd816505151e7e51189b508fe166a3cece330d4a1be43ccce411c8610f47138e2c8f2b38b471e45e998ae051c62c449f988a0dca16dca1b0bd22ae42f542c3943a0efc291849e816b0b0c05a82da8f07315c2e08c5886331a4418c413d98ae04f462c477b88f609d224dc49b14450416513810515020c223bbc81908ea168a3b6c36b07091dae63f8c86861f1b4c2f0414d944e05a418483110a060c3c0b78a348297052c0a6826680ff019403f47698f062b443c24763882224bc36d475f8aca09d23accd971b3d1d3601481368e8f289c714843d0d2a38c472086f88e7f34340dd8d0e8e7b26c41db8a268e0b1c14511473b9a1a1b8468746f386221bca39cc5bb02ca166a399cca90c8632aa2afc55f0ab90b164da847f058a06942f2471b8c4e1c6a398c28b05ba1b64397caa30ea918d650e86290c6906ae0d5851c8e5715842ae472785160eac37388108e3b063c05b471b8c5a28da38ccdb91b99015602a85aa8e2f37346ee470d88fa09d2385c123143d1c261ad83408403288c37385bb04021e22382c7050756168a383c3bf05161b9c3c4470594462abc23b86ca8e0709fc13541198b6204642db47019c3e1bfe7188e408dfb0a5420046fb85820a0a37cc5570a9e10c431b836b08d60e12379c30f14691b8e315828a86af0d5c51346df84de2a0c13546dd990e3272310c62114511b6e3a88acb0ea51b5e22e83688dab18ac2f246cf834217d21abc30f06ae0c22366c62b08ee1792365ca2307560a2c37385ba8d7b103c3a886bd023e2a9c27646c988b20da2241ca2107420eac23184828d8f103c29384ec8d8b0eac14586d90ba91b0e0918a288d83218420984650d22139a35fc1231451) (q (ReplayFast.packedGroup 6 0x25366bc88f89297367c6da48ff90c223fa4a4ccc7068a353a4a3c91d1c75229e4368dc9114d25164368920906f35ec33481f9082a368c34a8db9106d250e2508c88914f214c4534941894214d249ec57f122610823b6c76d127714e449cc58708d524d61ff8984906f20dc33c492f800a14da495ce1b1b6a215a494ccc70689249e06d8a34924b152410449218d2a20cc37fc6ff0cf124761998335050523fe1df88fe8e0f0eac383828b077e2b4436c85da8a2f062405d43d58a2e0f5248dc685143524660eb87068d5309d42bcc47b0d51156e2ad8578922f1b4c3784915903216ba486c99112f5241e23c85ae920b32a40ba8caa913709fc36042e99446220444d41878b520ba41cf8186920715ac2dc49018a0e17e23e9ca2310321f4a275c9110bb5045e08b84ea90ab219c42a826a86d311f41b448f3896e23ca45cc43b0b0e22e247fc6db081e0b721d3c29f05150e3e1d3838e91fb043c27248df9216243c51b47978f2e0a2a46cc4b10bb522e6218846b0ed9182e7138e2d0c1518de31b846a914f237c45c47c191be236445342cb91b231bc3e082ca85c3236446f82e08727237c1c947cd98de1f043e646f991be1be233cc8df0cf115e646c857886f31f0463783788ccf2364333447191b211c22a4c7c118de15221b6c7c118de0db2152c7c105491fbe3e08c6f0fdd0b463e08c6f05a102d63e080b4894331bc250435f98de1f041af464598de1912005cc6f001631ec648443191be10c2235c8df08d523e646c8d8c91ef31bc63c45d598de31da0fcc8d91b1d046e08d83ab051607e42ea45198dea177a1eac51907aa101247ac4a90a0e13c2479c29504d123c61358a5f04e523be14a809704d11b8e31486e28173019405c41878ae6114a067c187019e21f2476c09504d11cfe46f86390e7d239e0038a348a9b15341a248e388220a2a301c6031ab5237e51188df144e3a1c4de8e8891bf3a1c1db8e8891b3360c46c8d8314461eac6c248d99442087c6c245599946156246bc5030fe20a3c14b86f291a3286c3c58791077e233622f88cb0c5d188e1cb839f0c462b944bf462f89d62a8427741bf81320a5423c41ab837e06aa0bac62f02ea2872465c453082e17aa323ca1d192a328432348c981ae02e2015c02b05050c066e68300918f20cc71842899942230465b8cca80470a2401142bd944a06e415e42098aa61542011c02304110b8e0dc82e282e732a40b98caa918b09c4542826e91870a54042826c91770a540428270915728a415783c906a108a6114826890871b843db87a7108609c2434c85910ce09ca1b2c3650f832e445c980988e77322464e88aa8a5b1a5c6b3430190da0c02237c27f010a09ba1b2c365016a14b45df428d8242049c1d84279851a09e41364391944a0a0c0db81f086cf0d146598cc6864f15dc3e040478476011c12142df9442119445d42cb872211bc16f873b05960c9c6ed434587220d12170c3910c92328c1708cb70caa332c332836708e21a5c3348d67082a35ec34a8d8f10d219e22a8c3910aa123061c883668ca70e4432948bf87220b8245ec9b512f122ee510899109e922e641e83931c36385a444ca1b08ca222245bc8610826139a45ac9910f4e25f2459c9d70f6e25e23b5ccb70ab215d43b548b1877e0b7420886da869b0d3417282b5856a28a2321c643143522be62b85c918b1205651186e7102a111a3cdcd6f0f3635c2455ccb518fa14d2427c119109e16da454c015001e0ec2453c3911c4e12246598cc7068a353c6b18d791b1a367c6da8dc910a620f471886a50a6a154c2a8855b0af2173c1c48e1d1c5a390c2a7843b08621db423585870a72182e71f8e170c15224671c8e3b1226224222dca2914de116a451c5b9154616da2b9c5731435227650d845d08a5226e3bb86ca87430e84510482d800a0a2a1eeca230756194423b83dc80df01bc2d443a1905a0e823fbc9d70fed22662c0855c912f1b844bc4895873e0e5c4c04893824628622a0c543081e139229dc53b0a8212421c8ccd50722334a043c087188a3132448ce390fe638ea447c4b30d691c261e4824184361c0a03ec11d051501ee03d807d0481027604f809d04810f8e51383af07c5116e15b87088103020415f436988b60da2446ca230b362b642e8488b908a1c54135488994362644348886e804b0094015813690d3368c40fce411b7238c46e6886d10651f063d7828a8cff12a433f43df94461ef41ef4433903e10ca37bc6f714451bae37a8a228dc31f04511465194460eac14586eb0b7519263288649195232ac6508c9514ee324a0b8c4e902e2139a33ec0990bad05360a68a1c8cf721a4512403f807e289a1c6c38d0cf90dd61c6867a868b0d141ba4325864a3192043c08718cd19f6370867c907b1b84710438388de37146ed437d86fa1cec1c18d588fdb0df46aa469786fa354a237c46f0fd90e2e6ef838a876f288c4df83b714390e4650d869680ff02cc41e401f803e01fa19fc991067d07ce0f98219072115862b08a1a900f1e9c40347e18e1e1f82162c2c5143922161a48a28827704ec50f46a988ba12ea1a8ca2903da1aa2191ca27075e0d4215fc00d057d0c7671c8e3b063a0c8a3f9c3350fe516be2d78a208fb71f6c50c46b78d6e287a441c5650b3e1572185c30b145117162e28c58870f18ec1c3487d80ca) (ReplayFast.packedGroup 6 0x32651380a305522892051c4610dc2275c0fb89dd06c6049450881151446032405180c91446065437a8881097e0ed41ed40a3852a021446186f5144626c44e989cf01461a1450d4195915a288c06489b1116a286a051ca230826028c22880bf13de2022064c8ad03ee27741b1811508c2288c36183411422049437089d713a6273c0f7802f052a02144618279050a06544b18955144a0d0c2178085052a00bc5138363019110be34580a30176066c2f884d50826241c21789ee832b07dc461808504f20d8c5118341144a0a140428295005e289c1b183430a9603260ca819301921fbc188807713fd152e50e89b5116a286a0f7c1f713ba0d8c08a81ef08c2048451183991422049437086fd12aa283c20988611436114447a80e309050c86452854b06411bf645689dd024a11844e989cf141e1b841b181f7022a07bc0908a2307322844209845113de1bf44a885af08ca286a37ec8b51435118645684610dfa0ad451189b1116a286a37ec461144e0aa4512446193ba07dc37e88f30d160d8c0928a11022a289442f88b70826218423084510b6617e408e828b0db210d237ec9dd13ae1bf250ac991090522b645689d6942728740c987ee93df205c4f748f58d0a119420988f4915b22b4112822713d51f4e51189bb0fa522b60fb89dd052a09a404c86fd0d82286a2a5c54b115928463dd8340941f1a1450d490189521a2c22889008b6f286c2b585b7035a17d24dfc56b137d28362c0888292031a2c48049d99322278205cc0b913b114264d88508941721842098434940b1a2c502467f8d1619fa504ca270202203a503c3590c7d28161ac85d694070504141485f93ba0d42149c85f05252806376874693df204c1d5841113dd26262e986f708a9169e2058450876b11ec1e24293939e26242d34195876a065414948f588a223d24ffca2702020c1a4bbc977016d27f634584a90be11f4609187d10d551e565138e29087a1e524fdc2ab146d27e63dd83408d530e8c35449e9824e27a2175c57305d527de2df82c682cf28740c98166893f127c09e894e93eb1a642c249f381f6203a4f8c1410fb527be26c85b28dfb07dc37e4167943a0ebc080816693db1a142eb449f870e127c2ea46f1878a1bc2082ca2701f60c54082455f8afa157a4f5c1ef13d103460688e388fdf049c0908267012a1fba476c29511d927a60908266842300bc14a8793042125c615783408b8f171c26c811d02620b1c4b849e78d0a19f24f2c7a71445278e44f87e093c325fc572897a90fb031443e467d8bae2ad42c2417f82fe19f24efccb3118127761e88a28865b2f545e980d70659153605a8bbf05590cb6425832d0a99265e50e89bb132d268e34b89a293b7219c4784409896610224ecc0d705051a9e3538a1c93ab1a642f749d188fe17921c6c8f71b7237341c6435586aa28a20fccd7b03f1273610485751435272e50d85490aea08222adcd5b0a62156a3e8cab70b090a0614088f08b6b321c3e843a18b6a0e824cec399133916d636c85b48d13218416f4377939e1a242c2435386ee0d4a47cc5a315a2129a3e0c069017d0e2642683888a9b23e45ea43458a9a1f041a2491588c624524e4c3bf0d5e10741e9438d90da0e324e3c7ed1acd27160aa85fc938706b4145446d955e11b24e0cbd509ba2f4a4dfc6e30be914663718604870b289c4d8851886d70dac1c249b7934236e24d7c7d11251102643084091001269e56887d2934b02d41b949a39ace26866bd88f6933f36ac2e7499d84f623c24cdc0670b5526666a388be930736ec6e649718a5e16b245fc5550a622532235ce3d08d5194e40c85d286d312bc1b440818022004c040437d8ca60df2333c8bf06f919563298654886322fc32a437788620dda1b5c43106d507e60fc866692a707e46d248f783f2368a192c32511ed021e04388f69183333446045d598c6175208dc11b144119ee4b8867a91e7026447941bf92a6287a054c4b7037d01fe054807e803f007400f4747818603743a348a5856a2292156c983143d07ce15681f2897f1c4c25f498d824228620e9c6f703a50c862b9832081e715cc07948a78cda10544534551931a1542180cdb90601229e6cf8dbb1b9a18044534517843611ba064c0c90a2e28d24cbc5811005248610d827f0dbd1b3e0d286ce89d713ac14548df91be38ea401ca1d08fe200a0e4ce27144e24820d7c1c9035d1fbe03380b68daf11f436b432f8fde1542196c32f065a0a0a4a3c9471c7103464858e3a8173034405c4995997e24a24baccb30a99252665a894889c338e471d890f1c76124429d890b09c11cee4ba873a932736ac6da437984360bf21a2c3790689263e50e85810bd925166e689448dff1a5437f44a1894212224c6cc7d0fdd22e62a785391171260e254869d12a525de0cd85848df320cc37c49758f8232ca4b9c27b04e11db6218876c8b0f2f5406b8bd288d710ec29c84310b0e0ddc235835292e325c4512492b9b3e24ac1c949718b52299c17349218922385c49049278db21e2c3aa48f997a6036449347c18aea32522a9c5530aa114ce71c8e3b09220cd41998532871b0e343e0479b832602da18dc0310635154e4a085528f2f35bc6b8879b0f2d045e08b84e68fe7244c3f947cb8f9623e24b5cd631299259e151828292c3332c46049538d0e17624a7cc610ba9)))) (q (q (ReplayFast.packedGroup 6 0x25c6360869108ca2ac4082452594520d244b840718aea020c50e800302e60a0a024c7a70a4a2882015c071005500f601e804902d10e9e3c183a70bd1294e0a785b5943631f42da48f991f2288a528c599000612aa527ca1b132211942f54a4d944a06dc189818694971b1c1df4a4192461e7250bc05700c216aa48fc28f04ee231222dc79107a50dbe1cf836f1301100e51481f708b502b6201841b01590c3e372830e8cf3367c6dd8677082a1a5448f86788b87170c2214a05936225e24fec56b0b8216e24d3c853133f267c6e5486b944611dc40c89b50f4e269c43541eb83d627ca4f5c53b0e7d17e635985b080fb17e40b8807c910f28a403b43d79266221c1eb49bd942e1d5a3d9c7b312191cee2eb8124876f0edc51389bd14451ad638986b48dd7104c34584f089c70f24271404584f60112192c32518ae021c1668c2f14e631621dcca1d144626d41dc45c78b86171a1a2c34514350e86510886107410f6e14a81d70dd60fc2168c2d10e7502be05783da91eb0b4447a49e780ee28a24f2ca05143d278e4f58a288de3030c378463390ea290212dc25b0c65119e2338a268c17182c513497b824628a20f7c1ef145124de4f38a1e84f309e450c491793fa287a36bc7a90dad245648a8a2086ef0ddc50f46898d1228823d2c7a5122d1ec61aa89368bdf260456f897a8447088c4f2446d943a11b42f7454b8336152a0f1c92d03c505fe4ee817e8cfb19f450f46fb8f62278a1b4c7a906d115e63d485788533219c14c44ab8df63702010c0b101ba26c425540178036005c2f4401d804200742f442e3873e264416a8a2115220b8a37cca251c2e1be249ac2d9126929265148a6f0681291e51482b106a129162b68d970b9d0a9e49882a693db1a1450d41d58546166207ac1d501e90e961d285ba90e7287c35989ec8113207443980889177186438443ef83ee22ea126c24d08890136258828a808b1a14433827f1462104c1ac83ef0ea100ee022803b02d10106026804102d1290e13e82770de529060eb808511891bee6e1884d0df528fe16085e8947b01a42e846d5879e1b5251dc68b082616c251cca25059201742818186946725bc73945778aee286a30ec5890c3928c62b28700813b0f3c04e4a2f897a284c1df4a2d852a00bc3f848ef944a0aa437983f8813b07dc477407b813a01ec1834a2b944209fc02c823a8a4f149c1454a1795421d4a509c4770ba115de22f8576941f288c4dd84771119280e3b480eb0db527fe04c84b704e122ee13f88ba93f7015c4f449f394520d244f8c2af0c41279602c89c49367288c43a89b10dea1edc39c4977936625f24aac9dd068125466dd8677082a1a542ab83530c6e153c48fce411c6220cc436891d9326373a483c5f909de13a416488670475063e0cd818f059d24064108829146d0c2e2cf830a91eb1cec49448df944621d422348b794361a1426248ad944e0a0c28189f2914b202c06048779b96214a3fac2c90c82114a282c505144501ae035806d0fb513163fa8a1a87df05c41df42ed898e13141e2827507de0bb20bac739077d007e0ba801e90632884418823c893f18ec50c8c45189a127a40dcc870c8e328c3b548118076010411e480984d202623cdc46510c21fe239dc3650c7631344a78c8906be1cec50d46398a9e18e2162ca1d0d3a0b123b8cbd50a911d3e3c88876868b0db41a2432f992a0cba39fc8df1c711cf6440847510211c76033879a8dfb0ad4157897c89b7218426d46338c66185a346cd470ab519fe48e891e8c7318e439f863713ba0daa305c2b7103517a662b8c59143217a4501454b80d2143c05b45098552289c2c844fd8436225a142c2d913f502e60fb80a8811f026404785f080ef07dc03b8285143602e415a890d0f4e288a05cc285143601dc05c89e513b102e650d80770172085a0e7c6b313cd02e650d8685039e119408284a9052a02641428a1b144a01dc1b180b914450416430841309c902e60178a2713221e9c43c887b143a0edc08081930902041404880b8839f02645138a1b050a289403b836309fa28740808a230f4e21ec39e8455020a02440e78509143601dc361812513cd142601783a9090a019c4f444fd850a286c4c8807713ca21e4511449980ca140a148c29107890776430841309321b4c0ee4499895e1a2c3598359033216c20eec1dd0e9d0e2671e860b0712251a230c3c50a1110be43388f080df01bc17243db878a22621dac71d12ed0c862b58518861722842ae4285879201dc1424293896e18fa142c28d11e618fa13cc0f913e1084634e867e83df004400a89ea83c71a3414940c98d7609aa051c783115e0a2a03bc077056a03244568a23136222d450d40778192028c34588ad08c21b844e989cf03ee27741b1812514221b0c08a8121144626c4512885f082611444f781e3005e0a5437a85bb094e01a40f78077012a02dc0cd82110be2228444f83588423288c4d888b5143507be10887710db50326051868b115a118437089d3139e07dc4ee8363144e289409282a9061604540938123024228441cc841310c2288c22885b113de078c0178295019207bc4aa81990b5e126423286d3064107be45a8a1a83c7218420989fd0b1a240427e84f903c60fd2064c455136a01dc50940a38192028c15a88ad144626c445a8a1a832b0b344a78c451899) (q (ReplayFast.packedGroup 6 0x4a4450855e83ff0efc31087bb0dd21d440ff88e2865f0a7451480110c32289451186f50132275c335864f1176288450c896f13a6273c45082af0792288c310834b0f76157c4f783a503ae0a342c5432793d22862176c933001106a605d81d71149042e4e6832e802306a414d86e50021016e34189ee8023089c0d4829b02160f14511801114421e9c4208a1b0ffa193c02d41a9835212ca110ca1b0d0a15ac2fa81ad0b7106a614d83c5044e00445108a230352193c3d282751436016e2b28a0d00b6271450e41a985360f14511801114421e9c42087fd14350206017871c802329f404c80110e2a1c4412040119446020443a8a230dea020414d84c7078a288c3db8223143a1fdc02c800d002208841d287e3143628743fb839f04fe08ec0dd82ed14190206514800d0022088453e829b1446210404c892104fe1bd43198223143a06a4034847701020dc450d83271436287407e83f104160f4c499878d077e148c31a864b0d320b645434327878a2a2c50641a9844628740068011044209fc5148a2314fa026449086330dea0a6c42083df0b3617444af8327044628640068011044209fc5148a2314fa026449086330b221bd442085d1143a1f1402c829b0b020f9c2f686590c961a7c0c680af03520efc07583d30f1212744988203144a0a2c339810d02220454267892d0b650c9e13a80fd07a61e443c58a8f0afe0efc0c681810d4e192c1934a8f943a17b42918a1a95170a6c1e286f504ea10643d2874714552a1e2b5851c94fb0f2451443c191a6176a13ec3c104fa09ba519c867107209ba4e4c7bb082610d24cfc3bf0e5d246e2a2853f0e6123963c188af0e6123863dd862091bf00a424248d58df609d2420c9b114451ade1e489dd13b1062e0cd818b0d6d1a3e34785e2901728640a3874c8f8f048c50c474d9432064c3a646f181ba106437847578b6615cc3dd82e48dd31eec1a487568b6b365c300899e8227044c3bf44c3943e12a426144ad882605c220fc1d71446112437a84190959100e434858c85fb0044006839905f90e4e2018a268153287c05486870bad08d6430874e840b024c40585aa81d7286411a871503ee0efc1c980eb150e0a6c38a81f703da0efc47288e111aa0f4c4748ad3040a106c20f85b505361f1c3f082751106286a2daca230b7616d41d1441f8e5e1b4c13a888314350e4e3c486f5144508d60918a1e840b0a2c36c85db0756288a075ca1910822a1c00881fd14420e6414d8a2505521c540fb83bf11ca238450c83d3006203ac19c8115024a08141df88e511c20f4c4e4841f11d22b4c511829b072609d44418a1a840b024c0c98067034a121438e8a1b004e095c3428a230dea1e2447482050dea012c281823508360a2c00286e8840b11141648057149a140c37440eb9432048c0fb8715144a0aa454380eb0672286408a8125040a2b4c474829b077e239447083d314460e4c13a8883143521060918a1e8dd30a0c036c06d07f116d64418a1a8abb2754001811e872728843de88eb0d9a1d1c172828b0ae60434088868b0b7108d61fc85730aba09d420c874711d616a2107c573123616e2102c3bf0f121bd451140eb950e289438a81f7077e0f4c20d828b0d5e365c0f681f70a62356c6a38cbf143a1c541e9841f177e02d424f8c93188a0c946468ca10ed6258434b8d671af623dc0058649086219942388e49126224cc37480eb083603f447288d51432287400881fd14420e646cb81ed03ee14c46ad8d470e2a286c2da82170d5624a434c8d4f1ac625346cf8dbb0cee24741028a8503fe385c1ba820f1082237a107c1ff1b86375443688331b5607846da8dc910a6386c1c98a32840b1d4c3aa85db046a219c10289d5041e29f42228a8985920b6a543ca1903f627a2475c39f072e25f2472c8e511d61e22267c3f5099e1a64480423f847e08f443381bb0ea9275625e8a2291c3238446e878891b7045451448d591b623543c4452b943a019c0a9816684b7287412d89d5080913b629584ec8c8703a43214a838296266a540c7a710f527464da89d094ff206c4b0473d90321cf2533c15d063d07560ea84aa8cc7299c6e0465784fe032230bc6570cc6180c6b344b598fa206a1b9c36506e5096e3c7878d04b612d430b499583f607f44ca48378d2e19946b38471106d100630c8400932b055c4ca861f0b69294e626894e846725844608a53197d083e1198205041e28da04ec6e10f6e027253ec69f0e3529ee02c85aa94f3068c0de842094ef328465b496b9ab614c44b542118d6608421d3c8af074d29ce2cf855e94df119427845dd8a0e29b217dc2b502060bec2ee445b883a116a536c68714c5239e6e08dc3048e239c480411382261e22535c7150f0d18962b6875883631a7431241af836206ba534cc7d0689299e4808dc28ac705cc2b1808287d721841f54a65913e1bbc3a34a6388be18ba464c02911911cde41185da8e6b1cdc39a85b0925f212c3c1892f0bd1298622c84e694bf0e7c1cb85ee94bb167c5184a5b878a281252cc4130b6121be4378a1a93ef0f844fb403f943a040401f49b98dea26e449985de834b064c08087da834306840d241a7834e06b4302429382460a4c50f41a5834a1472038c90500e1073e0e78a1e84171dfc105878694af049c50c4525945207b42924a55824628a230dc21b0c35) (ReplayFast.packedGroup 6 0x86c1d88a21053a2352004ca290132288c00884af096612dc254800912de19c465f865d12b207b46a387150792392402483c5177e37545598ba71082029c0788a29002212dc0a98099144612bc25984a9001225bc51282af07920e3c3388cbf13a6273c4ac81fb03fa1c547248049078a2efc6ea8ab3174e21041cb84e30f420eb405281fb03fa0a7413380670b560b2443740a584ea1b3453287a50802365c1c280a504ce04d40338a170b5615dc3f982c9092e183c2f54135992a28940f685311a8e07ec0fe87151ab60d9431d8087001636ac511826700ce16ac63e82c919161ebc2f584530c9214dc1ea857308620b9424f834706961eec1a18647190e30bc473896108261f3409a85b30ea214540e381ca81e3288425984af0df609d4232800912b22acc07881910bf503c625984af0df609d41e283e4814f287464986350d8e055c0538a25072e07b41df82af0e2a0f241e280eb03ae0a6407882750d9a29943d2828b0802000c20785030ea220443dd82e50ae6114c164823d009602fc50c40a7814e05646ad853106ca18ec043800b0aea193421886651b2e11c47138e17144a36ac36685370516000c24f8c8d194232dc4b086971ace35ec47b8db90cee10541978c45185e22bc4e588f51aa2156c45f8da10b9e16d448e838b10a620cc70d8e310f3238b4352854f08760dac49c83890a71056613a8a0c82af28740538a2081e30f1450640a7896612bc37d8275078a2832052ca2902422862004c4b7071a012425784b309522acc420809902b202945148a230e2a12bc25983c502b209d43d28049083229944208985071a086c512839703f607f437a8ab30952026400480a702ae0b3c50d8699130e262c2028a1904c20b641f0893103ae1e1401883b5006a263430c40a79082288c0248009002212cc38a84af02b209d43788419145229941e28985071a086c5128397055e07ec0fe83c90dea2acc04c84e31436261c4c580a7067228a2053c2e50b520bcc49e804f04ce029c34c80f102462862053c385039624d45118871040a07441648540814b286c50e8a251452086c0a984e3075a0abc1e4838f072e1e84511871504ea1bc41e287a508322994366898503f607f44c3898b08020e140528a230dea24cc43f842b1371029624e8263000e091c0eb827d04de09dc1008a3505ca01bc05280a706560ca4210804f0206099c3a6848c848f288c20c827514ca289437a83c508920e9439c831f090e0a84417824704020b9403785730aba0cbc52c8a790e8616e224eca230832101449a82611431123650b82828857244c0b24401882619ea130ca2308321c5437a826110e211241d283d300d22404018824304ae0ed2004c9330d3e21fc00443859262242c1c241cb94461bd442e829902ca24cc1f04159871a28a455984b3095e02640ac81cb03f607f414e82670436019c0a9842a8397287450d83c51419056625784b3078a21044c281590802288c37a884102b2166c51481fb03fa0a74133815300ce072a200c401143510ae4af85ab059221ba200ca1d131e17cc44c41599452012425784b3078a2acc25488411436100442084af09660f144c28a2903f607f414e8267013201a450d898b130e1c540248a2303ae21fc43881cb02b205541678a1d0a96160434c803104b628dc4988768880310042be872a8803288c37a87390e2a0efc19783d30826159450685b9063e0444246842b06350f862028a3712621e220e5ca2907920264008838d0436288c438887f0532210425784b3078a26140fd81fd053a099c50d898b03da1c5455985ab0592286c2098565084e13942f381cb12690e3625984af14420f144208a230f4e1ff450d41eb83ae02fa08dca230dea1ce4510865102361e040c6c10d11f904fe0a987a0809301241e48a28826b1a5c30b84710cd2359c6bd838c81e325641674049945207dc47988a9044e278c50c4011893a07ac5148a25055e288c37a83c9002202642638a190a0a04d437087b70f7a04fc4af80490f4e076c20c86b3144203c407e827f0c661e1c1f0864108a20efc0c681810bd50f861fa89ed08a20efc0ae81510bd504d60088a290792289415784c7143214144998931093a07ac51186f5108210040eb83a50b3604d432085230df6078c16382750d660f8407885b28a47288c51284c7126224cc37a840103ae0e9432081eb1082166c09a86e50e7228841cb827f0436148c078841104ea0f1453286cd100a08ec145882114360b242b587af0bce18f416c45239442289451184c70dea10040eb864103d60d5451483c90a4a21042cd81350dca1ce400882af1432141424e80990a4611440924523877e1d4441c8121117510060088a29079228640f589e9051a0484000880d080114161aa89f903f627a2263ca290022286426389e8899f166c0b281350dc9131e420801114520f2451186f503d602642678001002a22a4406840103ae131c1ed44cf8dc21edc02487a703b6106451080fd04fe18cc3bf44c78b3603f409a8274893b28a408a8a18865f045450c41eb91420a7451480111446210404c832f03d622ec51087a70ffa286a1f3c3f10c4204343dd843480b70abc4988933024a188408a82c70f76016a0f5ca19053a28a40088619144a0abc51183c910821edc4d98505108e20e41f381eb03fd0596089816487cf))) (q (q (ReplayFast.packedGroup 6 0xe5c50d8a1f07921a1c16d8a19056e0f2404c84a905d60e0c50e42db86aa2594253849b00d20b6c175809313d10d5650f8a190c7d0bae51189b50faa111c253828b03ae0a640348003081e02fc3a885450f7613942a382c9047f012c11f42db9432295c28a4181871628841cb82cb0f8e287c50d824714461bb43de863b0e1e185c51383c90bc225a44b6895d05d6288c3de863b0e1e1bb42f0895d12da0e2c51082cb0f8e287c12383c905b6075c43a85171432286c34381d7082616d41df88d1030a060404c8a3309c90b6e51187bd0c761c3c37685e112d20e2c16587c7048e185c513859b0e7205941df83550f0e0efc38787bd0dda178450c872f10ce286c50f868512ba25b400080b10186143426487bb07661d4c25e831b088a10a416487f509160b6c2d2831f0c121612264ca1b143e0adc342806914420f241a081fd025214542c286090a3a17ac2b982c907f215c422242eb8b76075c43a85170d0e190450d868714461ef4376870f0bc225a42dd887503ae257415b83c9013228cc404874f05e204fc50e87d5077e132414584d30bb6114c18b82ea8c83234450c85b58e5e0a6404c82168ae30c542ae438b9436091c31d870f14461ef436989910f360eac3c888610e5d0b2e000822713d22862123c7c70c76288c37687bd0c2e000406185b512ba0c3c3a38a210436365c1cf8cbf143e385c6d585311a8e289c15b83c91ab6286c63e8a191c92083c61787830d0a0b340ca8087190e091c40d866512c211c429689a11b7219dc1c58c450f06286c3998c7d1442086c6cb839f054636ac51185311a8e289c21e82b71c520f246ad86430ae22efc16489a50796128413f8367174e353c6b1894d1b3e24741ba869505960e0c649438b943a0e2c3d045b58f8e287c3228a18871705544f443838c821e82165c9a51b2e14c46a38a27087a38a46ad894104121a342e785b5071620cc7188e410a9e10ec1b589390a721e5470d83830596161c2554645841e286c2b586850a3a06b409488a28c87288c440879e8c7722ac50c46179432236c31d8a190c2e190c532870f0dde227c2f08a250df628841cb821b055e0f24000812313d204a450f8a2b001218fc209868b12b2191422887bb05ca15cc45181ad0a39191620989070e1e19143dd874105ca12b42b984c9023a228a322c413120e104c38786ef01620374251886710b20a64396826f0f0e107c087843e894712b425146438162037420c8a228c83295c30f463b944a22ac50c461794320004090809484fb216413e41bf8d3e06fa181ca2706062a54183460f87920322094c12914310d6e0fb835b12a9180e3de87d68bf712a431f8a188beb26944a045558aaa22fc2468d9f1c5225422eac9a1091a16c63018d628b57353c4368d631066253449544219a8e10844d088bf114d08061008a3507860d022c8c12314310af62b98a25072e0af2249c0b3018627921b2c3650baa31141b9426d83ae124c546826c87cf31f41f38a1a8b0331144d243e786ce0f9c2ba8c95128115de4a7813d0169158e20c8a0487ff0b641ff89808a9b250409e838c827304e41418141114514d622c84af09cd148e51184750ca5145650e861f02cd1416514807689c70ec432344c78556209c411828a893f32744ef40b5816a175462289a4893b26944a142478c8a091a130c3ad076219240ff8260892f0eb41d886490c8e098201fc03f144d12366be88f6891335f44a944879af6254a21cc7ed0c2d10ae3f68d6888471a5c30b44218d2e35a21feccb511810f9e65a8928864b0c9464543b5864a3232005c3250015021e0438c8a8763021c64643ad810e002a1c7c7cd09110e363e68534870f1f34644436586ca0e1a1c4c3650c7502d605a8386827f2a1409f423f906208fa168c2d114d10e1609487d0801b0034541430f81ba0c3a171c2e314490d16168834484ef09dc50f40f190ba03c2176c9ab05d90bc61a489c8841f0454514407980f201d417885a881df03bc107436d822a28a21a3c93d144d06960d28a18868702c4378432b9372289a194c11514510bce070864285431d2c3a485b084fb1c443e4427789661ffa0e3c4391445056665f8c45064a287464981590a9a199c24f81c684c71efc41f42478c92091a130c9610ccd091e53f8666838f071c4b04205816a18ea0ffca1d192615d453b41d1920a005c4578562815f02cc2cf8565015d072e20c87d6838f3234650876a82b3324c50e800b0c9a19242ba8c7f1915055e51186f5074904d650d84650989042e1b6810a8237385c33684150e2e1be2078c78d0a7a16b2040c3cf13ba0b3a02dc1f71185012614a8080801328a450c8129001100463a88791077e0ff4253815b02a21392004ca29001222a411383268013004425784b3078a03c42af80a71442288c3d3800914520f2402486f5096e2acc4208099101221540eb83a50e72194451282af00b622ac50c405b83c6286402d83e70fba046a078ca23014e28843d384af09660f143f08274814f002451483c914461bd425784b3096e2acc04c821b084611e42ff826b10ce04d450d8a29014e0f2450c832f01e2188209ac419083e1b941d28a25055e04d41a58621143104d65128a290826286431081ff0f761142078c7bb1461029e1578a24814b067c4708a18801328a425784b303fa02940048a1a814b) (ReplayFast.packedGroup 6 0x11c215dc5150e3108b64968e49144626c437a86871c2e09f46ea8e7314521b746ad8c450c9e30bc4d284130a6236ac0058205189a15dc1da8649033600c407080e50e6615ac3c188490b72250c0e185c1037a06b42ac87db06320bec6cb83511a8e048c10b8655197e093c3328961077a11c429682e10cd2268471384151b7206946e689af0b550036511868714521b742098a5d0cf216cc22881c30752003434f82630dca103c06b822d043208744f4400d9452003410c821d13d108b6511827d11e207ec51189b10242085c04a89cf118a075c11541758d0e273c4c582ba81af21743c68750801b0ea4343841308a2297451486ef081e0af419e8a23014e09f46ea86871c2e36ac33c841308a2166429886dd1ab63114005864f040a31342bb83b50c92138c1d48d470caa19944d88a5d0dde018c6cb84710cd21054514840f057a07ec01885b30336287413c81c30e0215cc7248e730a2600341278661139e32fc2b889610a5a26846dc8dcd10da20cc37f8e27131a186404a83390fde019c1fc81d701820c4c116406394461b6c3d3876102e900360fe81fb0d4e175c090814b0c32285c0338063001a113c16480d6881f219c13f84a2875328a40f6835104f60acc15e812707310af6511827d11e108b61d4853f01d5078620986870e2a1c4431088f10f76219c13f8a5d0c75055e22c86e4814f28a436e84131446066c34380310de20af43dd8923144a0abc1cb81810c42055c04c84a9096612bc32c8359014e0a742b28a270c3216e4206852b03860c6c34f8425085a067449f87b103c215942bd81ad07ca257428e41e18b9a05040a38391053e24643f84157945204a451482bd0f76289415786210dba060434381570222106c451856504ea0a6c090861882af28a415e8a250f760abc31083970436085c4b784b714520af43dd8a25055e18840fd89e902421a1c2098a230de209f410b896f12b225941278031086e22ac1cb892d124602540f0857305ca0fe40dd84410436288c42e82990962219c511819b0d0e1bd40ab822d035212f43ce84dd0f86103c31744b1944e14ac18b86990e36131c3ce4441888205d43aa41e18d0e104c5148a230de209f415e821712de25644b2824f144a1eec1578621086e22ac4968923043616e40e181e11446217414c879d045a289c295871b0a3e131c14586e707e50786220817507ee1d5451381e10a5612c414544b78d3a14442858a1d038e04fc51344b188be1462220c03103ae1d8428b854b0eaa139c22088f887ef288c37a817502ae1ce41fb8754845b288c37a815707e608b426344378ad616e40d6821712b2147215eca290dba297415e83590302289215eca290252104c51486f10dba1a1c512818108a201141cb8701057a15cc10d821712ca25bc21b8a29144609f447881fb144a0abc20984b102420252258c8f1053205d43a981bb06720b9221bc457086e1d443b0816482eb1d740ba422b94461bd41f089870c5a131c258822b14260a2a06bc62f01ae14fc2b3427d896e09f2378c21b08261c543778a5d0f7627c451246ef8e221c3c38a86870dca0d6422c88f110ce09fc27346e994421e9c1c546dd944a28a451181f700ee28840908127073202e413e83630dba284415888ec8dbb288c3ba8a2903ee01dc5108121024e0e6405c827d0ece104c36e8127024207dc4ce46dd8ea2219c478427d93ae09f224cc9c7093226ba353c09902fa175a29dc3cf0cf914563ad853a89df1d943be8514807b2874032803d0181126663e8c86885f23cc21743bd89de1662109c9c704250436088810d077a1262352c36703a20f9a2f0cc950bc228722eacd4f0ba910be21784e68d2f250c49783868d172584211852d08e2046c4d08d6f0f2635c2341c705102a0c8233cc111021a16ca264c94309910a4e4eb82928ccf27542e844f18d0e043c08684f1081913be2df86628933043c277414d944e0e7c43c8693143a0edc0808a0909320532329c0650299193e5df8512877b17dc2dc40f781e603dc1de45d588561752278c45909e1192e2b588a28bc331f436e85e085b7218416d46459ce6365c6cf89511c2d190620c8a5a8c77298437244218d1a10822b8ce391c7603442b8890f0f39182612383be8087010c22243ed87da28c41ac43fd992a327450e89df07fa074463e89408bc30f9c0e883668b6b365c33c440d82221acc20645718e7e124422f853d0dd5150e087810d05b514fe29f8a6c8a771dd428acd711ab6268a277c10d09dd14362f3851d0592032a272cba70ee1006e03280c50181006600d80190752021446f427d8f6e09f2269c5650bcd123629d88490a861cfa109c9a104261232264cc9d07cd103e34c8a1d04450ece1218805047a0b24433868709cd0e2e50a8a208707212c2f4435583fe31fc40d42eb94520d8c52442db8d0e29ba165c685097e21bc13a42478a7e117c27241818c761c3c30b8a27056e000451187c7143e091c50d82cb071628841cb818103761b4416d8a190d0a0bac12884bd0006104428181290cf50bae5108805047a090c1648867082613940c283bf05161d4400187bb13f607c216dc63b03021b440dd838b0596091c3e3870f14461bb43de8617000228841cb8a27056e0f2450c82db077e1f5450e87a102aa27a216dca1914420e5c16d8a2b13d10b6e5138a191442)) (q (ReplayFast.packedGroup 6 0x38c141839f000a1ed414540c1834a2894154835d096610641ac80010fde27a414780670182009c039814d11de01ac1c840e3944a0aa413c880b0721010e03287f101820964021404b801a0f2451440438096010a006c00d022a28a206bc1f705d500565408d9708e239cc540811b1b2e2682009c015002607a44ce40cd903a0fd205dc1bb037226f2053c28b063e080c1fa407f8a3e0a2a006ca23033600c42098a29001a28844308a25014e196c32c81070b3e0ae436082db0746071427d8085019a030405d806903ae142403f83510d661b9421386ed111a174c12982c6814f288c00680639442218423284130d0e26443d384f50da6018c1c581110a86228c2b2835880c715ac0d385b8801b28a436e8d5b188a193c61789a50a6236ac511800b040a31342bb83b50c921a1c0538e7304fa37545128e17001a12cc257865d0cbe196465f806301c6000c08888af0cf2228c4a187bb0ae615942ac8e490832258452d837d144e38a433282a9087a0d441fc8d4706260c5441d807101e20b844da810880c7288c51480a7144a003432f8cbf0952196432e84af0966026413e8dd51ce61b746ad8c450c9e30bc4d284130a6236ac0058205189a15dc1da86490d0e00c418d8425085a0674356810d1c92018c72489230f76385c5128dd51ce6066c52d83c508c21b8420c8a5f1b2e0e542b2855f015e351c2dc8599143a138c24b81c30b9a09e44b0866506c2051c296847104aa14cc4d086691b7210546e6886d10661bfc713835d055227e41c8829f01d5018e51382a9087a0d446a384310cca035c51384130d0e15ac4fe85b9034a070c50e869f00c5035e2cc80f10aea26d408480d6821b288c51480a7144a003425784b30cba297420c8a5b144e10f44c683590cb2104c34384510b321b9432f8cbf013209f46ea8e730dba356c622864f0a6236ac1028c4d0aee0ed400581270736351c1f5843f1b2e039c0418e4901ad04265408d9681e3138c4b085e10a5a353c0fc8d6302362534244404d8896115a006ca290252288c053827d1baa39cc51486dd1ab6311432784130a6236ac1028c4d0aee0ed40058687001a289c154843d009a038c001810f022219e416d88a30f76365c2b98e4906a2048c1fc8d47197e0c4c18a883b00e2035a026c00d144e10f451482a91446029c13e8dd51ce61b746ad8c450c9e30bc4d285311b5608146268577076a002c02685750d321a7c031859901e2086410e89e881e339241a881e10246351c65f80d71b2e2184435873081af38a470b82e118fa321a031ca2705521a1c13e8dd51ce6104c622800b076a19242b5878308a218a472483510b72250c49683191a8e0ef42ac81231b2e195465f868a809b28a40068a270552066c018898d06ba1a1c51180a704fa375473986dd1ab6104c2988dab0c9e31141028c4d0aee2874271810111261f6c65f85d7024e125c4b0824f139e217c72483990cca351c29681f9009a27e438a89fd0b32046c4d08d9708ca2184493899111960b6a026c687144609f46ea84130a6236ac52e85b308a21bbc0e185cb077a035c08d83fb1342018c6cb400d8d0e385c0538a23136200341168109021a098c057804d021e044420d88a3078a09d420c897d068617dc3a086ea809b28a40268219043a27a2026ca29188a002c3278205189a15dc1da8c2f134a1b740538e7314460424343827d1246055c6a385750d3e24b434c86630ae20af40fd89b10246048465f8095009a08ac17d8e2701d610cc078410d9452043410c821d13d1043651181c90836029c34381111146159420c8413145209f4006810f05b61eec4d8810d03f60aec4f4410d8c4223c437e827f021901364d881d710e20a6423782d90e3628dc256804d098d0bee49685711246288c33185751a8e39244d8827d1baa39cc6ad84130a6236ac115885d07ee1e9c6cb82e118fa321a15ec7bb1c92288c13e8dd51ab614c46d5862111e20aa413f889b1c4e2e9c6cb869705c225ec65f42bb8222228c2b2841b05360f1413a897d11d62994515810c8393029c511800d045a28a470b87bb04fa055c6a381c9067a28a43438e17001a1eec053822d0dba288c13e81571a8e07240fd85311ab63114005864f040a31342bb83b50c92138c32a8665143a39247398c2f134a066c01885130576389c4c681a50c3202543f7806703ae009c075829f08be140c52683f90ae604e215dca230b320814271892d1baa356c6d581fb143a048c10b89e9197e093c03389610bc214b46a781f91ac619a44a68415091236e46e6886d10661bfc299884909c2006453641c99446166429886dd1ab63114005864f040a31342bb83b50c92138c32a8665014e39244d8827d1baa39cc5148c2f134a36ac31082b505620acc15488b51c4e365c2388669082a072410e89e8839308142718dd50d0e195c5d3869707fa14b44d08db91b9a21b441986ff109212b44ed415783da291c13d88f1043a27a2084c7bb014e392451189b10dea09f47398a290dba356c622864f185e2694298800b040a31342bb83b50c921a1c38a81090ee61dbc39287290c42351c15a82b105660aa445a85df1b2e0724387810f09e21bac2b2815683930fcc20c80af09c60af410284e30ede1c546ea8dab144616641f986690dc2105432b8ba7095a1a5c0e483fd057621b215ec6550cca) (ReplayFast.packedGroup 6 0xb863dd834b0e010b6e2d08406857b016422242bb949a0a0a00fc01f0a3909e606e8d4e8017002c3248c7d0649096e2c0807e84b3351c6ad853113450956026888e84a70f54397424f9a9e25aa126c55103d108fe1d38550846b0cb447a41bf93a606fa0cec783115e067205dc4a901ca02ea119c4870b621222116cbd50a8a2f4a086c861021a045a115c68501c203a44df41c59ab6271c0e24203928208240f4cd511ac61f2a0f0c68113e9072e65582f319510726513897f0c620edc04841c58a6226820cec82d0bd1063625e85d082b30ec425a823282af185c3868448829b1a0434c86270bc5052622e87a90b5d051e2a8868c828303840748320821b08d4369835881e330bc3c185f4809b03c425784b3009a289c08683c5144604be4d888b4821b03c45138008821328a438a870f0dca188435985650f760d2c380410780ee28a207bc9910f4e1fe2078ca29001a1aaa071c1f708f1037625083e681a7135c26884e4809b00340268a2902520202026c04d095e00343558a28819b311424e40c1943a26ec31a40bb81ce1772026ce17017637545118d97144200345148e49019a034c06e80c11452045402640c1822a28742ba8a2713621b1c3d68c9309522efc10284b3078a39cc2988d5b0d0e30bc20980fb015e018c05a86e506b2106433889cf13a60ec41a1897d0d9a32fc0ff828b04c225840878111115e19e43328c450b72248c3a28471134a17cc6a389430d1e31f44d786631282353c1048420809b037451380d309660f1451480bb009a048c514404d997e12a45df8205075a30bc05a83b10c92104c0c984b30132288c51389b11ce600345108a25019a14c46ad8e491c2e37546d58d970d0e00c40908129024e0b3c1cd83991a8e10c4332847101c60134158833d0fde17fc381844b01e231f440d89610a5a26846dc8677082a0304088818d0b7217dc2b2841912f90136343800d144203345118a271362104c09480e31b2e14c46ad84a9177e08141d68c2f016a0ec43248d470862199423881930966026437a8e49006203dc3438a23144e26c4209812901c6351c5108121024e0e6453884a9177e081461780b50762064c25980990dea385c5128dab1b2e00c43bc804d03f60ce43f78c7d103625842778db90cee105407880c1022216e42b9856506b210643a388eb05c9013620989f9009903de18680f70e2a07ec3f781d70f1203c41df40fb8cd6008435940f7944626c437a85ff014a106426740f1944626c437a8739083e255c3da40e394f2240a06ec00d0d5628a206ac71b08d9034e51380091452003435540cd81721aaa060ce27144e166424889448177003434383851451029e4c887a7136227644be8a25056a217a03fcc95099101e6271849712c220da039c9dd079e176202bc6e300fd012e0d081770515010e2478a66807b02540248266801b28a40948a29022a00f434f8699009600344ee8a290d0e14ec0cd8031014e010c0608a2313ba0f3c34385d7096612bc5128063144e0aa44c6835d082626d45408a2102fe0f1c1e18127066e04bc1cc8073033216e40a08149028a051c46b880f07f20c1c02b839d01ee0ee202bc337144a0aa41ae8a21078e2a141c880790fe227a412c828f00ae09341004073896612bc0318a27082626d45408a21144a1a1c372841906b221e434986ed03b2261c4c581a9080a009403988d70cf605ac05d8a410ea90306511800d13ba28a41e78cbf188a193c1028c4d0aee0ed402181ff12c2056402586870bae029c72484b3095e289401e8063144e10f40cd8031131a38a461789a5082626d45408d9714421a7c34c8e170a7605fc1e383c304fa375473985311b56315c19b87db1286040c07d8127135e0e6421c8471018203740cc8a5d0b721034491892d077a0c6c3348425082a067434a85cd0c7218a472085ed1c62152c419829510da356c6e68499136d03064d28205189a15dc4a189af076a07fc4b08c93144a289c15489b51502365c5108e17095e12cc13e8dd51ce61b9420c835910f21a4c00086ed130e262c4f481a904b60334513843d0b0e031c06980d5174e1bcc2a489cd02d635446a380c0819b0e4402b823e818310ac2aa4043814e28a40cd8031144600344ee804b079e1a1c2eb84b3095e00f40318a27131a104c4da8a811442289429d817f078e0f0c0d28a57066e27f41cc80430181029e514804b144600344ee83cf0d0e175c25984af144a00f40318a2705520d7420989b51502288434f86990a7605fc1e1819b006217bc3018a5f039629741f285650f76248c081857b0c2616e420682d90fb605040a2814710e20e4446b829f060e0a2c37b80cc80c70f140578562807b012c511800d13ba28a41e786870bae289429d817f078e0f0c0cd8031143a029c1ae898d065204040d28a57066e018c1cc841313fa038c060803d00860edc54040e3931a277452b8399066e0f3c34385d709662894154817f0bde297c4c8804301c6228c2b9856505ca10645008358814f28a408a804b001a27745118a29079e1a1c2eb84b3095e289c1e285ef130e00842b186f5144a14ec0cd803114ba104c49183e50aca157c08185b9081a1f6c0e1831b028e1094214842d092a122c356836104aa0cac053829f01ce19fa060c4b3095e0f14080835d033600c406080dd033216e420682791016))))) (q (q (q (ReplayFast.packedGroup 6 0x356c5128a29144e0aa44ee83510a62351c1078c2f059a2efc05a83b106b607fc32a866508e2324c6d5800b0006273c4e98685087a38a47248dd51c2e288c63e8c87193a0c6412c838f082a1a540668a1d13ba36ac0058003144a28a451382a906a2351c4e789d30d0a10f47148e491baa385c511842112b232fc4d78d4f12d6367c6da838710da231c720854f08760dac49d87951c36215c2cc83a30c5215ac0d581a10b390336191836b061e153c72088c710da1c641c38599074636d42b588a31b3e3114337896b01e232fc4a4405d8b320e8c325400b944e2774005805d144628941078a2905520d444e989cf00f2033408084bf0af226443d3827f0d0a0d74042819304a60edc4b1845506121bdc28180c30ebe007a12dcc2f016a1e0c12d4321897e288c440857913221e9c4e789d30d0a289c1db89631352115418486f7062e030c29182750d660b2c1f2856504421f943f588a3077e176c2e3804a84a7288c2bc868514520c84214856b0f5e094c28e442991021ddc17483bf083a1e1c37684270595094e3f387eb04a5109e3f387eb0e5d08862db8aa3044103360668a22884b20f4350440f907a38ca206c8330d410f464198e32875b36ec6e7438f9b7219d21c3cdb91b9d0d7e1d6864c86b70eb432443239ce6155a187ce730c6d055e0ab8a228403080451442fb85f6286a0e4c9e103910b2e1658a1a814f029c511430393d228a209fc2b7027d06fe0df8a1e85f302d434b41418d0a05020a4c1491441035e06b8a2885b7178450d42d386b628a2161c28d1451030e061830e8237046c1af428989660b6a115c22b1435084e08d838e833f084c0e2411b86ca0e1a066c47f136a15e44c887a70c8623e437687e5059501e62bc88810f4e1a1450e82c5136a1a7423f82c3100611cc2f2862d0e4e107420885c708860be449186db033e1b9202ec00b04fe28945148a2713ba3754042805d083e01e435f8cbe80f3356c5128a29144e0aa44ee83510a62083c61782cd075a2efc05a83b10c92351c63e881b0caa19947398dab144615b472489610a5a07e408d848712d6353c03c8a230f4e1a1451489b510d608ac1908861149e1cc43a786110fbe23e203cc5e1188a269202ec05d0d7e32fa02ecd5b144a28a451382a913ba0d44298820f185e0b341d68bbf016a0ec43248d4703fe1954332800b010a28744358a231b5615b413f8e491baa258429681f900ba002c4ee8085143a21ac51189b5132209fc5128a29144e0aa41a8868504360e5c1d4888b08ca21841e881410e621d3c3dd81bb0b2a0b9202ece730642046c243896b1a9e26bc43088e5128631144d2400b8d7e273c4e98a27041e1a1451182d3144a28a451383031b5632fc51180cd00ba39cc10782a913ba0d4425f8d970a62351c6ad8c2f059a10f47148e491baa385c2268c4500161a7448b859f0d66106437686428017325403c800b032a10c40e8866508e231f408d808705120962181ccbf14462894066805d1ce6365c4e789d31452289c15489dd06a214c46a38d5b041e30bc16683ad0d0a39246ea8a1d192615d432684310cca11c46d582d3023609644b081ff18fa021a169ca29084a049202eca2714520aa413f835d12ca25bc10d839700ba0c8c09f850312aa0b4c023405d944e2874401847f0206017428186430dee0c0a066c0cd0d7e32fa066ca25144e083c61782cd075a2efc05a83b10c9227740428dab1b2e28a415483510a62351c6ad843d1c5239246ea8e17144610c43328471019a107c7398c7d190e206c4b08259023616d40ea896b115e353c2c080dc819b365c6ad8a251452289c15489dd06a214c41078c2f059a0eb45df80b5076219246a384310cca11c46d5843d1c5239246ea8e17144607fc4b08259019a2894513843d1c52385c6ea8a29055227741a8820f185e0b345df80b5076207fc4b082591ab614c41d686491a8e10c433284711b5636e433b84150d2a28744e789d30d0a392451181810826103c1078c2f016a1032207cd4f12d6367c6da891d10da20cc7188e410a9e10ec1b589390a721e5470d88531b92103c33582630d650336739811b0b6a07544b588af1a9e03344d7442583aa10442074421824628a220fc2a904360e5c09f8240881f28941548dc11b8621340ea84ab1042140c07083bd0b6603bc3dd83f8881b26bc63e8c86880f17bc442816a87eb28845128a5f04fe0aa40c980850372049c1a481ed080e151c1fa825f10f9101e5108a250372297c442804703e10fde0ce88f487eb04843e2431f935e0c7a1f9c0c7005206a21f5ce410a9e386c21d87950ed9028603380a113890f9e1df87070cf21da21e8c6850826119450586db0f9e1fa43c88682817f121405f803107b50176510805d11f2094433943bd9b82370c2cc882909b10ee637680bc8753075c43a8516874716642de83bc849f351c127439d91020fc21cac8a30232270a05ec8810f0d02860eb88810c66028405e426d90ea09b21c5c9b515010e1638a871111e10cae50e89bb0182292a192ca1d1376030436380ea86430f44445821d043227a206aca1d01a90c7e6a7896b1b3d0c6e02385028077272c0f4401f943a00ec020801e83cb07944b94319943a324c2ba849e862721c43c3430d93d614f42464307816a250c62289a485f7264437d889d04e90bae4ef857507f9) (q (ReplayFast.packedGroup 6 0x2582066c2cd016a0ec4063c647002901ee7148a25144e10f46ea8e171446002c510856d14520aa40328dab1b2a083c03b8d5b06a214c46a38c2f059a2efc05a83b106b6048c65f84310cca11c433484150d2a04840428e490c4207ec30c806700320154191807b059a2efc05a83b118fa206a03dc36b12c20c3c12c830080ab049c513810106ba0aa41d7861f051a024402a88ac80cb002c5108a291446287400f8a2900ca048c65f40659b5628a45128a27055238a421e8dd51c2e288c0058a210ada365410780771ab630bc1668bbf016a0ec40ff835b06a2351c32a85310cca11c44b082590cda105434a8e490e3221b44638e410a9e10ec1b5893b0f2a386c42b8db51b3e25ac6a789af18fa321a00fc9dd07920e2a00aca2308ca0da4084814111fd002e5138a25001607cc51483ef043a27a2005ca290246002c00a8685024a19f200ac07b002a002c5118a29144a007c1e4838b144e0f0c54287a713220d7408081c910f60edc154830906220d5c0cb8085024e04842b4828f040201940148143034901960c98a2702020d7415486531159007e514807b144e065c0c98085002a28944c88a230f4e0404005868506ba0aa420f80c710f60e2c0e483b708aa0c241ab88ad0dee0c4414f806510fa006c00f816903ae0a3c018856b02de08041df8a6a80f700540058a23143a0e2c5148a2508420604092888913c900565148123002a002c0928936805b1bb43cf40239452048c0928936802b28a45128d970016289c1078c2f059a10f47148e491baa385c5df80b51b5600541e783c9197e0744271849712c201ec5148015150a049c5128a2702421a141cc81b9069207440668193020209fc1ae82a9004628e4016407b9a8e09642118471071e0e1c20a8d9f0d2a25ac1918d4f06a60c3c2a78e41118e21b438c8dc11b86213412585e900fe31144d2402d805a01ec22283b7008222b2016ca25144e28a409381210732002c10b81b9069200541e780cd079209fc34282a914460fd451c80cb12fe1efc13b84d504b5008e0118029005a069212dc1df08a507465148015079e32fc51280cd0792289c1078c2f059a2efc05a83b106b636ac6cb800b1ab610f47148e491baa385c5118c45134a07445148a27144a295c13f868505520d240908125042e0e642c2860d0a1a15cc16a85eb09a907466a38531086219942388c7d0343351c40d8c8712c209641c78387082a367c34a896b0646353c1a9843901b900565148dab019a289c0428bbf144a365c005820f087a0aa47148e491baa385c5118351083e31f40d08a251452289c0668c7d010a107c15483511b562efc6cb800b041e30bc7248dd5144626d409180148343048c0b9cc2f016a321c64a8c9d1ab614c46a382cd07620d6c40d86550cca11c465f896104b20e1c6cf896b1a9e0d9c12d817303a229440ca40159ab614c46a382cd016a0ec41ad881b0caa19942388c87144a289c21e8e291c2e32fc4b08c4504b214b44d28387002a367c6e08dc3109a25ac12585e904f1033651480cd0016048c0928936819b365c0058a29144e28941078c2f059a10f47148e491c2e2efc05a83b103fe03341e783c9197e09844b08c45134a31f40d040cd9b2e31f45128a29144e0aa41a8820f185e0b345df80b5076207fc6a38dab1c92375470b8a23190e0c6412c8123019910e61878017003a153c255881e834328742ba8c931ab6321c4d781c5087211c40d04387871e36d420a838706431a5443682538646231c101c3531c8207d20d0cdd51b560e3c20a869506460d4c187854f1c82231c4368719070e37046e1884d1b6a092c6cf85e9040503367148a27087a356c29882cd016a0ec40ff8c93143a15d41af86550cca11c41c784150d2a321c65f89af188a353c4d2896b1b3e36d41c3886d118e39042a7843b06d624ec3ca8e1b10ae21dc6e08dc3109a173c415819d0aa6156a005ca2713ba03344e989cf001606845118a251452083c34280c7020226443d382a906a209fc1ae832104a60212063c7a7000628a4154820f06ba006404280c7005201a4240812503ae08841d5898911f1068651187a70006289451482a906a2083c50e8079136a0214063822b0e0a0eac0eb8ad10f82129a066cc7d1446289451489dd034236ac51380cd1b2e002c00b800305520d444e789d3041e1a14617843d1c5239246ea8e17089615ac2c8844f13ba09fc1548397083e086c4ac87a1011a1fd4290861e889f0654092805c889728a44ee8dab1b2e005c0018a2705520d441078c2f087a38a47248dd50b32112c4ee827f144e0d741548397083e0f8c10d896512de1e8404686f70936187c25e81b50485112e0918195859a021c1ad85311a8e356c65f81950862206c332896108e2110e12c866908831c6421bc41510da10b634a88c708530c8c72082c586d607d62a7830e8343288c066800b0006289450e82c50d3a26d4239828b143a11fc4da827f034106ae2e881f5104a087c22241a18dce22042e881f5104a1efc10f87bd12ae111416482ca819b365c0058003144a28a451382a913ba0d442988d47139e274c6ad820f185e0b34342843d1c5239246ea8e1714462efc04280b51b560ec41ad80cd083e049463e881b0caa1994238805d0cd2105434a832306d60c3c2a78e41118e21b438c825912c2164465f40cd9b2e) (ReplayFast.packedGroup 6 0xfcc0fd8a2518fa36ac13f8d9703da1c547248dd51c2e04a44f4837700b2111400f8251105220841258e27128e06741f08283032a0a8c1de81d5077e053408783d280c3021451483c901d2288c00a8a2903f602840308a29002a07ec510822313d103a608381d701d209a2083c08514520f241208a210006288c37a87a7074a289415786210f76002408381e30d0a288c09482170442274c4f7415794421e9c4c889150d0a22c40ab856b0d9e0c2c17d415794421a142d080ad0442120a030c00314461bd43d383a51446204c40b81e30e2a000c0048a290dea005410b80610d56274c0e083e0820f045451440e9844a089c4f440a18326021414680a113d101860a981fb051a27a44c88a890bf9005651480150792287451189dd0716288413f83cf00060184319821d043227a2062c2b5056616242f78059067d018650e805b04ed01766cf838680b702bc0624015944600540018a1d132e12fc440847f0891005650e8003145228945118085002a016c083838b055e22ac02e87090c421eec1a58685100e185c00480af0dae1b941e286b30b4e1eec37a87a300c2075c1368229050e0c143e986c480c31bd450789bb07ba0b743d5886304d501765148715144a005450e8a2300b60e2c4558003020e1bd434282b91322201c30b80090dae1ae41e286b30d321a7c056822b0b060eac1df873105162b2c42d88d880b702145148a2100ba28a408a805a80bb1c0c10e821913d1016e5148a2104fe016c0f685311a8e356c6d58d97002a324c50e8575177e08141af80031446375470b8c2f016a0ec40ff86550cca11c40308783188a26944a1831904b20e3c20a805d0752000c0578a2904fe016c004815708421ffa030ca1d002a2884514827f00b6018202eca1d144626ec055847d0c6a1a7c07280e109221a146a38e491452018c20585a108a224b402e871910da10341918353061e153c72083d11c36215c0918db5197e0c7a062c06308fa1122061c599092201e638c832080c328a40fe81fb0e2a000c51186f5144209fc4dd8a250242085c4f4839900120a6c02c863300c6111402ac0fd0f0e1e4451740158006288c50e89bb145228945388079018601543d389910dfa0d445088915002901565148123197e2efc08a8c2f00f201dc0618d950006288c37a81290242021450e8a250e2a07b430c8d4705361e9c4c880af0df6245413a8109135e353c4b58d9f00c236ac6ea8a230ada28a403b8cbf177e081405a83b103fe258412c898310da385c6da80551c92153c6ea8a2900ee32fc5df8205016a0ec40ff896104b2288c2b6871910da385c13080c708e219b420a840d01d205a2030c49111221e4420d8061018a07ac3c3416988760c3c1b54109860e22bc2c98783074103a6001868500120d3c358800c8187000c5118a290dea04840938085143a09fc3e2839b07321c543198a0f0f4e264422387e50fb21f7c0a0899e80f7215c2a78e1b0f3101e651481290242049c0428a1d000628945118a2104fe1f141cc826f00b61c5430c81d700b21bd422280af13a6273c03c8a23144a28a400181271442021409087c504fe0e6413781d70c3201642228a1d015e1bd438a812913760c940cd865d003e1064358800c80f301e41d2841904a901e637a8a1d105220841f086990f5a0cac25e83d309b2043c0a64065881a353c191896b06d6367c1878db50a9e015642b80239c82386c1e8401f810a1ce422383f301d6092c12889668007019400189dd0045000e0328a290d0a000c005c123024a19f2001ca250016019400f89d31452289c1548351144628844c887a7122a083c1ae812500f201ec5128a29041e002c032801f024a01e40618a29024207ec35d8619144a083c092800b1442019400f8a230f4e1a144b280550006088417440c39b562894513820f1452048c15483511446002c51080650f4e01dc2b68d95185e10f47148e491baa385c061820f024a002c51086850441030e17488af18fa065203dc9f90682049451187a70af21a1403d812503c6264451187a711021a14074856b11460e5442785bd0b7e0b1c2d182ab050a101429785ad09f213cc355407b877e0ba43b181190aca1b9203cc9d3144628844c887a7122a078c25f88810d0a289c1ae82a9076e258c4d4845514121bdc18b80c30d5215941f288a30346171c1df848307560a2c56585da803f28845148a23143a007c5108a251452289c1548351143a1a7410786851446048c092867d06ee274c03c40659452002c5108a2300ca27741e487a7121a288451187a7042e135c16f81d911120d62032c06514522894513820f0016288403b82a906a214c46a38dab185e0b345df80b507620d6c6ad8a230ada3654342843d1c5239246ea8e170246049403d8cbf0f760ce421886650f4e26442388217122a19a4066841512c21a5412c871910da231c720854f08760d4c18782c311e20884431848308220fb2063cd5b0a621992032ca29144a289c107800b144201dc15483510a62351c0328dab185e0b345df80b507620d6c0428d5b144615b46ca8685087a38a47248dd51c2e048c0928cbf086219942388669082a1a5403d87bb06721e9c4c88915018e1e9c4e789d31452289c154820f06ba0f8c4b282c30dee162c11081d713de16ea063c32306d60c3c2a78e41118e21b438c8259018e))) (q (q (ReplayFast.packedGroup 6 0x26c444086f50b3611ec24d84bf144209fc00f86b3053a0f942be8619097a0af2030c63d0bcd016e38a888108b612fc0fd86f51362185c0a9801f053a22842cf83e50afa1aec510821b04fe22ec15f805900d2199c222401f91021dec22440198032279c00c8a29002a0a54017819314420fbc10c87ee80332efc1028015032602140018e491452375470b8a251446356c37a80611362006400f856d116a2a0405387a713220ad445089dd13a6273c6a383f30c42045429887bb185e1a1405a83b106b6016c6ca8915019a1954332847100ca0a1c43e89471b5619a420a806b04b2258465f866f0ce200ac0ab81490dc901ae51187a7132224544d888b5022a1a1454089cf13a6228444f856d0dea36ac38c886d081a0c8c1b5830f0a9e39044638e2711ba233c092802b074a052443886e504ea0f9c0358a0280cb000c030801f003228a451189b1116a2a044ee8115056a18843dd87a70d0a1bd44e789d303ae0e94015812480b7006451480611446000c4d8801f116a2a044ee81150d0a0ad431080a70f76273c4e987a70dea02142ff83a50fca1f643ef802b086a169445b40558d4610a2015c9ef0ad627dc451401f94520454510827f003202140418a291442007c10c821d13d1007e00f8a29144200640308015010a000c72487030daa021c4ee868514461ef43df86b30bae161465f83c3005622844f2402b866e365c6ad85311a8e2efc1028c2f016a0ec41ad84310cca11c463e881b12c209646438a230f7a1efc35981d714423754015871303b6016c1f28c95188a32744d286a51a9e25ac03283db001900ae51185ef18fa1ef43df86b31ab614c46a38bbf040a30bc05a83b106b610c43328471051e0a5c0eb86851b561bd46ea8c45134a00ac70b8a25000e070c19888a3034215cc4778e26805700ac02a893307b6044c07e86af0abe1062043ca291442000c0308a23010a006438189dd0daa26c44bc88a1113e04a44f2408384e228a410e821913d1019647488d31c4e38ec32240559316261c20283d3001900ae0eb8a230d0a01544c3898b13621bd44998931080a10cc1e985d101fa05740a8802a80ab0f6c006402b89a6106200fca2100320214514812700ca28a40908019144a2884093801f0502277403086d5144600ac3de87bf0d66000c06283491362015414089dd144a28840dc8a2b112a22844f2405593d206cc02a88a113c901565128a21037226c41b78407100a01bc17282f5013e01540794065824215a202ac0f503a500ae5128a211452049c00f81d70032288c001806113621bd400a8193010a0fcc1d28a25144206e41a4828113ba188c06288050b5201bc08f401f9452097c10e858906a10066514832f0d0a289400a801903ae000c51180611362007c3d388b5114228a40f6899103fa2a1438a8dd51c2e015448a80650ad600aa032c085032621f461786f513621e9c1f98947145207b40fd8a850e2a39241df806480d715ac34289910f1e0f54302845d0d66228c2de81bd058e0a12032cd95177e081405a83b106b61e9c2b685311a8e356c0c981230fde32fc01884311b5604243b486650ab2237423889611c4e110a02ac685000622844c88a230f4e26c437a846f045e08c41cc80551032118c47c815d0bd5015602a856b0055015615a8a25077e109c07682e7069a0b9445887a30fb22b2c275402b8442168417d401f8032075c51481fb150a2884237821d13d1006e70d842507a21e6419182c48033018400c899114461e9c00189b1116a28a437a86850036245408a81fb0e2a04a44f4829b078a08841df83d30836194200dc1ed0e2a1ce41d287e50fb21f7c3d7899e803328a40fd8a21003208744f4401994520cf41078061144601943df87bd0d66007c64a8c2f0d0a28a40fd8a25002a31f45428dab1b2e07b438a8193177e000c7248dd51c2e048c53889e900ce006400d80e101ca15ac3c1853303aa0154451819507a617047138031010d006e5128a2104fe28a40fd89e900b2111400a806700320ce4538812300ca007c64a8c2f0d0a31f45428dab1b2e07b438a8a23000601844d886f5032602145df8e491baa385c00d8193177e385c5128a2310560944125805505060f4c07c8031090a01ac015401b9b861744041805501d60f4c71380310036251c0ce8194810f040409b408398fa385c51280df053e05740a885330bd6179c4ab83cb0ae605cc0db83f909ee389a032ca2903f60054510827f1446000c4d886f5010a1ce41d281930dea0fcc5108715144a29c4094833913d201642228251104a092c14182a301f20efc14583d30822044401880ef005606a202acc2f016a321c64e8d5b0a62351c102808706b6206c32a866508e21e443c583bf010614cc0ea89df0cd2311412c841501e21c644ba886d00c900ae09b802b07f1007e6178a2903f600545108193010a007c02a80a113d1007e51481fb1442000c04281c700d2007c53d89e88143019c53d4055802a05845148003144602bc20c840b0f7e1ef43598685144209fc0fd871513621bd400a8a2514e227a402c844500aa15ac2bf862908a227f4451851d125a04dc2de81bd12b6261c01888fb0f0e24cc20240559446015451186ab015a18540c6401f945200540fd81fd02960184001801514522a1451081c70c2a0bb451186f5074a26c439c8193010a) (ReplayFast.packedGroup 6 0x1594451892300ca0e5c10d8413143a26d402b895d12be262c4c3888303c21a7c30982d9080a1e7447c88210eaa081c0a884de80af070c2988d5b1a8e2e9c1c481d5185e0d941d8835b143607fc32a8665188a0dcc0e48a1902ce28a45118a25030228741088bbf05f20c6429681f90aea324c1e486b300ca36ac10d86870d4e10f470b835d056e09f46ea800906b238a414e8a5d0aca3924496892313f2048c38a8619197e0b3c0f08a17135e1a7c33180571a9e093c3348233082a1c6434a886d02ae023c3468db5139608246cf8bd517a6034c48d8d9683eb289c5148009042d07ae35981e51142157a0f2c6b30d6a09d20edc263015e076635982750dca223a032c6871442074c232886108122644082812d023a01920b3ca23095e1efc13186c900d2059a0eaca19022a28a20e9ca2110c21ba20e8c78b077e141c53141c99432287c0918a2880af1a44457819d01ce015a0e3c6d901ed070e0e18a29038e01dc50c41c78e1628620e1ca2914420f2450d8a190e1602e410b41bd8e32043c1c641bb8c02269a0dbc993075906d66d5838e836719a406dce17144a21243cb80da805b288c44087bd005906ae3df8978835309ec1cc82708213274450e40f59c2e03d451240f1985e2e9c0788108833f104c478886708d213fc0cac1230252245a062cd971b3e031400c89d71ba901f643087bb05e211442d986d900f906365df8e27144e385c5128ba7033a22441a2815d086d03166cb8d9f144609f46ea805a80bb093c062404b833e012a00fce17071e10547138a2500ba367c38c8db5003d05de14a84ff080505ce31f8a2882df0a540f240e393ba275c14a80e282d328a40f389f282c3365c70b8a2500b638ec489833514a219b420a8e17144a260c300801f90da215c4638e1b0d461e6400f404b9a9e1c646b1886d129a252c025415d821e1c6202ece27144e385c5128dc11b8621342b6882b1122365c02e41579c52385c5128da11b6a0eb443688c71c8222e43ca8e1b10ae291443b415183760b243f5823c829b06143ea41499c2e21b44638415144a10dc02a80e5112105163ab88a2827b08cc08f4131852a025423c411f871e10dc07986250e31046620688c707d5012e3368857082a012a06dc9a10881006600c89dd00b103166cf87191b6a0312025ce1b009503662c3810a80a72f545e9810f01b2036c38c886d00a5044e12c824f1b3e03ca087c587045a0752025c40f084a012a084c5370719028670b8a25144e38a421e80a0820f1cfc186885d09d103f60f6837881f3365c0798d9f0a62253207ac66d10ae105400d40a19b2e0282079cdab071e36d41d6843681df1edc45e40cd936a0332076c9b51169014e5138e29063a014a074c3b50c8d03363d3897e815b02b46cf40c99c52289c5128e17087a10b2062c83500a902164e38084816b15ac39a40ad935e093a03ccdab144600743c1821514a201e2053c1310ed102866ad8dab014101ae38c8017003a12aa02ac6a300aa0c8c71c8e3b06d60cd4035830e80f3268403c40a19a9e07146b18387013f367c298894c80f319a403c401f8646007a041cc5718b221442f481450105023e4638e410a9e19b442b84151c361094716846a802b00541b2408d92820e0c2a6408b883a02f2043c68d0c01021629881f8810709141248a3480f3105403c402b8056248c163407b93522a02035ca5100f501962b288a280c30d240b5405b9b560e1a02cc66d13060dd419040538d2a094a025c3230405007e0fa8352803319b44c184368007000c511827c802b04f452940038006288c00a8685003215e41eb84bf078a1bec0f186a90d6615942af86f513621e9c39e888109361b2c40b820f0b8e228a00aca291442005410c821d13d1005600a8a21144a0064342801f145207dc13f86df04e6049c090808b0d76083430e401f93ba002c5144015944600640018015113e228425f801e802b28a45108015043208744f44015802a1a1451180191102000c37a8a29144a28844d8827f0daa014c3df87bd039e1acc4ee89570e06022c046808f0b12188425f82cb0f760d2c20c82c90aca0f942be8445023217e40bb804b077e27540d5850b017a0e7439083c080a7288c5148003003200540298a251442220437a89b1140a23ac24d859b13ba11ec381808b011a162431084bf0f760d2c02c8001064d01663428a2104fe007c359829d0aca0f942be80c9023212f40da880480a71a145128a2104fe1c241cb821b0c2e00240be84bf003e0a742b284cb0c1e25640da87f5047500565118019000628a40fd84bf00a61aec14e8015113e007a00aca29002a28945118019097e07ec02986bb053a1064132800300b601845024053944628945148003002a006402d805303f62a14510827f04de08744f44053897e014c44f88a1003d014e12e87151102116c25f86f5144226c402c806112f2158c01087bf053a167c1f2857d039e18644ea8a3d00a501664d88a2104fe111416480590c320a7420c88eb100a299413a847b0975018651089cf0e2a220422d84bf0d0a1bd44d8827f00c21efc3de841912ae1acc14e856507ca15f43fa8619088a27542e8806908ea014c1f4850b0a020d3a030c7151102116c34283d70dea26c4510827f09361ce44be88eb130e01943668a650516201411d856b10420b2403083e080cb)) (q (ReplayFast.packedGroup 6 0x2d650c8a25087a024c2988d5b1a8e2e9c1c48c45002a0ec41ad80e90caa199450d89711b2e11c402b80ab185e0dcc70b8dd51c5217ec3308e49197e258416d808e8153289c02686ab0dea0e7449884bf089a0f141eb89711442220405d868709fe143c34d858d0776219c432885d070a0ffc22d83e907a6196c05a40979446049425f841309521a1c1ae82a913f21aac52e8451001a09d437281d10771024e50c8115143207dc14a80ab14361a1c03b8a21012e28940618a230152277407180b9024a024c1a789e9001a00040f981db144d02a602b80ab143601dc6cb8ba707122864622801507620d6c6a381f7052a288404b8cbf086228940618103177e30bc1b982f90ab2258421184711446385c6ea827701520f1c1e1811d013212bc0318a271c5210f401e8c93135e353c2ea81b5082a392402d8d9f1332020c092818e810738a4513843d0d2a0c8c1a9830f0a9e3904463886d177e28b45d38dab00a61c644e580831b81047631f8a1881530494054410389521a7435540c38156030c03bc0771431036e13b84930c81030e50c811500ae02ac50d8a1d144207dc14a80971c92365c5d38389197e28646228015092e351c0748961084611c4017819306c6288c2c78c950d0e385c5128dd5185e104c1b9803d144e389c06181f714460a5404b84a902ba27740988219033d030e5df82f9193a1a946a785d5085606d420a80db13ba09dc07c8099095e120452d83c51b561b8420c80fb13fe1594441855f10ce16e40818247026e172406140f993ba1a1c39d40db882639241b18a231b2e288414a81f70d0e28946ea80b9026205cc09282190562274c4e788691b56284406b84ad09da16cc08e83a301b500f62c78a1901f207cc52b803c82bb11342cb81cf0ffe227c2b14097879e025c23c4157974e0d946438c9d1b56288c1c784370e3237046e1856d0582209403881b5174e023c21b81bd12e904f66d58a2312d604f2029cdab00a6288a08fcdab071e288c5d3808f086e0574168410b9b2e2e9c42b81bb1b82370c426810f0d1a0b042f4810a81f307dc50c858f14ae17ec0ca839913ba05da06ccbbf002e0362056c2f90159027e6cb8d4f0baa358c04f805a811f365c6a785d5011d02861c78ba7023e10dc4cc8719041237046e1884d021e28fc2a440599c52385c050856d00b102ae50c8a1f024628a2052c52d134206d408f8437129a1c646b1884d07ee353a047cd6301f1015e0528a1b011e1a1c02b8a1902ae059c51480ab12da259453c816d022a28a20b6c4130ad604a42dc40ab9436015c1e680a5144a023c06b8a2901560ebc30d8a210d820022055ca23143a26ec05580c108fa1974006818103d5035e51480d703ee0d8c09489f90ad61c020b3c1571436023c50c8a25014a1a1c02b83cd144e05b4514835d12da06040b3820f082615ac35984510b72048c50881a30e2a0f9413a8359111e00341a7416d944a029402b8a1b14520b4c094856b05c1055e51282af145103fe314857f0361039e3dc80fe814b28640738a1b00ae023c5148a2514460f34157868702da045c30d8157075e289c10d89d712b20134052886711e20e140fd88d107a60a640908094814b286c5128057079a28a4157808f0d0e288c0b681170c36055c1d7804d01ce086c0c0896d022a104c27382c908b2079414e8883014a1864049899a82e31a1c22681d1017a07943928a5c82af286c0478a29144a288c0b680e7030228740b88a2500ae0f345148a1b011e1a1c511816d022e086c50e826301ce06044eb8dd512da256450c818b10ce06b4330800d0d3a32fc0f28bbf053a159444188f10c32181c049851f03b6055a0d6ca190d55062e5128a2901ce06040478a1b00ae288c0b68a1d04c62864107835d079a0abc343811713ae375425686ab0cc2003434e8cbf03ca2efc14e8a5d142207ec0ed809502ad05c65138a19009a076a0b6ca251452015c0478a1b14460abc1e684af0cd60024513816d04360e5c3d08057144a023c0048a1b1452288c32e84af0cd6039c0c0835902da12a45df8671197e02644eb8dd512ca1b1c0abcd5b0a62351c50d8a1d0aea2e9c1c48c9306be10c43328057079a289c6d5821b087a0a747148e491c2e0abc0478a19188a0d741078015185e29741d88373142207fc17c861912c226bc50b852d1a9e093c0ce81f9046606d420a869502ae1a341048c7d128105b6032820f1431039e0478057143628a45128a2303ee0f34343816d022e086c4eb80e710ce23c2073ca1908261a1c0b6811709ce116407341179442074c2328861022d05b61e684af017219ac004839300c9039e1e680b903ee275c157811506c607bc50886ab14ba0034098800103c9037e06f80e71199054605d852681ff05c435e828a81a711941d581c6811f28a43858a18804706ec011405783aa104c50d81c90d0e070c50c8a2304fa015c2b58a290792023c514856b0d0e059c5128181042e1acc1ac88a3034606b4441895d0a39023e513804d0012185c36081db1442287410d818b03d60a6c22c87bf0d92139c034886711e2186407f85e705e605b202bc1c9143628640fa8a1b0392286451181d5038628a41e482b702ce28940c086b300ca186c1d78a1b039228640b381d5038628a45118a2503021acc1e482b7042e0d6452e8123059e0d744fc87150d0e) (ReplayFast.packedGroup 6 0x25dc3a386cd073e261c0a2828b0222136443883d2811f351c0498d5b0a5a353c1278233144a10f451180571c2e37546d5808e80cf02ac257809906ba28941548a1b1446015c343899108ca03b40a081dd00ca27e409081fb0732099c033899b046e165411c834c812f06d421b8c2f174e1c646e08dc3021e20ac052404b8156286400f8c45174e30bc1b982f9177e1a740ca403f807e012c6228ba70712286400a83b118fa206a025c961112632fa01fca1b0156015c00f86c11b2e024c2988d5b144a012c3328471007e02bc50c8a2304c61b944498073083226d402a8bbf197e1bd46ea8e1704b206d420a8e49087a31146d5801b029a29b2039c6870b421ac400685f080372e9c617837305f21b946cb83c504ea106436680a318fa03741278d9f036e36d4436810b0035015651180bb1102025c07f80ea809731145d38389143200541d8835b06fa31f440d403f9c5236ac6ea80571c2e02ac7248a25087a286c3608d97012609640da8437003e28645118c2f188a14c46ad8d47174e1c646e08dc3021e20ac01f8123143100fe65f80a5177e1a740ca402380ae02ac50d8a191446007c0118e49174e0e246228015076230bc1b984a9177e0be42ac84af0966018c714838b1b2e28940498e171baa00fc0918a18807f32fc4b08dab0a62356c6a38ba7071200541d8835b185e0dcc17c85590caa1994238843d04b2030c0da84370e3237046e1884d021e20ac0ce8c7d0689008e0558a190c7d007e6228ba7185e0dcc1c48a19002a0ec41ad8a1b1446024c2988d5b1baa015c6a38a1d192a03a432a866500e62efc17c83fd193a14b40fc802313ba0f3c65f86a51a9e093c119801f143632546228ba7185e0dcc0398bbf05f2327450e8023079e32fc35280ab13ba015c13b83c3078e024c2988d5b1a8e0e2450c801507620d6c07486550cca0ff429681f91446385c5128dd5087a0aa41ae8dab00aa12bc724803f0dea11841e28a5b1b2e03ec2b1804b0102220c6e1800d11d21fec1f8403f8a62356c6a38ba707122864622801507620d6c07486550cca14b40fc8d4f049e08cc6d5838f082a28740c98c951446015c7148387013e014c6d08a810d1a0edc2a88017007d01560558a190c7d007e51389b11c922a046cb8dab003d008e04985311ab6351c5d383891432311400a83b106b603a432a8665185e0dcc50d8073177e0be41fe852d03f2325464e8a1d0156288c02b8e17144a37540118a271c4e392405a84af09660f140978d9704b206d420a80db13a6273c3388cbf0d4a093c6cf81b701e621b471c8e3b061a231c199891312222f5402a83a7028e180206dca2714360f140978bbf014d02d602b80ab0126008c5138e491432286c0268e270a62356c6a38ba70712311400a83b106b603a432a8665185e0dcc0398bbf05f20ff429681f91446385c5128dd50d82365c12c80b513a6273c054806a816b31145d38c2f06e628641c4801501d2286c0398bbf05f20ff404986c100ae008c72485311ab6351c1d8835b0caa199429681f914463754053406b836a10dc6d5806a8153104c3438e391c760c340838913122229b41df85c30515029e6cb8259036a389c5138c2f1ab6385c5128d471b56007c12780a7086e01ae035811e814f30bc5d38e391c760ccc48989110a6e0e9c1684023812614c46ad8d47174e0e2450c8c45002a0ec41ad80e90caa19946178373143601cc5df82f907fa14b40fc8c95193a28740558a2300ae385c5128dd5087a36ac05484af0966029c3388e49197e1a946a7824f04660e3c20a808f1c520f140978d971b3e06dc6da886d081a03d41918dc11b862134087836b05820c3c2f48022814f02ac05484b3095e029c50c8a2300ae02d41e280fb02460b3a05ac0571436024c50e8e491432289421e85311ab6351c5d38389188a00541d8835b01d219543328c2f06e601cc5df82f907fa14b40fc8c95193a385c6ea8e2901861a940918cbe811f0e3c04784370ada1c62054c0a71432286c05586aa814f28646d5835d144a0aa421e80930a62356c6a38ba70712311400a83b106b603a432a8665185e0dcc50d8073177e0be41fe852d03f2325464e8a1d082602ac51180570d0e385c6ea800d015212bc259865d0cbe196465f86a51c92030c7148461078a036c6cb8a5d0abe1594441804b13f216e447485990e2a029a054ca19143602ac5118687015226c405a8a6d02b6061447c821712ae037a05ac0570156024c7248dd51c2e14c46ad8d47174e0e2450c8c45002a0ec41ad80e90caa19946178373143601cc5df82f907fa14b40fc86c11b2e09640da84151b56289421e8c95193a287451180b50cc232fc352824f1b3e06dc6da886d081a03d4191884d021e0dac0ce8023061d030e6a38d4f1ab614b409e40238aa2153c3468022816b286431f40a99c52024c2988d5b1a8e2e9c1c48a19188a00541d8835b01d219543328c2f06e6286c0398bbf05f20ff429681f90d82365c12c8a25087a325402b8e171baa31f4724815680e7286c0558a2301261a1c254844d110202a44ee83cf00e604ec439851309fe143c3de86ed0e1e1634105886510ba0fec2cd40a98156024c50d8a191446015c25480a9143602ac50c84a90d5602ac04984bf1436288c440844d0952144c27f850f0b1a02d44d886f508920f141ef8a7302e1)))) (q (q (ReplayFast.packedGroup 6 0x1dc6178373144a385c0418cbf12c214b40fc803f095212bc7248bbf05f226bc6a7824f046601544e989cf0cd6197404f8a271c4e013437a80af0656024c3728e3b01a21da4011878680ab28745118a1b0716365c046403f804a14c46ad8d47143628742ba8ba70712324c1af8a19188a00541d883550caa19940418cbf12c214b40fc803d144628a403b8e17144a30bc1b9827d1baa098c36081bf1c92365c12c81b5082a02344e7803f135e093c6cf81b710da0284511803d004a09f46ea8ba707122864622801507620d540418cbf12c2286c50e89b50d82365c12c8a2900ee30bc1b981bf144a385c2988d5b1a8e15d4649835f0caa199429681f904c61a1c724808d139e00fc4d7824f1b3e06dc43681b5082a10f40798e29015e015420686e5177e0c8c039836b078a09d420c830f12ee1b342a789871c82019c1e88e1b03761a344e5853701122702050c0c91c4e013405480f2813f286c5118a1d136a1b1c01e84b3095e009470b8a25185e104c343843d0552024c71486f5015e0f14060832b06b21b9420c897711d61d1c3668987028a0a2c088831309b1024e0128a1b174e0dcc01e84a9177e0be44d78d471a9e288c724827d1baa04f2044c923121216fc3c782a6807f2874511803d14362e9c4a182f9007e315c62c8bbf0112133434e862d0211023665f8a23007a009413e8dd5143a286c5d384c304ee018c0168bbf0159020e01e8179003501de08a8a1880bb219c1c2404b9c52365c0da81b7037610544368118800b1a3410480f1000a0232024c86101a6105a01eca291432048c50f40378aca1062017c29f08be0aea012c025145201dc50c86c3143d00960128a28805b289c714843d00b5009601283c9143628640168a1f144202e4012802f144a00dc355800d08261a1c0fb8363055e27e452e81ef043604c4217800108b2076201bca21004a00b45128859143e02e4157841314361a1c0fb8a1906c6035c0b989f9108a039a017c115143100b63618a18804b286c0258a1f0d0e288c0fb8a21003628641b18037005a277413b8025006e012c50f8a25144200f2012ca2700ae0a54017819301f202642578481009228b405b8a5b078a057c370841901f61f6c012888303220cec4f481af0271015e50f84a902b900b602b8413009628641b18a1b143e1a1c0168a2503ee288400d80b9024a17c40068051024e0e64098842f00020ac422c89f914ba076202bc115143100de0258cbf1a8e2e9c1c48a19188a00541d8835b0862286c50f8a23005a375470b8a251b2e288450e8c9306aa040c4b08bbf084611c401b89dd078e0f0c02b81151431015e617811d04ee0dcc04c84af1c920be403189af144e38a46a785d5087a06d402d84151b3e22fc0418129031d00de6cb804b197e351c5d383891432311400a83b106b610c41aa8961084611c450f8a25143628740818295177e15d46498687144600b46ea8e1703ee288400d80b906da11e40df8c2f006e39240b9841306e61aac4f489cf05f21a640f989af1b56289c7138d4f0baa041c050404b94aa2862016ca2304fa287c52a8a18803728a4055801b04fa288a011c8d310e2035200fc26300c602c40ed401b943204545d383891432311400a83b106b6286c0558a23012614c46ad80571c2e28946ea8d47185e0dcc00f801b13ba0f3c1c58cbf04ee365c21886651c9211c431f84af00c6289c714843d18fa36ac0d0401b803e31145d38c2f06e60e2450c801507620d6c50d80ab1446024c2988d5b00ae385c5128dd51a8e006c51386f5015e392401684a9095e12cc1ac8bbf0dca018c1e284190df60d0c36882f913a6273c33889771b2e156465f89870caa2584025866508e2289c37d8d9704b206d420a8e27136a30bc2988d5b1a8e2e9c6d580231c7238ec1998347066a0e9c52888f500b900b602b80ab0126006c5138a1b003e02bc50c8a230dea01344da8c45174e30bc1b98389002a0ec41ad85311ab61a1c6a382630d82076c3728d9701621ef41a1889f0da2018c4bb89d3139e261c01f85590caa1994238804b00ce027c5df811b05d6286c3608d97012609640498a1b0d82365c00d8e27015628945138a19009a015c00f8a2304c6076c058806313a6273c0548e491baa385c0798d9f049e06d421b8c2f188a39246d5802d0e3237046e1884d105631f40c6409f8dea1a1c07f808f83a202f2033cc5718b2171405185cb0f3a12b2025ca27138214dc4988466807f2e9c17c8943177e02ec05140239b5600b45df80968037015c50d80ab1432288c00f89b508262e9c1c48c45002a0ec41ad80930a62356c3438a251a8e0aa401189d3139e392401f84af096619743358671009632fc2ac843112c2199429681f9011e024c2988d471ab62e9c1c48a19188a00541d880ab007e12bc0258559004619c465f89610a5a0d6c218866503f212a45df866b0966015c724835d144a0aa421e8a1b1446007c4da84130d0e385c6ea810114ae019c5108d97013e096437a80af078a06d41ac841911d61d1c20a81450802202c281829f1b56006a04fce291432024c2988d471ab62e9c1c48c45002a0ec4055803f009615640118671197e2584296835b086219940fc84a9177e015c7248a25087a288c70b8dd51b2e09646d58096811f1b1c4d7808f1c521bd405783c5065603041ac86e50832) (q (ReplayFast.packedGroup 6 0xd6c00086f50a62356c00d8d47022a30bc1b98e49004e2efc17c85590caa1994008870f005e0ad402f82b1025e02546cb85ff08e20fc4092897b1b5627a465f829b12c2076412c83e5012e234c71d402f804a14c46ad8d47174e0e2450c8c45002a0ec41ad8c2f06e60be42ac86550cca00f47248413143601347138e17144a288c13e8dd50d0e188403987bb095e1efc26d883f02ea365c1fe847104b2029c03589d30151004601e8001004a288c4d886f514361a1c00d82890022017c15880950bfe1e1c1f883bf1266117c39c803707b1004601e8413144609f400d86210f760144093839911e2219c0118010804f009451180010dea286c01e8687095211340e883d7073a007425f812512621c3c37283c502e229741f281510b1a24b438f88d30e6e14a2005ca25007a000450c80051436006c01f81fb0016009c0fd8a19053627a2013c0331432064c0fd8a2505521a1c018800d034a04943f784b9067227a40eb803501d6009c14f802f0a0601b2019c033007227a2019ca19144a00fc38a803d0036286c3438a2300020014080800b065e0a240fd80170826065c154835d13620f140288129067227a404a8033006a010447483e503b2106453288eb0b52051411d806f1486202c12b80cf072101060128a2300021bd40028a1b007a1a1c1f88769017e0a64304403f85520d740008a231362009401e827d0dea286c00d8115082604944fc8051024e0e644788867004601cc00880450ea2115c3b087bd02c9008e50d803d0d0e14d2008c867007a286c52e80010826288c4d886f50d0e01cc0ec87bd002100760128a2300021bd450d803d0d0e12a4047400b8002288c01e8a1b017622040754001943200f4511800114361a1c1078125022e12bc03240019432006c002800b14ea28a451381010c161bdc15b835d0122203c01e821b14460f240aa814f14361a1c1b8813f060629241a08125000201d43dd8a250826297418a835913ca01f401f86ab0766241c4b2896f03361574020849b11f216ec141806903ae232200bc413143600f4343886108ca26444448105124e0434465400b944600f450d86871432019c5d383891432311400a83b106b6289c5148005144600f4012827d1baa39247148a1b0d0e14c46ad801b1a8e01dc617841306e6005c0bd89dd078e0f0c65f84310cca0124005870f144a385c21e801d0166167c52e8565039e24b4491871f0e4a16e45df82f90ab22584011852d0d4a07e46a7824f0466016c6cf8d9708ca0414540807b01ee26b40e6401d8e1e04944f2400b804a14c46ad8ba707122864622801507620d6c6a3803d0036005c0bd8cbf086219945118a2907860f1c4ee8077185e0dcc2098a2704fa37547248e29000a286c343801d0f76289470b800b087a2efc17c855912c214b40fc80230d4a353c127823300b6367c6d08d970d1a218423289270716293429b8071074e3254492401d804a14c46ad8ba707122864622801507620d6c6a3803d0036005c0bd8cbf0862199403b8a1b13ba09dc5118a2907860f1c61783730826289c002827d1baa39247148a5d01062efc17c855912c214b40fc8a251c2e10f400e86a51a9e093c119805b1b3e365c430880103ba1eca033ca21022e1e9c2578689041e1b4c033404985522892011cc45174e30bc1b982f9143200760028a270202006c5d38c9d192a058c5048357065a31f4109401780ee104c5138a29143200f450d868700362894154801700e612bc22c8051024e139c1cc8022802f286c01e8a230d0e022400b8d9708ca13145278105111204340244017804a14c46ad8ba707122864622801507620d6c6a38a1b007a288c5138077144a28a40918cbf086219941548c7d1036258429681f9190e1eec21e8e17185e0dcc13e8dd51c9238a4343825901e6367c12780dd002e0074457802f14a236ac0d94089943600f420986870112365c4308a4f030623fa044c0250a62356c6a38ba707122864622801507620d6c511803d144e01dc50d8a2518fa206c32a866508e229740418bbf087a385c13e8dd51c9238a435f8cbf12c209646d580968107104c5118a1b007a1a1c01280bb0952113425f81d104ea1bb4045843e80ef286408a8a2880e71c5437286210f762972033c6b300c900160028a2880ab117c3158477086615bc29e84a4809715041f4402390ce0e12002ca19004628745118a1b007a009400d80050012185c01f4005944600f4012827d1baa006c011837f06f614c46a38a1b143a15d45d3838919260d7c50c8c45002a0ec41aa865502b2108c6ad852d03f2289c1ae8a25030210f401f84a906b22efc0bc8cbf000a083c50c4005985e29741b98e171c9227e44ca8c7d1112353c1278d970466367c002804a807f1a1c1318179042e1acc4b68959069e00340f2856507ca181c28e4023943a288c50d803d0d0e008c510886108ca03b42048369132204b40cc8134804728a450d8a1d144600f401189dd007e12bc2598063143a288c01e802313ba286c70b8e49144a00945d383891432311400a83b106aa006c0bd8cbf12c20e2c6cb82590a62356c6a3857519260d7c32a866508e209f46ea802d1b3e093c4d78c7d190d00fe01e80231432277431f4023804a14c46ad8d47143628742ba8ba70712324c1af8a19188a00541d883550caa1994511803d1452) (ReplayFast.packedGroup 6 0x48c65f896106fa07b409282cf001a1a1c0bf812702420f0c1e38dd51c92385c0dc81a9073205bc48f81d7018e00140038001143228940048a290692289c154801d1446006c4ee81250246124c16782770d0e0044005860d004a15cc013857305ae007a013c0610a390096171887903be1472005c0010012006c4ee8a19144e28a451280230bf6048409383990d0e0074092817f02de2e9c1c48c45002a0ec46178373177e0be42ac835b024632fc4b0837d018e365c23883c3078e3754724843d1c2e26bc00540079446002400d89dd144e28a451282a900020d2400e86870bde297c0038001143228945148349144e002400d89dd144617bc17185731316264452f81b9003a1a1c4da80ef0fae180c44b81ab0d6607b413d812302fe020451d8843047607844f2816f001a1a7c15087291246075c16482d900aa15840254007932201841718a1d0ae6007a002ca1d192a32743528005004a365c2328a8100f6061c4d684550de61bdc0f18861000e00ac07b84050e461e1a012cd5b138e289c21e8e2900022e9c0e28079036a00b420a8d9f00a6093200cca211b2a15b40088a810a0a287464a83b71ab6031c0808c9d06ae282423886a5065a271c0e280191b3e07a403c8550804728a4149401f9432040400081b914520d7413d81250826048409385b90732202c18d401d841e286200dca19144e00045148a2505520d4200bc09b05f900464c880cc8017324c50e8d971c5200045d38d5b038a271c0da805b00f210546cf80530075002650c86bf143d00166ad80848003002400083c914510006511803d004a09f46ea8a1b000a26c4004801b13ba385c0058e270002038407284911c922a046cb85311ab605ec65f8d47174e0e2450c8c45002a0ec41ad84310cca11c400880e912c209640da84150d2a0c8c1a9830f0a9e3904463886d00b6367c127878300ae01fc5df82a5021e36ac38c4011807a286c50c800b009a00244ee8a23000a006c0bd8277003d002e00d8a1b007a288c0028e49143200244ee8a2902f632fc1948c2f00ae09dc00e8026800b002400283c91451001651480250a62356c01e801b001205ec65f8d47174e0e2450c8c45002a0ec41ad84310cca286c34389dd144609f46ea800101ca038451288491c920ca4617878306e6250c2ac89610a5a07e40058c45174e289401e800913ba28645138329185e0dcc000878305520f0c1e38389002a0014080801b02f632fc50d807f02c60ab44078357177e08d2005cd4f049e08cc005856b082611944c881a7024a16e2005c75900b10026514801b143600f400280010012054c512837f0d0e286431087bb0696104c0928450801300f450c80091c4e006c0128a230002002c7248ba70712311400a83b106b60384072849104fa37540e585311ab6351c0088c2f08261e0c1b989431c2e156432a8665002e288c50d803d0d0e102409784db0789005e6cb847118fa12844ef825901e6367c12780dd02f232fa008ca19022a28a2004c01b1436009401e8a23000a00040058e49174e0e2450c8c45002a0ec41ad8a291362289407080e5092209f46ea81cb0a62356c6a382a906ba083c617856b0f060dcc70b800912861c540fe81fb0ab2052c32a8cbf18fa005c332896101ba365c2388259049e06d46cf8415036e21b4206832306d60c3c2a78e4107a2386c0dd868d0412250464a80ff177e042c6d58db4801728a4512803d0002286c343856b001604d46cb400b804a288c01e8a1b144e28641ae82a9000204542b5800903f614c46ad8d47174e0e24622801507620d6c3c18c2f06e6250c2ac86550cca006c0028e1701ca03844248e491c5209f46ea847114ae052c65f8c7d12c2037408940098682049417040018002288c50d803d0d0e26c40048025007a286400080051436006c005838106f60dfc514861702a6004408a8a188023104c3108a250f7600fc52e804d03b2004402e80228013288408b8409095e00241e288b480170004511803d1432286c00d8a29001605ec4ee83c7078632fc0178a19022a28a2017cc2f04ee015c724802f003b007431f402f804a288c4d88a1b007a2a046cb8ba707122864622801507622efc1b982f90ab2258412c85311ab60d6c6a384310cca11c470b8a2504fa37540028c95193a1a941278d9f004e389c02d8e391c76146c19681610666244411f868c804f385c5128a231362286c01e8a8104fa375421e80250a62356c5d383891432311400a83b106b6351c21886651b2e11c45df837305f215644b08259036a10545118c7d05b6093c6cf81b710da10341918353061e153c72083d11c36042c6d58db4803f007c00ec4af00c5002e511803d004a09f46ea8001174e0e2450c8c45002a0ec41ad86f5000a14c46ad8a1b0036351c5128e170016389c02680270e2a07f40fd801d029632fc63e8431190e206c33289610a5a07e40178115143100be617801706e639246cb8259005e06d46cb8ba706e62efc70b8a2500020014511803d004a286c3c8878b077e166429b829f04261a9412780c51b3e14cc0db80d9010e0522017c7690f0e24cc43881d70826064c63e814b197e01443f78095073200a4099829918ae1d4406e892d049e367c079873f061a170c2994027807a286c50c800b009a389c70b8a251446009413e8dd5174e0e2462280150762))) (q (q (ReplayFast.packedGroup 4 0x2450c4017802602640088a2900020f2407e40138026002c50f40139452000451180051362004c3d38991144a1adc37e835114310056008800104f6001451189b10d0e28a40f688f1043e28941a481b905520d0417783f9030e0184027845912fa0a444ce4013802628840048a18802728a44ee8687079e04a42eb4009800228a4008827b03da23c410e800913d100460058a19143e28a4149400f801e000450c8a29079205a4512400f801e002c50f400f944a003c5148005144600440be809d01c628140098a188023001451189b10022275c4598013143100460078005144626c40008a2903ce09ec14a8a190022004c44b8021035627fc260401394520014450889f140d00460008a2903ce277442f8009056604c2007ca21110e2862001c00f143e000c50c400f9432048c514400d9452000400481ed002e04aa005ca19024628a2004c00f0025001e4ee836e800b28645148a2706ba001c00280010a4a2892003ca290792001650d801b13ba00245118e29144e00045d383891432311400a83b106b6289470b843d003a30bc1b98a291c920aa40118dd502460f1c1e185fb197e2efc17c855912c20df400c8ba70712286462280150762007461783731452006c4ee8009000228941a48a2714460d7415480230bf62efc17c855906b6) (ReplayFast.packedGroup 3 0x413d8017136200245128349055206e400589dd079e0f1c1e18a1f095e12cc54083c509fa26040038047123e05ac0f882f705de1bcc50c80290312050c09b400b8012005c0088015001a287a004c00b000228a40028a23002e26c4009809903da287c25784b3078a00244ee89791086075c50c804d001e004c0028017144612bc25989dd00c6288c0028013095e005c25983c5025e000451481ed013226c44ee8981131628940dc889704f6001c12180cb059225e442181d70ac6008400984af09521a1c51486b30aca02042f381c11446001437a893312620d8448086ad00861742007ca23000a003c37a83f08013)) (q (ReplayFast.packedGroup 1 0x28a400082ff1322002c0028a23136212bc25980088017287c0918a1880130f144be4001943228a40008a25055e0d42003c013013200445118a29000a) (ReplayFast.packedGroup 0 0x286c0018001000e28845118a29000a27741e489b1150100060038a210026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804100000a000000460002000000000000000084000000010080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804100000a000000460002000000000000000084000000010080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804100000a000000460002000000000000000084000000010080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 52, 86, 91, 157, 173, 174, 178, 205, 207, 228, 234, 243] 0x804100000a000000460002000000000000000084000000010080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
