import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e851) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c434831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744a81d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da374688cd)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1141d9)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10ea1b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc53837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f851) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10d1e3)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x106131) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c861) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842c851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b859)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x105169) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x10616f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x107151) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da39462865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0xda1a432825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e42c839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x104131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xde1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7506a)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1762b4558a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e1d1)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf61ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646b899)) (.fork (leaf 0x19224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45a839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3446688d)) (.fork (leaf 0x10416f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43b869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842e859) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4d81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10317b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1722d452895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x105177) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141dd)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109151) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1b235c6a859)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e2108b5e83e32d744c981f1132d0c265a883ed011a03ba182c3a307420832181c38307120842180cfff201d09c61388e5a85fb09c472c42fb84e2395a17cc2711ca90bde1388e52849309246b642f5849235aa172c2491ad10b8e1248d6685bf09246b2425784ae357a16ec2571ab90b6e12b8d5a85b3095c6ac42d784ae355a12ec25d1a810b5612e8d3e85a7097469e42cf84ba34ea166c25d1a710b2e0058d30859309bc66c42c784de335a162c26f19a90b0e1378cd28583055c65b426984d2329a15fc269194909ae1358c9884eb09ac64b4259991209d412c8c7a857309d463b42ad969e1972155cb4b0c85060e5a6818282c72d240b1405f969a017a025cb4900950a9617b8b5e8547278c61589e685432bf431e87ec853f280c50a89e685372d8458c88e114f90a6619384d6850328544f0427f8f562fcc3d4427d8e4a1ea213dc7ad0e261dca13cc10f16a509c672780011ca109b66a1871b1a89077e0ef877480570d34015835484cf32bc65882658c7e2d5a12ecd35043a34da12bcd531aaa0606398873316b206045b042519a862e946a2424d9ade35c40d4c1a90ea22d52124cd61045a358a063c0c716b5041e6908d1f19e62e7c67a40fd9a1203f4685400b8016346c6848d0b02b2002c131826f1a36041c6648cd919d6002c13781571a36041c68e8d011a0633cc67a8ce719ae09e4663415999ba2e7466f41079a16342465f8b931981002e13d810704de336c1318ccd04da32f41348cad02b20934128825704ba0924005900d201630f2005c00b189509261248c5884bb0994631425784ba31c2128c257190109361268c9082b3099c64f410784de098c0ab826904d633bc6788cdd19be33646648ccb197e330465c8ca71932041c12c825118f231ec63a8c6902b2319a083cc8919063214083827084f709bc13181571a0a341c6798cf504ee33ac66c8ccb04f332dc6578b8f196109de67a8cf319ba2e6466f427584ea319410c8c6684eb094463442718d962d4a137cccf04463342131c15704da32ea0abc26f04e2098c12c8251191632346428c7918f631d4634815718cd09c61358c9a84df09a4654426d84da09ac1338c9c84db09a4655426b9926000c64a42699942086c6514267849a098c647424d84ae093463f425784ba095c637425d84ca0974630426584ca099c80590091875099e0058c4884cb092462b4263849a096463e424d84ae0934636425784ba095c62f425d84ba098c80490071871098e0058c4684bb092462a4259849a0944635424d84ae093462e425784ae09648039005186d09660058c4484af09246294251849a316c128825720064004619425780163102128c249189d09361268251200a400c61a42518016310a126cc5104932d34626400b969230fa004c00917ce002a123c00917ca002a11cc00917c6002a11bc00917c2002a11ac00917aa002a003c0091782002a002c00516fe001a116c00516fa001a111c00516f6001a001c00516f2001a000c00116ee000a10ec00116ea000a10dc00116e6000a10cc00116e2000a109cb4f16962daa108cb4d16922da2107cb4b169e2d9a106cb49169a2d92104cad90015081656a800a83fb23dc00341fb91ea001a0fcc8f3000d07d6478800683e323bc00341ef91da001a0f6c8eb000d07a6474800683bb239c00341db91ca001a0ecc8a70005075e452800283ab1d1c00341d38e8a001a0e8c743000d073e3a08006839b1cfc00341cb8e7a001a0e4c73b000d071e39c8006838b1cdc00341c38e06000a0e0c701000506fe37e8002837319cc00341b38ce2001a0d8c66f000d06be3368006835b19ac003419d8cd2001a0cbc667000d065633280068327198c00341918cc2001a0c7c6290005063631080068317187c00341898c3a001a0c3c61b000d05ee30c800682eb185c00341738c2a001a0b8c613000d05be308800682d7183c00341698bc2000a0b0c5dd0005057e2ed800282b3175400141578ba6000a0a9c0070ba200120a8c0070b9e00120a6c0070b9a00120a5c0070b9600120a4c0070b9200120a3c0070b8e00120a2c0030b8a00020a1c0030b8600020a0c0030b82000209fc0030b7e000208bc0030b7a0002081c0030b760002080c0090b72002a07fc0090b66002a071c0090b5a002a06fc0090b56002a06ec5a70011035e2d2800881ab15f400440d38af60022068c5270011033629280088183148c00440b18a420022057c40f001102b6190800481570c7c00240a9863a0012053c3170009029618a800481470b7c00040a185ba000204fc2db0001023e16c8000810b0b5c0004083859e0022040c2c1001101fe0cb800480fb0654002407b8326001203cc191000901de0c7800480e70634002407182860002037c13f000101b6058800480d702b4002406981560012033c0a900090196053800480c70294002405d8146001202dc0a10009016604f8004809f021400040398102000201bc07b000100ce03b8000806301cc002402f80e20012016c06f000900ae0368004805301a4002402780ce0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15fe2bf8cc28b833afc1c58ec08b7f37dc40e8df88b7b2d8c271850b082613522ddcf0d137e3c3a26dc9ff09b6278c481820e814f0d34053834e8b731f0c10f82130b6f001410845b59c6a09bc71945b39c0a381c6fb8df91bd62ef46f145b19d7e255c76045af90122d622d6cb5101de2e54076450b958a142c5b045ab86aa2e0c1a845a985e62d722d3cb590486161423e805d0a29169628482c6899b252419e88e308f50fce1f982a288f32bdc5788b6e85972d7c57e8b0116ba0bcc22742c789aa2f3426642c196be0bbc2428452857718f432082b596a203dc5c180f2850b2d7c1798557089d09de5ac865706d509be5ad82b505762d6444a8b5284c72d6c14984ae84bb2d6c149828504af08cc118820c84a31cbc3d0424987be26fc5ae415796be106c270844e81fb11e45b040fb84321792064cb590e4e205c405400b84a21694124825704d2354412e82c70582002c0ab826304de34c468f8d3319ba09dc07d8cdf19ba348468f8caf196203243508b5081f732dc66580fd19be33746908d1f197e330407d86c516a503f666c8cc719ae33b468080fd1a2d0b061608ce70596041c67e42c78596041c1638d011a32002c69945a5849a35ea128cd8f1b1a16946be82511afd16961348d4d05ba0bd416ac24d1af109a616a85a5058a346413482c71a05169669782c51a2634246858d2d1a422e8468f42c584d233fc67e827704d70964671426984b20b046744259858a16942d3826904d6168c12c45a784ce32d22d2c57f1989168e641860d1909168672080071c85167673d80051cf9166e74489091d15165e7a18a1b1e81164e5af8fa509ca3e9a206c40d16bd16367f782471fe10b267fb80091ff10b1e1608ced059215fc1318cc885830b1c2c68267058116362bf8cc684cf32bc5ab8cb104ce0dc45a8424d849a2d6a2c3ce6d11c639ba2c2c23b16b1160e107890513c116065af841306dd15fe65f809d198115f668f8d210df21bdc109457b9d723b347678ebf1d823acc5e88eaa8adf084c2b6c2230421159e2f887748acb1c943d34561825e08422acc819102e0cda2a3c9590a8d15563f48b56893b3e2424e8f8a8a8f257c10945438cf217ac2f2453f83020274402823a8a7b2d5c57e87e4831b1e940e2818d042514ee5a9819703661b5229bc53110520eda29ac7e116ad07163d081c50f4914c64168831066d14be1cc838f042114b644787290f4109161228b5885332d8c28382988a572d540d384eb03c514a63b78b54835306a45ad45278dc6084a292c35500562d7c22b844f015601ec108452391c226ca290c6bf16a1147e0be823a8a2b121424382108a2702f405f820c8a1f10d4219820c83272d4c36b81930da514064c98b5c89f7155c20d854c89f326cc1d389a889eb27444ea821289cb13945b144f182b60ea2277cb5f090e056c22944e996c613545e784ce86170c2c26744e796b2152c2a0823a84ab37dc12a8df889bb240410744db9202278a265c68313c510367e68fcf081a2bfc5ae44c38f522fbc3d344c1939e272410944bf96c2235421b8a95152e2dba25ecda91b7d0d663a583588977192c40644b993662ff44d6411382262d4a25bc99b16b912d64708ac3073d12ce4d98bff136112c634189e8895f0a145ad449996c613345ec84d0892f13345b142379f7208dc7dd444593fe111224acbb9050904565a982b102290e9e0cb83a6891f23f44f444779f123e2c239ca9b153a084a236c8e1163226a2234cb53057a0452233c11516a5117610988bf1335116e50c834688b3223c4498278821f2d4c5c8810e813b027432c8b5288ab3b8477a41d983b2083a225cf4d046a3d3a221cfd9088511264088b58888f235410944458cfa23f44f4440388063f8a221c4031fc111063a5843f8e560d9221ec88f11320f0c5ac443b95062d8221cc6d917de1b6a0e5cb550ede072c3b6443796c229fc6188a82880f2c6420344318cee18aa217c8d3136110b63d787b316dd103e7c484891f1510367e6855f1f9d102e56484cc8813252c5f98948880f23844d4440593962dba201cfdd04723f7a1ffc72f14f90fee1fd8b52877727fc47e83ba87fb0ce457043fb8da6300436a43f991b2083a1f4c6830d710f4647e8394878b28544d843c396b608ac14143bb8cfa287c4f243b98f4230543d143b792a2254c5b743b589062db21d9cb550eda30543b543af96222c5c5b743ad91b225021d4c453178e11521d3c1fd0425092e6fb824b1bf10e960bf850904010e7e4a18c2712810a1e1438b5a86330c645ae439d96c20ce414d428385062d6a1cdc6830c550e5650a89ea813b027432d8b58851b2d6c15b828c86fb0a345ad437788420a6a194c41309a50c96194832504190dc6049864116b90dbe5af844f08ae01ec242821086270cb4189436d935207a44d7436b96b22c744044365843a1c34382436182fe11d21aecafd15c50d6639587a086930a345dd8286868f26c461289ae868b2c644d4434180122afc58a8b42867f209c19b433d928a308c4a4433b95fa2c041e54339947e2904107433792aa253c109432196b6164411881bb05050c7e35e8b50863b15b45958b58862f26e418b431b93ee27bc5b7431983e2265c18bc9bd04250c563608b5086270cac106431196b215ac04d823a861f046408d8210861b2d641228bab0481)) (q (ReplayFast.packedGroup 6 0x15bc32c8de88adf15bc3218dd28adf0b7c3208dc085bf0b5c16f8daa85af093416b8d96849b0b341268d84810f086c05e808d0452021a1ccc39912ba259c1c7856e8af31eec10b85b8886318c410d8653086115de59c864488032ce44b9406188020182026c4010099146e2bc8576895b15e425644ab8b32146a206c599095506162cc818482cb16540b2425984b219a213ac2591a1e09d42c98d26859b0964166858d1a2108de11b840c8b47168c2064665846e1992351c5a30cc91a867c28f968d3f3e1c7ca469d9f0a3e5234dcf631ee91a5e7b18f728d2b3cc417e46919e123c82346cf0b1e3d1a2e7848f1e8d133b8477b46859d763b42340cebd1da119ee75e8ed28cf30b9475342719c3e09c233bce2104e119d66fa8e088ce737cc70446719bea382a337cdc71bb919b66e48dde8017002c6db466b801636d2334cd0f05990966334825919c919a66708cfa85933f9c16442f59fca0b2216ecfe71fd50b567f28fea817702ec6cf42b981763672005c0bb00163682134c2b91b0d02ee33482d505ea0b7405d82691a9d19a615c8d8a8ccf0ae46c442c99fd20b22201cfdb080510367e5840c8ccb3f2420645c59f8e1712331cfc50b8908de7d182368b473e8411b45979f3a168a2bfcf9b0afd0bf679f82fc85f73cf417d444b9e76112c2cb8f468897112c7a945b59d5a16762c38e9885cb39ac17242e39cd20b8a16dce6705b5166e73182d88b0f0bdc2cd859d1cc2161c738459d8b3a39fa2cdc59b1d1909c67188270859f38bc16742c39c5a0b0a2d0ce29057d0bde33082f70b42389c2da8e368b43168472246619c2219766fd865b9bca19666e786439b7a19066d382df9b260b5e1268d80859b349413a424d8b26093416f82d71a8e348c166424d849a35ca2c9cd0d0b1b338467b426798ea099a180cc7304cd0b2618082c90b1a3fd2164c2c91ff90c0618085930b1a3fca2c9c2c91ff508de11b8fb70b263eb211bc2371f81168e2d18fb50b263eaa2d1c2371f7d15fe2bf8fb30b263ea22bfc2371f790bf617e85971e950bf62258f5685f70bec2cb8f4885f7112c7aa42f985f2165c7a242f988963d42172c2e505f2161c73c42f98b3a3a1a172c59b1d290b8e17182e50b0e39da172c59d1d090b8e2cd8e9285b70b6c17185871ce90b8e2ce8e8285b7166c74842d985b20b6c2c38e7285b7167474042d98b363a3a138c27105b216d471f42d98b423932167c2fd059e16d471e42cf8b42392a161c2fb058616d471d42c38b42392215fc2f9057e16d471c42bf8b42391a15cc2b905ca02ec6a582da857309346bb427584ea0b8c16c82cf1a9109d61268d7484cf0b0c2bf8267057e09d415c85a28bef17dc0238b50884310845af463f9f5e142c7d846399e6e3cd431c8f3507de3cda31cc9fb16b918ae000890511b622ba2d4cb5b034e098a2b2c7ad0ac9115e5af8b0115fa16a422b414f843a10640aa814e8acf2d543d885668a87086c05a809b010d13c610c854288e32d7c24384f086c32c645b08b1d163e0d845ac437788260dda1cdc21b073509ee13d8b5484772d64235847104750cbe1978280858f0b1c5b1462996a21aec5fb83148c4f278c60489ea8c4b2d5c3f58bf90fd1043e087811287530ea45af444194821102059c223016511d623a8b608c47203c5ac462190162d6230fc7e716ad18763f28b568c371fac5ab4619901a2d6230bc007114118563ba8b5487970f2c5ae4613800222ba308ca7f16c1183e5438b608c032a045b0423984722cda2fec00511f117e653e8b608b3f2a145b04247848e167a079c0f316a117ce35c8b508bd31adc5a845e5844619d22f1c99916b917864ca8b5c868328741a042ad813a0ab20c1c18103050b8600082e08bbf265c5ae45dd8006188a227c44f16bd104610e814e87930f245ae43cd879a2d721e7c3cf16b90f4e1e98b5c846b08d420845db845a1d222ecc21b010d03b60768b5081ef03dc5a840ef81de2d42078c0f116a103d607a8b50806b086401a4323800a0c8a2ebc45716bd11362268b5e88a7114c5af445188a22d7a23fc47f16c111f623e8b6088f711ec5b041e383c62d5203ac00300e907960f28b5483cf079c5aa44d589aa2d8a267c4cf16c5134e2698b6289a313445b145d5843a1c1211fc23f16b109061208b58847b08f45ac42d1800e0b42121c24316b1135e26b8b628ba71dcc5aa45d18eda2d52004c0091685170e3f18b56821b04345a9410b82162d4a144c28916b50a2e1458b5a86930d245ad4491843618aa245c6d316a50b4e36a8b52858b1b5c5a9426b891612445b640bb85a602ec6948d2b1a42347c08382c5017634a40838d1f1a4234ac3728b531a16343c67c826b19ba031c66f42c596a204845a98d091a1e33e4135815999ba1a6466f40bb8b860b146858d0902b20b1468485d10b8602ec1358cfb19c20b0c2bf8267057e09d42d182b918e62e1463a45d1858a34242e18b5119ea33e405d826a82b333cc67c815904d502ee66e80bb19bd173e78684c11e1d17365ab863d15fa1c6c3f141e183c22d52199c331066608321a2c8e10689172e4f08c2913cd17266d187b51b490e9620f820c806300c401383a4822304445a945c7843223fc30485e484fb1eb413e45a38b46321a162c2c51a2510362068fd28b8b10347e845c3858a3452133c2671965) (q (ReplayFast.packedGroup 6 0x15fa225c639089509b61368666857f1cf42cd426784da1cf413382bf1d690b6e39e82da8b2709b413385931c310b8e39e82e28cf31cf433c42b984da0ae2134c26d04d10936133826d049902ee13680ba85b309b439e826705b11966133826d0e7a19622dcc26d04ce16e22c6c26d04ce163217bc26704da1cf417b8ed88b2b099c13685948ffb099c13685931c250b7e136826705bd0b5e136826705ad0b3613682670599041e1368267020d15be13682670ade37b2337c00b0cdd19b6005866c8d470c043514237860208da332c3010cc9165e18085968d3718fc34d46978c7e1a5a17dc63905f50bf631c8f3305f91fde31f8f5e8feb18fc7b047f38d1e27823f8cb6102fe090a3f7c41316c114065ae820f116e14023f6c1bb037a08323f5c4d31766135a3f4c5b31b9637523f3c833105e084a3f2c23516d91f865aa8293034e07823efc0f5170203ca3aec8db0eb91f762f08c1b0bbd1f6e75f83991d811e264fc87888fb3182c561894086e30dc45ab47d38c9e26b23e7cd210dca347a3e6cb5b036a0abc14545d190e217423e5cb5b056202e414447c984ce09b416b85c909791f1e27581a70f8b133c5ee84d08bf71ac44f4438796b60a4c0d3837c870b0e141c38b6c8bcf17ec2f380fa8f832d8c275819f09a515ce3a885728f7b0abc1be466b91f623fc107400b84da19ac3e08d910f7e1ef400547c18572002a3dfc20b1af918fe5b18f5908423d6a136cb5f1a86351431f826d16ad18fe0ae8b54860318fc5b142678f7e099c2fb83008f7f2d54180804904cd1ef613480ba8ca31a3c32884908eaf2d6c05c82b70ead1ee602d805901e51ede34986050d951ea62e48d7e8f3f1a4c30280fa8f2734840908d1e83db07b42cf47918d1e1a4c107478f83f207744d9478d877e0f1c079478b96ba0a943c4c63d0a011e1e0fc81ef0bc107362e181cd0c3d1c265ab88710e110fbe1f78a0b16b900f601e80348f0702b41f282108efb062c0c385e887f72d4c32b83fa83db07b42fc454f8a9e15323bdcb5b0526069c143477996c6069c3bbc4e3099d1dd615b8b528e831eb4391827e8e73142c4a241b18ad61532043c09b010d025e04b8740832306440d8827485a72d6c1578738836306540d882d28e6b1eb4109419793521cd44d9819704251dce3d787a48c3b2c7432b89a8833b22cc3094191833a064416945599efa3e3225dcb57103218ec13acb570c3a302c30f425996b20cdc2ac84ba820f096408382748ee33a7c759476f9b461f2c6d2476d8e260a8643882a08417368c1058da48ed71c742eb44b9862e12e41a388d70c9a084a3b4c653041d1d9e4de864d135d1d967b58f7c84a30b5417a417184a21cbc0b847639b461f0c6d2475f9b9a375227acf0d09ea3c3a0d6c1b9035a177a3aec8b70c251d6e1138229041902ce04c80b28eb3251461089468eaf2d6c149819b050d1d565ab8817052d1d4e6d187bb1b491d4658c857116c11c76241871c8e9b26cc0cb89a88e9337dc4178df88e8f0a541488b6c82e305c43d446d98c162d4a2aacb59102e1b6214bcb57052e0a4c2aa871316a904e66908d1f026604e410841cf839e15523a2c213062e234c4da47439e0a3c6a3a0c0890bb11cfe78d8f2c8e7b39741528e5e8e772d6c15b8739836a0a0a39bc50709ad0c1e18382e08e6b234c4d981f912951cc63988317135d0f0e15883c28e670cdc10988d312951cc65ff864f0e0d1c9e7b78f811f211c8612482108e3b12045b6471982e6062c16947179032084a281c50316c11c561588b528e231d2c3a7820e8e1f37546f546bd8d7a2d8a385c60b09691c2638985c28a071204281847c8e0b2d4c51287048e0f0c5c10988d313651c165a986570c16122a381c63109211c065ad8283175a0a2237fcb590e46205c31146fd83aa0724311445d96ba0c6418b863b08b91bee5b181a70deb2d8c27184e88de7194c24846ef96a2281c2fa86ed96a218f443885f2892f2d8c0da84968dd32d6c14882a70511157e586855f16b91b9e2e181ad0aa91b764b2896116dd1b6e285851112811b6639386228daf2d4401f813901e11afe2ab86be8d67142c2838940827b0cdc41086b2827704f409d8b6c8dab2b0c12846d3957a1ecc3d2418d928225140ee818c8d9717bc07d44178832105c10646c9869e2f141a942ab84260cdc46a894a81272d7404982aa8d8b2d7431d861f0372177a361c55f0aae2b9a360c41316bd024e049826584ca2d4235fc55f15c51af62678bb109ad0e9620e83a485cf0b9c170441185d60b820bcc17908211aee101820704211ae617984f706991ade21286b58aae15322afc55f16bd0c2e18584e116bd06de01d81b700691ace1db881f066d1ac64fd83ef16b91abe5ae89f50a010a662708b6308260a6207bcb5101ee2e3407846ad89c20c9c26946a9812203ca353cf691efd1a967b48f7a85f33d7479c82f88cd33c4c79246619dd23c0a32ecee91df9196e7628ed88cb30afc75746459d363aba2d0ce9b1d69166e2d0859a8c8737f470946419bfa38622dcc56f1bcd16d66e88de68b3b37446f642df85be36fa126c24d1b3516666c18d9a8b2b09346ca45879b06365217bc2d90b6a3b1a16cc2bf0b3a3ac215fc587057e0b6417b8e648b0f161c74e42bf8b2a0afc3308e2a8b2b164c32e8e148b27163432d8dfe8b1b) (ReplayFast.packedGroup 6 0x182448388a706d225022e9c20f0e560e72273c067047d118e5b185450a9616a45ad83eb0146028426781a909ae02141d088ad053a096c5ab81df16ba2d5c57e829d142a14e43d687b1062e055c2eb815d08c61b9c39a870711a62c7427389b083bf028c0508085115a2d8c29c8b5f02ae057430a85d303be2fb443a44e7813a139a398c2890f9609bc5ac8b1d0e821cc4212c6030f621e92154c5450146028426b8b6309fa141428588a5099e06a400080850a72152c2128539010a028c2eb8b5f0906151405084d716c613f4282850b114a133c0d485750a9600041fa871d16b61ba43a38b5905120aa44578b52884b175c5af84830aea2d6c3a38289084a0aa41538b5316b222be305852d0f2122b65b1854516aa13ac26781a716b522ae5af815709c201ee03d85d6915306a427448a796ba16ac4fa890313d509065b184eb034e13a208acb5316b20264158811500d60902452c5450146028435e8b6309c22d7a415cb6102fe20aa451ca15091d22860ae886d0f5e077a44fc0990221156611b8edd08063bb41288f0108863c5c2e2844b0afe3dac2ac489d8e26205c3d685da90730fd441c472d8e5a175244dc7150e011a4e34986748e7b389414e8e2281771cf405d88891b3102ee05d8db09113368c6d28bb71b2121e67c4881f1f151bae37586f1042521d627082e906991cde21387368b5b2d441f680450b5912565ab8afd10e22222105cd7f0b322d546d68daf041636442c3428796b61254143484396ba27ec2ef483591222874591800887870f0c5ad47f596b22c6c2aa87170c4510164e184048fe30a941aa43fb96a628941fd467594322782338c6750ce237dc6fc8def1bc62ef46f047bd84561f2a1accac306b11a6e5ad81b50f791a5e5a98d0902b2041a2d3c5a716c1166e2cd869a85fb0bf434d42db85fa1a5a161c2c305b50ae615c8db08e7b02ec6d9469b8fea1a6a172c7f51ee10b8e171873d05ca3aa23f7c2e31d491a661718ea285f73cbc17d41df8bee077a33fc0c70cfe2d4a2b8cb2b0ae22d622bac0c70d322d4a14ec57516ae21e414e8b508aeb2d5443a8b568167008405940b596a2046c05a80f48ae715cc2ba46c58d8a2d5a379c6350de51ede41a8b628ee715ac3b94751963a2d6458c87510fe11d3e3a787b68f8f2d8c5648ac30fde135a3aec8fb0eb91ab63e38b628c0b1ab45b141b7865a06da278c60509e118e64ae852f12ce18e22e3c5ef0b8d207e253881e8fd7210c5ad47dd8fba2d72319c7eb16c50a6614c8b628b3309b42cc439b8c6619541cd489993f219f44f346a98d522d423b5c76b16b1225658c8ae882272d4c0898b9b021910ae57e8ae6885310a4215820c9127030c2ec488d95fa2b92445c50f05c1222638685c2910f2d8c189888589c2133a441cf2d05f51e8630587a088231044106487d963a26ba43dc5f50bee0d32439c7b10f4d1dae158830c884b2d7c123876a836308ac0d844238846109410646b78d6a1adc211820c90d727e44f348698186031410648678b361a5a432ce971d3d218e42c839716d9218616b82df097a082c6c843e587ca16ec5ae485f93f2279a088cb5302222e2c23347f79e2e112e3fb8f290895048e09186e516a514865a8831f17d2148239ac7b10e690f9678683e51e1d2176010801f1a42347c09c812316a21f3c5a9473f8e7e0bea42dc40f08ee2d821cbcebf072e3b0242ccec107263afa334cebf17a23b0217cc66905f1137648184dc90af287c305894489172d4c50f848a90ab048437b8b508c33186460786208abf157c5ab48478d0618c442341a58342069410647df8fbe2d4209bc71d026204dc28a40a981520842429cb591bc216fc428cdeb1c0117465aa85f50ba1199e5a88cf50ccd1c9e2cb87f50e4d213e50f8b52909b0a046028394909727ac60289e08f132bf43c4484984aa092c5b640b3861e02ca052c475014a11f218ecfd7063a3f521b5cb590caa0daa423c655092104165a880b9020a03da422c1bd001a0cb401d803484d700ec1a6411f823a047c135830e8b67381c2d98de11bd5210e1458b970505210650c85ca887310e45a94035841a144c01a40fb8c121d3c2f580fa8b8f1d3c2e3483f8d6227fc31f44f18e9e13c241ecdf70fce37e241dcb550526078a38dc35117860d3a0aec15d0e362d5205ac0b5016e083240fc489094a2d841088a9b103d20e61f58b6c906f1ac44f343f78fea3dba11ac3f704690f3e5e183ce906b1444356482b96c2142423a482996c2142423e478f8f1e1022413c09d1351209650a89a88c0309941e6437196c2183c6088600821f014c087426586e20992411cb5509d601140f0482195fa170a40fc0030425206e0e387a6902b2d7c179852490230a0450a89070b0512d650a84b4901b0fb4406429b95860a6a291ca150a45184e107833911ba2404309415d82ba2d7a407ceab1d923b2c2d88e970c891bce34786f28ee71d44573406581de0194078421f91021dca10bcda31b4a085c10f82108a4f1b84293433b86760bcc5af480d85e613841a6480b83c201dc0f142ed85da0d52404c60b0589201e08e811f16d91ffe05682108f1713845af46958b222b8a1fecb1b07f9199e08382cd0f26342231fc34b179a0d4a31cc22d0425168e5ae8afd0f150c0618085a28b3718e434a42f98c7e18e417c457f8602)))) (q (q (ReplayFast.packedGroup 6 0x2d5c43887090d8a084a371cebf0dba3b02314c5f10dc618a2067c0cf0699175639485d485ef175c229855f05ed24565aa87ad0e2618523e9c9bd0fa510ee5b08725153a10ea294cb550f6217c429445fd953617f2488c67d07862d4a40dcd911035243650f89e882eb05d418f490b93f217ca40dc5951035094640e8210846f08dc2e28250903712f43d480c68f771eec3e1821283a3074440d49019bee380247fc22304250fbe57e8b5683ab07541f7831e91f707c40d6821291f3281c280454f8ac6153a47bc6590cb523d60b785e88a5b182c29645ed8d0e17b42f948f39536084a478c95d0425232e50a89e8804f347c42e802704210946201844304a1198e331844290c3286444c47c991b2102202fc60d00bd031e6dd80c710c11cf66dd80c70f91196e76a865a84cf36ec063873d04cd164e0638dbb0b251a2676a868888ab3b5422a424d818e093232cc0c71b7619622dcc0c71b7616e22c6c0c71b7616322cac0c70b291ff60638dbb0ff90b7e0638dbb05bd0b5e06382d6820f031c08344bd9b7612f22b7cdbb018e15ba337cdbb0cdd002e6dd800b1b8e377a201c8cb0805110e465844291df3b5476e48ed9b763712475cdbb1b8523a676a8ede8c1f1df44a145e38efa0c5c10981ef0bc514de470860e867f14dc19f83b691cf073418c4717902e1c5a086c09902190fbe1f7834c85ef02142e140d5889e035422942d99b763b5406382d90cb6233417b48e58c16064c0c646418c820b0a46fcb55008a2d540aa81e189ee0782404cb53143e2022468c4f7069523363348eaa9197232c5b08fd516523f5a465cfd50ae23f5a2d9cdf10b651afe2ab855f0d7e30c457341d5863e2fac18a41cf83aa073a40ec81d04a62d620bcc15502f1177e5ae89f90bbd1fa65ac8de31bde1fa2454c42111511c9e78d872691930fdc7c048c7920a241c10748b595362d7c27088b484d70fb413548bd87da22f2462cb5f05e6055a461c643057d23065af82f3118101262fb804916a923062ab85d6917f0bcc1aa48bd80820d5a07dc687120e03ea45dc3a50fda133a45cc1dd03f60dc245ac55705e6106c2eb48b39bee093c6fc48b184a6372c6fc8dd510a10a3e15881a7052602e42c8828e83fb07a40fe83708ccf0ac405c8386859b031c5a98d0b0f260b5a0acc0c7059a199a063ccdd19be05640638b52915f375c6f58358915b076c0fa8370914f182c512894c914b1a6475b472791061c9a166c2cd020e1f3c68548a196c6106c2c886fa8e9f240c3a7487396c6138420d863290d7069c3f1c4eb09a110ee21d8c250b3d00a615282f30f11009e014802f06a10096013802506a115ee5a8811b0af51f4675f852f1d811f361618e011c2d1f2e75f86391d811e263c48b5c8f730554227475f8c1a015c4a34069879601a41e9417d8f761e8a0a7c17d029d0b0e39e82c2857f1cf415f42cf8e7a0b3a33bc73d0ced09c639e827085b31cf416c46598e7a196217bc73d05ed1d265af8557082a175a39ccb1d15c1105e5af820d02aa2d7c20b851507511cc62708b628e0b141c39c449596ae18f424a466d943e06322e9cb5b0b220b4a2bdcb51007e03da2accb630826138c2694445943e11122a5cafd15c9151628884988a8338142d985bf0ebd14e6001851489cb1394227842188422d8a273c60310e5118e3f38b5687d72d8c27581a7099d0b4e5ad87cd172e0b4a1dacda30fa236921d7c74916ad0e8675f89671d810d667018dcb0b690c76382888f16a5077e4838609128105764fa88fd13d5040630189671285028e7bb84651ef1027e50c809e81433e247c58a9d10f1027e3c8820f120627a2042c15d16ad005e1d080a101460004456801716ae2d745a88afd0c7a21c404286830d0e083c38687e2810b2d4450a886a802f1cf42a58db9114a028c0508085002e0e8477c88ad0b9236442a28b5b16be1de46be82691b3236b46e181010d2e161c25e8dd71b9616745ab8f231ece2d742dd8ed51dc6027c07f8e971c1e0ae46e2866d1bb619c413886791be216cc70d82cf0d322d8c27084d70b560da47558eb70cf61154345886716a6182c68485391156175c0558139002a221c0d487c719be3e6418e86f303be21c467a858d1c06385c1618e9f1d6615ec76f8ef11e0a3c6c44183f710221cf46e58b570b923644220852d16c23de46f1840f1f021ff434e8f91057e165c407855883bf2d5c1d08b5d014215145ad80a316be1de4042853916c6055c0ae8afd013e03fc37381df054504061d08b5d002e15142a588a5142a000405180a1010a22b45b18b5f09c2005444381a90f8e040414e8b5b16ae2bf429c815702ba0aa414a82910172135c04f80ff0b5603042eb87790dce077c4f48907041e11045b0850508c60ed20efc545014602845b18b5f09c2005400b88870352021429c8157074222b450a8b5d0d6227dc4f7834d03be22843d687b10f660ebc38342a996ae18d42e1410196b602e439840ff93ea228a04fcb63013e13845af409f942a2d8c2a283a1010a0284051800109ae142c2e982a907d6040407f8b630a8a028c05084d70a0a142c45284cf035215d4000809f010a0e844568a150a8214e42a58b5d08c60a24398826f16a6182c3c8867d06b20ee4296818101fa2d7c09b82b501e201041b787b909cd174e5b08345031e174c470850b142a) (q (ReplayFast.packedGroup 6 0x844254822308e51b2e10787910d950f5617983d4915f1644573456f82b209b46cc89651bae15bc4578b568a8716342a149a79bc6090a0f2c1e516a92696210841b15c91c0632484908c9728643254217842e17245aa46d1813a1b44085407380fe01cc11e462391c228944a0449f8c462d8a23ccb5b05621d6c380423988f208e224dc49b093e201a03dc07b089d080603e807304011cb619c872c86db0db438b45218a4e14824d1c4550d15224657e81b6821b2d4c086889090532d840bf88289343067c2ac499f943e231c4f0423984722dba4cecf990b2d179e2f3820e9337194c4d447e3833e1f8a4ccc17f0b0921464288920932b16642e4896492df238c4d4489f96a6046444f493f8836135a02fcdcb1baa017c5ab475d947e1d720dbcae718622b8a095ce01059d04a66908d1f025221740db812a921b1a644ca48b18c1a119a448c12904211d660ac87588a17142c5b142cd96a233d4166484f9d9a1a2241dc8c30b7e2d5a3d1cb570b721e8a3ddc5b11d2d1e8e2df88c28eb316644b24749927e2d52399c41b0de9188e20d8886832b16bc0ca86228e1702e43bd45a996b608cc061870083db16a411882330db106560ca81ec8dfb051c27a46d996c60c4c1f5464b8cae26ba004ca17164a224400443ef89121d22099c3ef02662d8a1f7cb59163a0fbc573459f92121ab20f6c59f03da1bf410944498db2122a0f9c0b903e50b76325844885930b7416442379dda3c1434e8f01046d1abe45b86ae82bb26bc61089ac82672d5409981a716b504ce4588b5516be138c20d84cf121228540998b5113f227aa099c8b116be057409941e193f208fa099cb55008a138c20d8b5b034e0fac0f0883b121204ca18ec57501720c7237fc7c30f4504ae0958d208dbb2894385463991c228943ec45438c8225bc16145378c16064a1a5c7ef1d6d08be117854286932d6439188170dfd097619b87330c061d620f9c57503e508fe33e890c83e7213c4f4405f8b3a22ba012c02500bd001e77689511d7e3b0443180070db904ce5ad8293008a069c275850b07d60904196832b04ba095c13183490aea02e4037826f03e62d4c50f860b1012215c4f485fb0916064c4a0818b0d560d2c04e81dd042618e43dd81330f4603b4392872300ce2d845ac856b047d0bd65b08b190a6d0b5616a82f492031c94308435986b2240237fc44917fe1bfa429c85312411bae69086eb1a3d1f4e61087d2815f02bc5b64997820e161a4caceb713273b34476495f9df21972474c09b0bb104ee690813b1a3d0e864a888df0742191441e88c287f72d4c305888f07f522c65b1859116b5057650a815c908b3c1c78d481f937a26c21accde316b2207c45883588cef257c6d145ff8bfe1e922f2c213062e1792008c011001e2112171c67705c509c613882e28cf319dc33c440384e219e216ec40305b90b5620182d48d1323a4344497f91d23bca476c8e91de10ae615c88ec817702ec47642cf9c3a0b3a475cdaf11d51b160f886c48bc7178c5ae48bb91762d8a0d6c1ad16b918a63148b508bdb17b45a849118aea2442147c22b051d21ae4358b628e6f1cdc5b147bd8f7a2d6a41acac7106902ce00f80b291df10845214163810a058a15fc8ef057d1c9e78287268943127c250830e92db25b45af410f96a6046c08747fd9a42347c4bf813884871ff415f41b78942127c1084123836e3e22086cb530246043202ec58500ba090a49ece010c811cfe783873e915f24f445745939df23c021a3c09d068d0b0e2c982c2932300044c5c6830d0e083a4c4c9550c06253225ec4bd0b39261e2da89250979260e50a81de88b7053422d48ef9b961ff211bcf1b1e2e220c22583f71ed63e047be8f911f1a165c2bf823683cf2d645938657111e1cbc2d741e583ce2e040f2420b841623aa46fcecb11dd06865aa82930342237a49ec96f1c011a5e34b81590eae33ca458c4bd000a22c410b44519a4204a468f41999a42347c49e813882f32d7c2eb8ba308a104b60cc81788257347c095812c92df16fc6f1456d92de0afa252cf891f1611dc25384a50ad925fe00286ea86932d6c3f58349017e095a4bec04311a109466fb8df9049f093c128481f9bc638041ac881f1079190e15f864304a737dc6fc883d04a6093c2db497b9bee37e4129824f060500de01b80ee92eb0b947c04973809217ca4b7c5c50c8525b62298bdb089923c675f8ec1074223c24b5c8db0fb1207e3b184bc82eb05d42f9480f953a207a0f0cb5505260782131cb5b0a26098a334c8ef0cd2203a0f0cb55008a078209ac135026d25a670d82ce92cb36b4475435b86b60d324b1c1a1029d2586158837c92bf15e46d2495b8c6a19424a8cec911dd24fe022883a927b08b4375435b86b60d2a1b9c36906e616aa49ace01126924e62c384bc926f27d431349359d66385c1618e9e836f06dc7c54933897a375a2e2c4bd0b69110e2e284428cb719143e5865a92633a84759492d9d9223bc776492b8bfe1e8a492cda31b4a085c11187ba9243385c1614531897a375c6f5435180860e241a8412d825a2db21a9c355170e0d4a0dbc4a5094e084205bc055016e06da19fc531067d247e38986248cb319642e0865a9237191432d41ad96ae18ec0d6827488b7051c18b864d08b51c266fb881d1bf102061418081095d06260c485e88d8b) (ReplayFast.packedGroup 6 0x2bf431e861e81170c5c46984b280eb022c04a85d880a311c40bc403f840e014408d803f006201d206dc6bd0fb5023e04781170206204206cc40112e1023e09e890711c2285409f81170aea1e440af816916b62d4c06c8b63011e2ecc2c880db16b62d8c2c88bb30d6215d44708a1516322b9c570810b064e2b0c4a0410b96c62d7c270842111c2042c5af842111c22c640cf8b6308422d7c45f83690c09067e5ae86050f6e25dc1c0837f0daa1b444da410b839618ca06dcb590d960ac45af82190842042c5618940811f241c09e815f01b21ac45b188e1142a2b0c0ef894d064e0e2c0478b5901b627dc5ae819e8217042c302421996322b82104c9510742257475f41cb8a1625020cfc8bf16bd023e09e8b6311c2285436581cb011d036e5b18835033d03664838394811f045c09f879116a62d6c158868716a2057c2ba890704322b0c0ef894d071604440858b5b0b5618cc047875b0512036c06c834e839713845af410b8702042a0cfc117027e1e445a98b5b0d0e2d440b4815f120e238450a8b19158625344a08327033e1b54397887f04de1e9c385820916aa09242b287350a8e12fc14c8b5e833f2d6c0af81b50db613443c54161811a013c1f6833a827b2b0c50a8b6302c22d644af89c3120e23840818117039620444f5815f0d6227f44f889f5129a2d74187800916b21cbc17f8b5116b22d6c05c8a150f2e254c5a888e116321e0443f8b6f04920cdc09e8a990bb610dc042819f0e262d5a187ca1511c225344a7895313d627d45ae89fd16b62d4405c8b190daa20d4397887f0f4e092419b8735045a074c5aa8a89086e0a4c2bd873d084200845af86c302f10bfe4a789550fea2d5a124c64f080a26d20e5c90702d20a020b0cb6312be270c5a8816115862d6c15880b9120e238450a8103022e0e1c5aa85ef04922ecc1be881113d60a740af8169129a24640e589e5066d09264e18b5112be2d6c05c816105620e1c5aa85ef16ae2b0c48388e1142a1fac14481a9053a182448a894d13ca0cda0b0c95f16b60ac436589c316a202e44838b190432040c08b875b04562d5c5af8b6302c2162c2c78693102210ac0af8b5d15860bac4708a15163225344a08957022227942918337045a0c3c17f824882c32d6c5b1895f0562241c4708a1501721c2c5aa8ac306462b0c4af8b5b05622d8c38580b9043208a45af83a50d96241c4708a15053a097c24c829d16aa17bc5ad8b6304321d6c48388e1142a0cc44a5894102c2057c45189190396279419b44998932277424d8b550bde2d8c0e5816902c2171a24dc49b13ca0cda24dc94d12961834303810a86470a1c0d481b50c1225342b289e5066d0926124849b0645270e4ff86871145042e1bf810a92bf241c3498b528897112c4af8f188fbf108437d8b5e8b8f23844a086b30b8e1c945aa829b08421bd45af47d38c9e26f458e87d310f91cf64f0884b13d615d4358864682f32d7c108851502f1191e5a8830f0fbe0842317c049062912463178647092111ee0ac847a818f1cf40638b549367141438e45718ae22ca45b049a190860a941a6471582a205343c986eb16a51b96306860b0e2a042a365c09d138517de14e84ae85730ae46d180bb04d235fc6be8bb51b49012e5aa85f70095137626e86ca8a87150c5ab410d8dca0432161c2df058507560ea8b508adf28045ad42df85be15ba396c1170e59265616f89c48d931b2410545418a822d8a49cc5091341145e28585168c3318645ac422f874608ba3e0c7c116c51b4613786d083cb0794786481b932a082a00ec01d0032085a35ec023003e085a0fbc18103ee1e9a2decac30b7a2d82021c0430d791c0635c8b5e8c5b18b4380402b89c200aa3f1c4e10c650bee17d8f171e3216ec772865c8e432d8c27088ba8d9309b45b1899513b635f46cc8d910a221f8a35ec3890d9111fe11685ce88f7206c49c439f963226ca178c9090e621af2101cb6108fe2eac23d406780ce016411e417985e205e20f2cf0f07ca1c8209bc8d3073e250c4ae8354826b04dc09a812f0a29067e5aa819f16be104c27183a903ca121410146a982321aa2500c2b10eb60a0a4fdca1f13c11d265aa84eb0e9127ce5ad825710d21cea4f6cb6309c2106c35e488b91160832117c08d045d279650a8b1911c21d3245fc4e1117d07a60f481f91285277e484823e93bb2d8c27684ce8a032d5c5ae8afd16a21bbc31e84950d0e1a0c28049db92ca172410549d98352133a2a4c433086a152413149399b222d546be85c91271275e27e8505100d25f61c4897c813f04fc0818117013d2756285887293a71d3c4e8c441041d229e56188a6939f2c6c57249cd8b763b924e5cb5f04220bbc1b749c796a2010408d80f0938b15bc49044b3942a12ca0abcb5f05d2055a4e1ca15080d209e4138466875b28541d649c19e32112a3a8cb59057a1d424ddc6b1054522ae5af82f3115520864108b568c570ce4315820e80db019c036420396a2080c35d830f0fbf02443ef49ad8b222d6a3e0c511064e1f024d5cb5f09c61ee63dc8b5e903b01a429245418a121f021e7c6e7039e084a059c81d016503b61df83c701d9038e5b1859107d501b65ae806d079e038a239cdd50fd237c42a043cd83021cbc2c2406380b2018c1e6431f96a218f44fc831e81c701b403383cc81bf2d8406f80e300fa))) (q (ReplayFast.packedGroup 6 0x23f40f945b796c6029c684810704da02ec19386c910d6376c707827112d2372c2394541814e34240838b530a82383c2e7826d0c820a522a0c0a71a12041c13680bb1c1e19440538b53007e3a5c2a08a1f0c16110451f8ac30f2216da2a0cb61014e1084684803f1d2e23f42a0857505011506707810704da02ec14a82930cd62d8c2a083230d3519ae323886b1bb609c44b48dcb08e51946105886b1bb609c44b48dcb08e5190621080bb0f82191c4358ddb04e225a46e584728b9f2d8c1938421007e3a5c5aa81a709d6134c2838b61147e29043c888408b6f1b6c2474583852a12fe1498650880300fc74b86db040e0a52191c32d06561d6a14ace0f04da02ec6be881b10d6376c13889691b9611ca053cb63080200fc74b80a7052a16dc13680bb1c1e20d413889690b0609b405d85c90172372c6ec847312ca206c6be82930cd6089c1148313097e10843a783230d1e210225fc83b19ea27fc25f84a10d060a8a2c1c4d91b96376225fc9ff12061a1c4f144a188420c8e19c8322880300fc74b80a70b6e09b46c882b91c1e20d413889690c8e376c6e5847285a725a41384295814e372c2008b6316be19bc70786971bb219c4138896909b211cc158870b1afa09a440d864705a606d414a822704520e944434445874a221a200c03f1d2e029c5b1859106ba2d741f68dcb088a2d7c2708e0f017216dc47e826d017620d46ec827112d21364239881b0c8e35f4149866b04520e941ae8b5d16be0864200884d16c2271c02844459c1e00fc74b80b71b2216dc15c826d106a3764323819b8c8209c2053c0a7007e3a5c10585cf020e210468540a79c1e35fc13480bb10d6376c13889691b9611ca01fc03f1afe09a405d886d0806383a01fcb5b113a02ec13681071a1202e41348d7d05260ae46c88e0f0cd6100c01f81071a16287c0ac8cf501f619f45ab8dcb0b7e19bc3398de1044e08a425f85830e961a04220842116c2227c5b1403f817609b40ac8cf5020e342c50f867d10be2d74250844504d235f40228b591bc6089c1148b571b9619bc339803f0c3e2424380403f817609b40838d0b02b233d433e8a1f0942111407d858308822d845b180bb04da041c68482b91b220adc1348d7d033601142758313007e029c128489f8626150225fc15919ea041c25f8d0a913b002c6e58dd90ce2100c7074885820e09b226ccb591bc216fc26c487f8232024407c43b58e1200741da842a90db002c3388dcb1bb121ae0058ddb0ce120ee5a98d0b0f26093241ac00b0ce2372c6ec48279bc22d6400586730ce216fc6e68dd8904b23841cf478396ae18f4410458d8b1a1e0a0e4c41303920dda408cac309cd07260e482f48e571cac14d479782d623d23c5c725032f05cc0cb427984f2289c41347839076269a3c0c4890bad185e4368616886f2d4c05c82b1113d0ebe48489e88487230c12183af086d05ce0b9894084bb23f412e45458a8a2d62334c66912a11cf62ba82828677083c386833a8c8b254446f88cd0c891bd623284568dbf08ac5ad44c196b2223c3948276866f1304001878285570cdc19e8ac30c060aaa247ca1f091d1a5e05d82b904d209b46c886971af91b6e487891d12891b561d286f4829f1d6c0a7820c884b109460784e68da30a7414446939a42347c42e88550f951a06394836488c7054c231467b8eb623a228fcb590ad6147a2edc60b111e176a335c19b051919460d382868c8f36442e485d48c8311cc4b4462f9b9611ca0e9c1d303921e9a1e2c09d078913f627e850516d913be5af841309dd187e50f87f2899727fc265447b88f616d223fc47f03c9077e4708ac303bd181e47088248c0b19ec34088cd1d6d17be50f88db118e25022c3c1590b0d176e32b8a250dbd17665b184eb09a50d661ac89208bab36644b245cf820e0564685867d19e90b8619582e084d70cb413545c784260cdc4b388be836310540d845bd92162d42153c2a705662db22dbc10702b216be685844519e915e6414820301fa06042bc41ab835615622bcc50b0f41158650a88d91351151e4fc88ca8a8b223c32b85ae89b337bc70244d18e4622720afc3b502bd12fe31886508967242419387d889431ac44f3449b864e21aa24cc9ff114505ce0b9894a88e33c341ed8f0e88a722cc081443791661ff2215c8b30b6e20f220ccb6102d2175a202c50b09a910062af855715c50f861f680450d710e86270851109b10e065ae855b07c20f220eac62f03a9033e1f680ce85870ce410c405f818e372c2da81591036017c5ab864105861c2441e8005042d0dfe4428b62823f047c2468493100d0d3e4638a1512810b166d28da31bee37e438488330af1064e0c982c50316084a19dc7110ba90cc60bb847c8653067c46143238a822d82104ceb312a20824760430f864e15120cfc709033d0bfe2708328852b041c0ac8d09016e33ca124cb6109fa1204101405188e201440108646848f24141d6403d83560cb401e420796c6069c2de41cb96c6138449f419f8b7e20f45ac8003116608420bcca2511c21d344d483370ca619ac4534169953a2402057c60d00ae12d2055c64f137a26d2035c4e116c500be01780ab0ac202ba02dc05b00d608f20afc76f11fe085a09ec2570a9903462508806815f03440574117852a091a085cb5f02aa106422941038b9e000c0f2409596ae) (q (ReplayFast.packedGroup 6 0x11e023834c8abb19544d4451f8ede147a26fc2f304d5017e37c805e80ab250c6158946807b015401e412d844e04b21f8c4df0aba0fc408b413b8272124c09d48519d2e1dc23f1c7e3118520ee18983e0906b1f342ca882f88a2209e37c82528f8318143e086408df3348437c8d1e8f173aac1a5874c8cd33a8475986688f031eec47b41ff9d2e246a011cdf903fe37da010c02300421f423bbc147029223c200dc15102a623c200cc01900361f42052cb6115ce1b042b880a48e9b264c3dd83ca85bb206416e469991c21a622b1c6bd0ff9090e67a858716a21714121454d8ac61532380cb270caa181a29ac82f0e2614d2349cb190a9512f625e87328d1f1914776465f9b321c02226c55b08990ab66f182ac8ca3106c1bf45e98d2625422bfc9330afd16d64a88640882b156c2eb404d925e1052025c04d009502a674f80a88aff378c6f5857f059d0d465ae83ed011a0d421a2c34b0689169678683e31e1d16863e683b50e6502a674b80a887973a7c2d040db9bc62d6474b88a50d1e19443b787331d3d02a605482090ede1712054ce971d6608244a880db0b8901a65ae82f3079622fc015806901510ab649982ac82df24cc25e416b82de05aa2d0c5cf0ca115fe6e585c48a832d8c21385a488872d8c20d8776882b24ec7608eab12190bb61c682ec82d705ac18a43d388863e642bf43cb96ba0bcc2ab83d286a32d7417985570795017e68581071b9637546f58b5716a6017c49e845104a504665b08487082a05dc2b580fc81332d4c04c811908cd08b61a8822d12f9147e2a188c31d2e246c06d82d8857b2d6415e899887df364434485950e9d0e860de8b5a873f246c45987090fa10d5e45b8612868b17044c942ad9bd61cca087ca27021d068e1798356801f2d8c009800f03461502116c9090d62278a102c4d91b9a11ca0face9f0b69075e20d83a0828b2d4442a86370bd104fe11987ec822b230c1da82be81b33a842d0406b96b6050c561806b16a6182c24d406b963201ac5ac82b104561e2c2b5813f158628fc46d86cb079a2a2408a806b0f162d642b582b1045604fc36580010a3e21a40eb83cd142a236c5618409147e2a240fa89170286036208acb5d028a2d7a06cc639158625042048173032e0d141cf874d0c1a08b439282ad136e04542978a890cbe081406c406b827e0a943c58427158628fc46d8b1b0e5e2a24035855f15d501ae5af806b0f010516152806b07dd04fe09f8143028a18aa40fc22f0fd91e2e46d8a3f120a2b0c58c829b142a1e2a1ffcb1b07fd0e9e39283a6827b155c09e481b8d6227a21bec5430b8a217433b428996b60df45d9828890172d7404683c88fff213c3e0861e8fdf05643238d7e8d13364434447e382be1712328c9930ca21f064668eb28efb3b8c4c68ee48eb3138445f871b0d6225ca2f8c50b0c6517765a882130e6a17c43be86f90bb9141e2098507064e1f8a3a7c9330f5213b21a9c08516be155c46242ef85de0d4a3a4cb610c2205a4479415982b2259447588890b0d1cce6e58b570f9a16742df8de30b891cae50a81968e172d4c68487cf0b291c064b287bf020d1bc62e287bf0a8501de3a4807710451b56326881e8d9315d423c46bb8b061fa2357c5870b891aa650a89b484bb285412e469992120c9c50a81728d2f230403d87fe8d1f3a5c4c986510fb63acc35e88b31d3e24cc428403991f22d7201bc039006d041e083896511d622244cb4689910a366447586471afe265a340cb551afa17243ac467b89da24cc2e48d7e833719bc0cd42d38016160c33884d905a519ae00585830ce21fa4169424d910a0932328cecf11d91906767897e8c3f3b3c34446059d9a25fa2f7c7ef0c09173e3f78eb88b6f1a6430245b58d323ae2167ce03059d1676701892085730ae46ec45998572376a05dc0bb1bb1160e05d8dda801702ec00540c7818e16722a1c0c70b6913b60638dd682b305642cc426d82b209b2083c1070b310726276850b09ad029e0538b62834b10840e4414f834a053a006c00d0cf5150636a8b62893705142f7433196b22d84039833087430c9c1d042df85be150a231ca410e5510ae3998b628803126c5b143bb8d1e1242187c30f16c50cee3548b508117054c045416982d22d8214dc29b16c10a563858b5a84e328644cd420b92722d8a0ffc14908c506ae5ae874f0d5e083a053c1b5061501964e78b60807f2d6c0538d09020e00fc13680bb104e372c6ec84d905c625a4707403f807e3a5c0538b5300ca15d4420419b8ce2066a032cb63080216445d98541014e3424083826d0176002c5a9803f1d2e383c14a804505260d740d580a71a12041c5b1803f1d2e15042008295052601142c88b5306ba2d741f681ff00ca19f442041ff96c6029c68481070a82100414a84eb052601145d9858303fe029c5b18d09020e100414a84eb05262ecc022880b0046383c13680bb0d76191c4358ddb04e225a46e5847283ff07ac0ad8b5e83572d741f688fd143e0eec30f8cf500ca03c41848dcb1bb219c4138896908e6082c4ed874f0c8e093434d8d21044e1b5c3788313085638146f78de3067600044b580350eb62d840ff81ab16bd160e2c8835d16ba0fb4193829509d60114181835705e62d7a200cb63014e34240838583014e2d4c2db8a1f007e3a5c3058d09020e173c2008b5e8b9f) (ReplayFast.packedGroup 6 0x14147558f991e463b942cf8dcb0b1611cc6ea89690b6e1154063878b1d3e1efc759800687df19ec5aa8d7d0b661724268899512d21f6c08186a4803b383c5a88b5b16be2d8427688e91d2e33cc1368b630826138442689090c6614243f785830016100c6c88f99081e3c8c7728f7916a634241fd870b0f9e1aec3a78f6712d200742db87e30ce10b4e114869a840b2d745af82f316c2103c5ac8b1d1e463b947078b5b1ef233cc1368b5111d2213474b8b631f3213b44848731082618cc36185091ece2d5c03d85d70fde211c242858305a608142f4802712d2130442a8d0b08aa0fbc42986708bd3231c42644f1886213c223cceab114a19c435e82ac85bb10942688212849b209c461423d8bd211ea0bbc5eb0dd9031612687ee81870b743d4821280f32d6c3568079065a030c0a7407996b61ab4196847880e72d640bb807300f208f201ec0c5007900766f18deb16b20ab43e68b57003a1d8c12941ff91e207fa3f1ceab0fc523ae5b18509036a104c16345f596a21ab44fc89de87d32d4443885f513fe0fa21cec08f0739138e5b184e3034e1354285825c91d327fc1e848b391661f320edc1db00a9190e685837d1b2235fc5aa8cf316a2190c37c86f691731f0c4e7483591c22622352c6851d3e229422a86a48f7f2d847bc840f0f7d190e6bf8d0b19e636441be83e30c851c6638c8212897b378c41a8deb0f9a0b146f188351bd636446e584bc914f16ec3a1489b88fe1d0a417c43106721a4a2a1ccf302b237546f58b5102560b3c417854280bf342c6f18cf30b0e372c2e28b5916a2017c16f415f8042006c0af43ff86720ffa41accf30fde20d22dec63d0b790f8e6858b53003a0f8a41acdcb1ba912f66798b51106a12f2352ceb30d490b6e7bc8f67114e16ec16d467f96b619fc33e889a8eeb19f43ba873c8d4b264c35248ad8fee273422546f791860b1415f40c7897a17241628d7f018d18665ac864f10321862278c4f1041d19de67987ef16a20fbc4998d211a3e217437b86768aa3164c441454d8aa215321f4cb510c620fa2225c6610895164e2c9869090d33be4339461d96b621a41e143fd8e020ff2251ca250c3912765b184130f6d049e58e864a824b3e247c5849d0246128c09281268bfb02ec00543ff87fe083a0fec1fd115a17f23e1c6870f8510e632684388f871a0c19c43ff91ba0ffa309c9230c251ea63e1892a8bfb2d8446b88b90bf91d3646180d8824f049c5b646699b2219a21becd9119e62d546bf858706f9074e0e982128e1733cc3858b508e5b00844c3437d8b8a1ea41be46af9d5625a4452874d13261f3401187da8cd32d546be85c90d5d15f63348eec88a32b0c39783b882fb1c940be43e388a216321beccf316a217143a9854306fa05442be43159eda1cb20c5c18b06290f6e7868f0f07b60f8c27e47819d561e0416c48e591ca2d4a453cf6716be2d847bc840f114d237e5b08ac307fd196e3fb89c107ca196c32e48cd8e5e2b0c305888f0771232e58e8ac311c21cbc19c8a888dff180c37f48bd8caa1862453cee50ce11fbe13687ee91472c7457341af903206bc13a489f963a2b9a44ecb1d0a95200e2cc87e88b5f161c2d789968fff2bf458d8aea8fc70d2c3ff4389871222f23e0c66305911a96346895110ce1a7477686a3108a1a92393c85910c61c7420a46bd9df21af43b787db02061c9a338ceab1df219c21efc19f0fc5085e7868f0f07ca0f7c4e482170f811c9e4c988028ce33a7c3c58eb30ce619c44338eed0d3a254435180190eee0b2423f872680f301e41d4455d963a1572404c7910ce9200e34588028d4b0b2444186a488a7008c22947c1833e15b2355c6ab1011154e478891a822f154c08b40ab964e02aa3b4c15f0ba9031e06387cc8ba71da40ac43dd87ba1f045b185d303cd222618382708f832d6c3e0859116c51f065ad87c116c1174e5ad822b0ba5219646c87908bcf1e442f347c196c615060da854085770aec13a442f937210ba055c8e1142a02aa39dc817123d1816302873b0f811ffe42787ff0e7716c443243dd96a62d8c5ad80b90b221cec0da82b7064208cc24f8b5e81533a5c05443d787ae0f745b6438196ba0bcc1f6838090db3c3478783db07c61d1a435c817066d200e433886a9003200440189a887ab155c1ea481596be155c40a47c589c2115a3dfcef90ce10b6e346884505b61f123b4c7bf0ba900c602080310c7d093608387bf049911b6512876908d91a9646486a490d71d0c3e247278e4e198a42fc66305a91c0e7b5870290ab3aac34287bb0b6d187646c861c8ce319cc78088670ce21f1634e88830d46232416486a59f22165c331469f8d4a3e3a172c2e50d3d1cb61728f8287ef0fdc34f470387ee3e0a348cf071e3919ce78286908ce33c1478e466f8cde19ca005c00b0ce11a8e7e186a28ccb3f0c33246639f86198a052c1b70149013e0278b588277241409d45358a6a2d5a16ec2dd16b1126e341870287ff0ffc5b0400d818600320a1c14309350fc62c583f08a0f1f145b144ed8a0e2d8a063c4ed018d118e2318b608117052c045414182821cb21a2c3450f1513b60ac84ec8407080c23e424d849a259227bc4550d19068e27b81a2861b28944a4404f8136013c18642038ae225bc101413b942a23644a641398276123409c438186060e141a6c0910701))))) (q (q (q (ReplayFast.packedGroup 6 0x10d67b3869e88672d8c21a843316b6164401e89f287471cbc1d14527800e11045b18b5f09c2106c5a8806b092e262c1f489bb1039125e5a880fb092d148631b861a89e32d5c5ae863d0d8912e646484e287f71e2c45986ae877f2d4443883fb077e21ea24bcb63000e01ac4e8437d9bc6372c685837d19e61fbc3878d7f16aa36445ab893d058a017a21dc59d0b3110e62cb859885f705bc39942458e86164c2dd85b2846f08dc2c98f0105f5072677181c880db13e4544406380c601b412240e38f2e038c3d3442382921e5c2ee44119b9617f21f1c7970c1d062e1da88c282d705ac4a1818703150c962118325060a10420efca1503bd01e634380788747206438b88d50e910e7e755839f07421eec3b8439d9d5624c42e7434790a216d2092c0a1024a26f41a3811083fb10ec0fe8212849b16341f1824c8653001c58c85d309710c7e77288a71105057e6f185b502be173a013c1bf076a009a0bccb1908c605e2177cb530dc210e216fc0d90d1d0a865a8867d0a4109ee2dd839c839309ec0a681c884fb3aac2be4043808625ec177825084f73b8c5ae87f70dfa0726755865a805315945f7827c800f001c5b180290b222d6a014cb5716c607245b08007084e0b7c5ac8b5b045615ac0148b5316a22d7c27d855705e613b400b83a30fda221c30582c706fe08744d5850b12122d541d684f083e30c043b282c91f1a0f4a0e8c02100360ca20e4cb5716b617d45aa802916a62d445ae800715fa18f44fc81f10cfa21c418f85270e262d8c4ef89ad16c2109c24b8b5f09c2276413d81c90c16074415045f596c62d8400389ad00522d4c5ae85f516b5174e5a888710c51173e2da87bb053116f611b87bb047916ce772892c892f2d440148b53000e27e44ef89ad16c2109c28484968b531c5c109872310250fee2de8b5087f33be41fc42df80520fec5a8426785be163475082668b3b09b42e987ee8b2f1a24442865e8a3f3e4c4ce45019f221992271cf91133912f67b68f7c88f33dac35344559d42173a201cf990d450c067cc830087ff213c33943f98c3e19ca1f7c4550ce50e86427868a873f187c345439d8c3e1a3216dc9330b650a663228640847b1914777423792a23bba119c265011a20845ae42318cb21e02063c6fb09c5031606280c684130ffc5b04205873a2d82004c7dd001106be0d78b5683371cec5ab41898de211ea00ac22712c5003600a800c818b031433d417b85c621520bbc96903362152014c00700522d8c5b0842702f62d642b5817716a22d7c36f8b5b09f60e8c00b87ed12220cbc1bf417b82ee2d840bd829916bd05ee0bb8029000e2d845a88b63084e2d5c5ad817b01f62c7450a884716be1384460848909a206241d180170fda0b1c1bf88870a16242410e83f9032d0626014800716c22d8c2138b5f09c223041798b5b02ee062411982310626127c0e583a108c2222a0c4cb5f16c200a40038b63084e13844608b5116b605dc35a845f0c662424426417b96c22d445ad8b5502ee167c4264177800e26b45b140a99136220a03cc17716a100a60548b5d16c22d440bd8b570c7a2d7c14c87d3005221c424a81c313f2285442380fb0bc6083c46387c88053001c5ad8b6116c6109c5a88b55034e01e41638029026505ee5b180070b222d6a071c17b0311036e5ad8b630b2216a436c40a981522d5a00ec87113f20072054cb5d1e4616ec77c8b5116ba27e45ad800716c616447cc8dcb1c1e378c5ac8ee31ef22d84679826d16be3d9c207829911d63aac6c887ef1006375433589691bd6215422a868b10ce01e45aa8d7d0cd2161c2ce85011bc637546f580db015208da03ccb5b16c6164421380790656038a013ceab004d057e0af82be8387205c3b641bf9d560afc1cf8780804f147c3c0401d96ba18f413d85290631001e7078b5b16c233cc1368b51000e3c8c43089f91a16007475588e9109a0a8c74b8b631f322424482898b004e2d646f18b5f16ae103c270841315fa0d7431981bf15ce142424a8b17162236443f78b551afe200c2c3866b12d219dc42a88a51bd6372c3c1835906fa190c43788770fc63a7c10486e30c0a246c77782da804f002c5ab401d96c22d6c2768b5e80172bf444f400993421782003ce0f16b63de45b08cf304da2d447728f2316be103c5b18f9909da138420988e9109a3a5c48486330a1236443f785830016100c7b380070d7625a42db845500123b947078b5116b62d7c5b084ed11d23a5c679826d16c6104c270884d121218cc28487ef0b06002c20180070d7625a42db84551bc63d9c00e8b571d563e645ae82f3081e08147918f7909de372c6ea8deb0d5e21a43df88671dda1a7435182c90cc6165c7c888c91106009c17984e109de2d44426890911d219f414f802b03ca3be43a140279a1612f474f8eb3047a0822004cb551afa161c23c40079ece383c5a88b5b16be2d8427688e91d2e33cc1368b630826138442689090c6614243f785830016100c5ab8d910a163aac7cc8b5d05e6103c7918ee51ef22c7439c88470d8617a42eb807b0386122424280270a5a342c2ca83ef16c62d845ad8b5f082613845a884ed109a242431985091b2233cc4748b5d05e62d5c58e86c300f6175c24280270a16211c2f48739038614b4685859509062b9c5788af700123d9c7078e9704da1fbc2c1800b0806) (ReplayFast.packedGroup 6 0x15f2099c0490432001a06dc32b0fd901a65b1841316b2138400381a70ef21354196832b0b9d018e50a800703be2d8c27088e116a212cc21886390ef2276419c88c7087e2d52029ceab04fa24c42c983f90265012e5ac82b10d961612024c03d16ae2d8c0038b5116be138420d8b190092012c19385f104821cdc4ec884716a22d5c5b18b5506a621c42b380070e5e050410485eb0c2a014c46b87170a421cd2029cb63000e17e43088add116a0f3a025c04916a22d5c4238b5f007a012c24b8b548097001c56188e116c6106c2ab8b1905e613840d3877909aa24240258b630836138400384651181012e20c872a80932d8c5af841b000e00f42ab8b1905e6138402481b503ae10141788541000e238420c872a809300f45ab8b6316b2036c5aa835316a221c41158b5f0836001c2ab8b1905e613840068069056205ac19385f113b2159c39b84e909ae06f40dd84ff060a153422088ab118a175c0b1816d02ce0614206818300c60c0c0cd8b5116aa21c40038637009227fc2e883e90bda184a024cb63064e2d445aa887105e61384003881d0e3605cc3588049009619f42ba898b028a014c0ba419b83fa203c56e84a90b8602b4300417591ba09e20b9cb63064e2d44111863706061d620b5cb63007a2d5c06d8b5516a221c45af841b000e155c58c82f309c22384561816b12120cac24b872b043618c420c87ed072e07320b5c03d16be036c5ab8b6316aa106c2ab82f3001a0dfc0de81bb060a149a034c03d16ae2d8c06d8b5506a62d444388b5f0836001c2ab8b1909c200345a9816b064e17c44ec8567005219f450c82ef0426235c45a827106fe1cdc0de81bb06e20c1451f89d3115620dc034416b96a6036c5aa800716322d5c4708271092d036e0b582b116c600f45af841b05e6155c4d580da82d72d7c4508b5316c62d7c20d80070c7224243bc411189c607c2055ceab0b421dc41ef4079942a001c4708b5102e605ac31888c6801b2d5c5b1800d0b222bf4071400d807a2d5c0038b5113f2066c0ba8b5f01562d5403c8495001a242450a84b10c562604412400d96ae05d457e8007163200342108ae4801b2d445ab819b000e05d45af80ab16aa01e40068683058500365ab817516c62d7c27084d7033602ac5aa807905422d641428111037a2d44438803d05e627e431e85f30dde1d6443d835f07560f04173800d0e410a860038b1916a2152c4238338850b2d5c5a8819b02ea2d7c0558b5510e218f44fc8a1516c6001c56188e107c62c6414284210826069427c8370850b066c0ba800716c62d5c5af8a1516a202ac5aa849500f200f417984e1050a1a0c315898110490a1650a8b51092a2d5c4388afd13f218f42f983bf10f6113c40d80850552231a055cafd000e2d444fc8b63034e04444848a150a8e02ac45c8b5882eb2d445b18175034e00f45ab8b5510e22d7c20d84e10b9a0a120bacb6316be106c01e84e116a22d5c31e817512120cb41958257050a151c04285750bee2bf42e1419b96ae2d4c2e98b5116c627e45a989df0cfa28645ab800703360a840da81a916be2754014832885432d445a989f913be05d45af419b96a22d8c4fc8b5313be2d540d38b5f02eb19445b1413390ce093201ecb5d007a2d5c57e80e282232d8c003830b0d25038e0038b1915cd02ae0038b1916c626941f5832d06561b241d7403d96c6164407181b5007a075c5af403d82222d640718b63036a16445a88b5716ba18f400388e1007a21c45af84e1083610144fc8a1501560bc44a5819b0bc500f60888b6301c606d42c885bd16ba2d445aa803d13f228540ba813316be27b417483af04ae1dd20bacb6309d606d42c884d50865044611585bd01c60adc5b181b50b222d745a889f90e7a28541d789ed16bd038e5b1859108562d542ee832701c617745ab842b0b7a2d740888afd02e9038e5ac8b5f09c2275420d89d916ba2d445ab88710c7a27e4003872f01c6066c0038b2716ba0c5c291417596ba2d444fc8b5708562d5431e86c482230ac45a889f916aa21c45b185910c7a05240a3814b084605d4150857512220c8408881a9037a026c2b3820d0e1a26422eecb5716ba2bf45a88b5716ba18f42158b5510e227e40038ac311c228541f186c48887106c1bf442b96c616440d3844308562d7a221cb5d16a227e45b181a70b222d5c31e800711c22b0c50a85dd142a2d745a889f916c6069c2c8822b0cfe0ebc2218b5e8bbb2d6439780ab16be110c484832d06561a641d7894b04ae15d439e85f704de178c0a987f48ba7001c5a8808f105d16f65a98b5110c22d722bec4210c65140646483f70a0112e6755834b073d100e4fc82a2849b1a74126430f836a0c3a0dfc703037d0936201888309720b220c5cb570316093203ccb5113f201e21efc27d125a008400d83de85cb0b94280c4e30a021f020dfc2d50afa3ddc2078b5e804f3a5c01341159bc62d6408a81bf0b790e5e5b1800708261bd426a424d9a16372c5ab8cf3049a2d421accdcb1bc61c3c7558b5916ae0d643b883968b2f25d435084030b2e0b221fdc96907f50e5e4968859072e006c42485b28b9f1d6c11d45b384fa24b439688c28afb0b942be459d9dc609f478086911106166c0e482d592ea1a8420182d50b2f198c28f8f670ec912e625c866283933b8c13e8f01039115f620184e310bd)) (q (ReplayFast.packedGroup 6 0x6d405b84130a121384269832b0eb60a3477c8dcb056e0e1c7728e0f07ba28545b18b61082623ac0da850909c2134c484884b19ea09b405d868108e625a40bb8291053a27ac791858f081e0fc40bf8eab1ef2036474b88a502062d8c2c78b61081e104c7bc88a30f8a120c03f886301ed040e6f1870f07f60fbc433850111061d0c238886d0e3a140c3e2877281ef268c4c980e390ce1d0c12640d996c224a448e892708120ecc471808510560b2c3b940a796c60fb42e48a1516c2142401e8ee5017206d45ac8b1d16be104c27082f309a61b0c484807b1096372c0538b6307ba2d7c1f88e0f05260a446f08b590b7e19bc6be8269017613644b4817b163a28547558b6316c214247bc81b50826103c47584e10b1e228c2698f231ece1f1448484831096218c67a86810e1e1f341a5878b00a601e446187710b8a3a5c03482cc814f0cec4e389ca814b2c743fd836c80ff121c24484d1020501a65ac88fd0a8a223c3cd872304b2215a031c3ed1d7e1f4419a887e807b0f7401e8afd036d017e3c8899e80931e44247403d807a2d5402484950099012601e8b5507ba2bf402f804915cd017e5b181b507ba2d84284805f16c606d415b87eb0a122c745ac822900c602dc214406396c606d4163405f8a961084163404d88061a0c2f4404996c60f7400583ed142a15c45b08b5902fe162c2c7850915fa02e415b81b50d8202941b0882911c6047c0248261044e08a44e3833b01e603dc1898211077a134c198849300fe080403e848d06860b4408487e4809315c45ac817f15fa1d4415e805d00fe02741e28211085e261400187e704e900f61ee8afd16c61d5c0db8b61115e15c434a84210b16163c14980b911462d64414811f007a27e415183950d061a1c48484a0807b011407b400d93ea0f42003cb63000e2d445ab803d0092164458c821908421f0c5208b5f065e138417986330a160034288850911c2038c50a84990bd20a7c2af84570c5a22fc03d8042801b2d8c0248591000e2d5c10c842116a21f0c1978b5f09c218cc520804d001a211c0344043883204041cc87490f320152006c00716c601242c8821916a21f0c24c806316b2017c158800716c601242c88b5704322d7c026842116a21f0c19784e10c662904086800716c601242c88b5704322d7c2708b510f86013401e82f3045a029c2528e9719e609b46e580bb0fde11cc2fe86791bc61c3c2c7858b065e108431984ff16b2010c09585b700be018c68584ed1eee17047b38b191e46003477288af08ae04a423d893d1c1e0f2c0fa88c301b104365aa887100d22d8c0248591000e2d5c10c842116a21f0c1978b5f09c218cc01e82f30c62126c3ac81d50d7e02741c1836306ce01ec086811281b3036403c40a796c60124003859104322d7c5a887c3065e013421084e10c6629040348e9719e609b46e580bb0fde11cc2fe867900c6342c6c88b510df216543b1857f0b6e378c23d8b63009216440038b5704322d7c27087c3009a00f4179822d09da3ddc2e08421065e18cc7b38b191e46003477288af0d7e01ec0f2814510e21f5477c8d7f06fa383c6fc89a30dee0b6413383cb10ce0b7c22582370b2d010e02183e71091018e0038b63009216445ab821916be01342108b510f860cbc2708633148210c4034405f800e2d8c024859116ae08645af804d08422d443e1832f09c218cc5208b53086201a2026ccf304da372c05d87ef08e62d8c0248591000e2d5c10c842116a21f0c1978b5f09c218cc285803d05e63d9c5208b191e46003477285fd1d5623840718a15093217a4140829f0abe115c74b88bf108e10c4316852500f6119405181690cf204041cc8de31a1623c423b885d0e121a1402a870f08f604ac49e88a5009a036a024c00700922d445ab884700be023c19c405f8092001c397806316be13b414d404980c62d8c5af830f000e2d440a087c3093200f40318133000e01240a08f231ece2d7c5a887c319e609b46e580bb0fde11cc2fe8de30e1e029c33482cf05c635f46c88b550b92017c2f78b5916ae21c42768f770b8200347728e97079607d40b580a716aa00f40318b63000e05045af84e111522d5c5a8887105e614a42b380850d7e13920b5c16b00f203640c58e0e82d7001c7c48f8b08ee129c0b9414596c60c9c5a8863106d21d620a0c00700920862099cb5716a2001c2188133011e0ce2099c0490432001a06dc77100f1029e0318049000e1f7c10c407987f20502034cb63064e001c5a88a15011e231c31583690932206c3f8406380c62d8c5af84e100922d5c0038b510e5e2b0c1bb8847011e081419c88cb139e122422b406396a2018c484884c80c7018c0248007014e0862031cb5100c6242442640638092001c03184210431018e7918b5900c63d9c679826d1b9602ec3f784730092118c0038ac31b2201a4685808f01b63ddc6f1803d16be0bcc5b184e111c23aac58c800d1dca17f45ab8b510ef22d546be88710b92150c02f817b0f160d2c09987c3067201e424c86311d2e18b417b877108ee05a41fc88f10283219c49685510a0104ce0038049043101a60318b5716a210c403440db80c62d5c5a88b53086201a60038463118e18e2031cb59007a2d7c1798b6309c22d5c0038b510826077c0318b5305621b2c0348b5510e204cc19c821b0c620bdc23282c701b6) (q (ReplayFast.packedGroup 6 0x1e2424a80fb073607620accf6710ce2d745ac889d15fa2d8c58e88af0c3216ec7558ee304fa211444181851ef206fc0ac8a730fee3a5c26885530cc1085e18a84bd0d42147c18082c9086a0f4a105c40f16ba16ec77186610fee1c0c271830105920f4c7c6847905f23be432e40c59b962d7457e80c505f633d43a9876313f218f447d853c840b3de40c241cd96c616440cd415796a62d745b081cd00622d4c5b18b5d017203245b08157112107361018b5482af2d8436582b111c2023c58c846315862bf42c883c300d608ac0d4820f0da2086c31a82a90fda07345af808505d2055c270896d0a660f3440883170e92192435440c996c223840478b190062118c5618afd16c62d64397820911be22bc5af836b0caa1aa421084e104de032418b877b0d322d544ec842483372d8c0d385490335080e05c8b6304062d8c3ff88910842066a101cb59051e2242092c33b06dd015e02b8010821f048c08781248403048c31d89bd0082002208bc3f509e6162408b41fd8f6217fa0f8cde316b236445aa8d7d0176265c2d041ed9316151a0bcc17916b9079632a874483af164440f861c83ab383c4618dcb0b89007600e8b5c83a3378c6e5870e836b086c18941ab834e16440cd80bd093d066e2c881ec83173b940384183848a246c441823d11923c0427188ad0305062650a88fd13ea27aa0c2cb5f1ece103c08341838eca0c047c683d3059105fe5a98a1f0a6d05260a9814d0292223c2d440938aee024a0bdc6530e2105e64fa845c82eb223c3a0404993ea1d740244173942a23f44708ac30eba110458c808f1312083c18b818f0d5105ae2da81d10531027e22089f5013e1bcc1ab89d282d32bf431d83bb0355019645080650df505665ac8b1b11fa00f450a88e115861954354898901920c5a00ac01504c505160dd87ed06660004175888913a50506441844b05a904e65b08b19158623840bc82710e4a0812099c293034e1bec0078287083a144a096c557060a06c2036c72f163a28540478ac311c21c04408833900d904466c88b551afa17242d785c4821b232408840d98e5e1c0401e829a81771a246c88b551afa17244cb853080632d7c1ee803116ba02ec4488b60817704b40868e9707ba00c45ae8f2301b22d641578de31dc62d8c0da8e0f0a12103c0958909065a0cac053875b070e372c6be8269082202ec77c85bb109a33d40ac87e90e1e25a40bd83fb13461d0c44188911ef2041c7b3412d96c60f740188b5d15fa06d427687b716c2108444a41298e8604864418106821b00c40068b5c820f219c28040d987ba00c45ae8afd1145029e05c857513f62d4a034c70100790196210841300c900f6047833880632d8c0348b5f00620484149812d02522d84189820a8063383c06c803d1a1222146be81070b061fa44b4812916c22d7c2078b6308260fc47b384111bc601a40bf82af1e4614247bc81b507ba0fb424e82f311d604ac0bd858f12120cb4195832f072a1d6c2ba869b0522372c387803101b2378c01e8d09020e01a45b181b502522d842848b5f02560f744758dcb0e1e2d4c50c8909109633d424e83950c16163c44284111c1e160c3f4896902f6103c20983f11ece05fc7918f790b62247418684cd1df2234c2428139033e0b5c3e6811280633a5c77c80311d5625a44528b630f8a1df41fd80a6806304342b880310b4d04364578b6281b301a40948b6116c62d7c06c82930242082c096831281b32d7c5b181b502522d84284812b065601a4196875b007a2d4c24e8a1f121223ac2c784e105e60fb4209817f0cae19d41ca82030aea120c240869b053a0a443a3810d00820e4406c863e825b02f4169406980d20fb41ee8b5916c604a45b08509007a2d4c0da8b5f08260bcc270812b04d62424195812709462c7432b88a30e72002c40486c30f8a08740e0807b041a1884435880a80d32d6401e8b53163a01a45af812909da2d82095c2ff16c504a601e8b5307ba2c64470808f04e20b0a08fcd09132e33d45a982430ede0ed408f88c28243107c096411f9a122d4c2e285630311044e755834b01c63b942dd89f507423a5c43387710a0216d4122888281c73aac1a5878b00a60fbc10b80e2821b2d8c209858f09c20bcc1f683f107ba2c7400588a30d8616043e280910e3a0f641e441099eee01e207bc5970e063ddc20782e4808735f41348b550f16264c3e6802100361da4387403d81720adc5b183dd007a010c5aa838716be03dc1138229021220ea07bc03d07ba03dc5ac41039316132c26d4043807a02e45b181b507ba2c64081810d03be2b0c50a88e1080e279410c82c30842063c5af81b70d860fcc08984e105e60cbc3e2835500f6134c232804282272bc457b86cb11c2285425a86dd11fa18343ce878508d210241a08121067e185c1db410d96c60f7401e81b5043210843db8b5e8213285404784070b96063c1614103807a0f745ac80f7811e0ff205bc863069a1f42056cb5f05e61f6c431855b00f500f601e8b6316c206d424e8b5e815324a448989ea80e322941a2877107de01e443380190eee02a4280403d96c62d8428480b9056e06d450a8071007a2d7a038cb5505260e1c3608823008a176403889090626212c18440a787de219c28088830e863c3478785a5139202b4431819f126a01e201ecf6716c600f40538b610172) (ReplayFast.packedGroup 6 0x3240ac40b396c62d74006804d014202ac20780310c1602546f18a1f0b922bf47718e0f007e3c8c6c888c703c233d43f7880312d221540598f79016a05340a3815102d213d441e8e9701c2069c6be81d10b0e07543e683fb04fa13dc422888305fa1a74072897509c60c0416483d31f1a1d947b340b58062003450f80a116c62d7402680ab118e02cc04a81e10ad6045c20d822b0c161384336850b0f8e0b1c19581bb0fda144c0448b6316ba2bf4026800d0062182c05080ab118e078450f80b30cda142c20d82c709c21f1c19587ed0376144c0628e0f012a36441038d7d158e3de46f18213016a03247b38f231dc6383c04a80311b222d7400688c703c233d43f7880312d217246be8587055a1e2c01f885509ea13dc433815881d715e423a8515098a00aa074c22b056214fc21740e7858e0dfc28589090319039677c81c881c308ac3f582b10321022600187b10f56060423e85a70902120c28a825b054e022409882b48193372c08f40b58a26231c5ae80ab045600c430586d3143e2bf4158809b0ed61b44188818104fe1ebc00287610f3e083c4678409033a1e1c0fc81fb12b22b7c31387d713ee08e2002c00503c2287c3128233049e010405a842f0d9e17ea062c56b022e106c11580310f5a1eac0c081c708fa0a5c14482b3026a0aea059cac30fb229ec3d040ab83862d82050c00d16ba1bcc3a581a916c6003450f860b0e22231c4b58b6108260b1c28583ac812b2d7457e84bb00622d8c5ae800d16be2bf4026860b143e256c44788cd16c20284270809503fa1ec43e387ab12121ca425185e6812b00c40ba8b5d143e0252050cb630826138438889d901420004196875a81432d8c20981a90e961c4416387eb118e142c359870505620ee446784bb100a1c8c38c40958cae2c743a2404d806200345ac8a1f16ba256c02684a30e2101360ba84c10cae2c7430c88c70e8a128c2f3403996c6069c2288b6108260b1c103859f0d6625141dc81dd0e46064a00ec8fd126d00365ae8b53001a00745aa804c803b00c42e48b5d0b762d8c00683270b82364468584390d122d4c3c98afd1dc6383c01f8b5f1ece13b4270803916c23ddc6be899705b625a404a84371b960bec2f7801d014202ac0068b5f09da02ca055cde31df2268c79188671b22265c2e4868905f610e416d896908822d742dd8ee3020e1a7444180ab0e8633d41e587891d2e22dc47e81ec81432d7410080a0816703645b0401d807e383c01885c91a161a246c8843916ba2d4c0068b5f007235f44cb82db12d22d8c04a8dcb05f617bc158843709da3ddc5b084e11ece16ec19385c101721e4c57e8ee31e46164420d811710e61ef44ec850d003a2d7c00684ed01b22d8200ecde31df2268c433801d021e2d4a00ec69d015633d43c489f90b46007407480eb12460d6a055cd91132e172434482fb08720b6c4b48b5d0b763b8c791858d0156115478089930d221fdc441810c815736442e4858d132e1a2417d8b5d1dc624b416f826701fe3a5a04acb5d16a600345af84ed01720322026cb5f007313b41018b60801b2d8c01c8b5509d601143f08085006236446858d7f132e2d4c05c81cd16ba16ec0ab84390d121e4c7718e0f1e462d7c7b3840f1b9611cc0bb8969012a12fc2c7858b001a224400580c51d2e3de41ac878b0099025605c8b55039a2bf44518b58809b211427b8120807302cc0188d0b0d12364421c8e0f16a600e46e5847302ee2d742dd81570f263b8c791800d1122002c74b8f791bc61c3c1fd84f7030a220c42280ab0b2a33d424a804c80b32d7457e863d0bbe26fc4fc85a310e21e2405c84bf16be138420980950b9a239c17b82c1000606d42438211049e039407080e700b202243b58287044e06a43f68313003a248c43a41739ece3c8c43385c916ba16ec771858d04fa211444181851ef206fc3fb86610f02009c07fc02302e603fa059ce0f16a62d8c01c82b102ae02e42c883c30f7a0c845b1859116a60ac405c822b0da2109c6e58b5d15fa2d7c7b384e103362d742dd80311a161a246c884391b9611cc0bb8ee312d217245a98b63051e35f44cb82fb0f1613dc7918f6710ce2d7c2708591056202e411586d10352109c3c98afd09761d540598b1d142a1cbc220806b011e20440f2820e81673de40ac858d19ea27e431e85df0b46039404a84f1137e02ca0cdc19b1ef2072c67a89f90c7a177c2d180e5137e06d20e5cb5d0b7600c468586891b2210e423981771dc625a42e48b5316c60a3c6be899705f61e2c27b8f2310ce1e4c2c6815883871104035808f041d06d65ae863d16be2bf404a80b30d89066e5b1844100d61b2c047823b041e06d40e540b385ee02cc29c4159881e09f4422888307ee2324271830105920f4c7c687650fee3be47804039807e383c0188d911a1610e426c896910aa2d645ae85bf1bc216ec0ab868916a61e4c7718f231b961c3c3e6878b09ee05645ae85bb007e383c0188d911a1610e426c896910aa3b8c5ac85bf0d1237846e5870f0f9a1e2c27b8afd16c62c7445785c902ae2d4c05c87931e46066c6be89970b8a230c13e884511060bf40ec8b590b7e372c6f085c91b22265c2e288c3163a18647558b5d15fa1e0467a849501f618f41cd81c3007207fa0eccb5f1ece103c1fb820a82b322740ec8cf508f6230c0ac41d996ba)))) (q (q (ReplayFast.packedGroup 6 0xcc004844116c23de42098041034e35f40e8858703aa1f3413e89310f160d2c422827b1106166c16a87f71df23c02004c033007e383c04a80311b222d7400681e119ea1fbc401896910aa000c0a88147107a053427a863b000a09bc0508b631bc601342e48afd1dc63c8c0b48e9700b62d8c2708229044e011c13a8313110e06e41d2803b0011016e3f581a71afa07442c381d50f9a0fec13e84f7108a220c2cd86391ef2039416a405996ba18ec0d6827513de27dc418835d085a0704261403380060014137800d143e01345ae8afd16c608ac20d87eb037600cc386801480672d74006800303c233d450f81691d2e116c01988e30da900ce7bc8f231dc6383c04a80311b221fbc401896902a2051c41e8b63000a09bc026822b0fd6069c0e887cd0f1600fc42a8eab06962d742e48de31afa161c0a681d5126209ec27a827d108a220c2cd81190fb6246c33087f7042e0be477c865c802b005402188e30da9005628986d10dcd000e002826f01422d8c2708095001a00c4755804d16ba2bf47718e0f007e3c8c6c8801516c23de42098041034e06ec6be803304d2242447e88c70c8e1f1c74b880303a20fec4b48855000606ec0d38b610826138450f822b0ad6026c02e400380b23aac47e8e97006236445b181a71afa09a4323880312d2229401f8855118e24240de801516c2104c7bc84e10b922d7457e8f2304e6097c3ad849505d233d42d58587055a1dc413d8003016a220c0c2405980b6054c0a584f509ee061444180b503e21684684858700b233d202dc0310f8e287c39a805d098615c40e0888c80672d8c026800504de00c400680a1002a2d842098041034e0254707803316ba078467a80311b221fbc40189690b9235f42c382ad1dc61e2c01f8855002a3de45b08f231df216ec4d1874311060612001cb61143e182c39a84c303ee1c7c0e08213111a000c080857111c603f428a805b00ce0ad204dc14b02a610bc383853f15be0d9202ec70d00621f1c5b0860b0e6a130c0fb871f00ba084c001851501fa238c08089430b56061c17486150a261b42023c1bb037a138450f860b04521d6c189800105d21e4410784dd0bf6011c3cf404196c60dfc19187ea80672d7400681e10062028400a800504de2d8c2708095143e182c026822b0fd606ec0198abd0f8e1dfc3ca832b0a261b4402083650e1a2b7c313882113c225e436689ae808300345ae8041143e10bc366899e808301341158b6304de06ec1958513051200345ae80411102225c57e8297105a0c6c31340419dc6383c0188d9116ba00340f08cf50fde200c4b485c916c6069c6be8587055a1e2c00a8b61009a00fc42a84131ef213846f18a1f1e46084c00185e71df216ec46c89a30e8610247b3888305fa061c0ac861503aa02141608250806708ac3f581bb16c215ac08b8413128a250447181dd04921cd40fb80fd00ba161423a84830a2a1414020813500861fb428980330dd220e407a4043802e0ba41704015943e182c2208ac30aca231c0a189410bce111a002c0a116c613840068a1f0062182c5ae8afd000a005410d83bb0c6a03145b0841301ce06ec18987c70f4a1cd40f4878703b6178200ac00501422d8c270800d00622d7400a8909118e1f1c3d081c106b90056018800d009a026c0598f7916c22d740a6814709ea054441e8005012a378c50f860b0b922bf47718b631c1e00fc7918d9103c233d43f7880312d2215400a821d0086069c6be81d10b0e1f340ea878b04fa13dc42288830309010e5b1841306fe221c196832b017a15bc0c84015807e383c04a80311b222d7400681e119ea1fbc401896910aa013404d80b31ef205340a384f502a220f40028de30b923b8c5b18f2302d23a5c00a81a71afa07442c387cd07f6075427b8ef90b3900567558e0f012a00c46c887ef100625a404d800d16ba05a474b88a5007e21545b1804d01662d84209814d028e13d40a8883d0e2a00146f18ee306fe0cb4195875b0fd600546e582b11afa07440218d090f9a13dc0b940c591222d72059c45b16b9026e0028031001a182c0508b6309c2025450f85c916ba3b8c707803f1b22026c5b0841301ce069c6be82690c8e200c4b4885501661f1c48481e119ea161c156878b16c23de45ae8ee31e463be42dd89a30e86220c0c240b596ba054c0a584f500363b8c422892d02f22142059ca1f0c162d743d0818d118e07041ae40ab83de250a04dc44115860226463818c800b00345ae86f316c62d74006804d014202ac3058a1f15fa02cc22080050c760384044818106ca2b7c3b34089844615ac20d8a1f16ba26f43ee85e110860a9407588e30da9001601f8e0f012a00c46c88b63083608740d58d7d04d2191c401896910aa0744026856b001a182c05084e1143e3aac5ae8ee31e46001448488fd0f8e3a5c3d081fd038a0fec27a821311e213dc0748d0903e21dc44968845110611047bc840f1e463d9c433869d1192138c18082c907a63e343b287f71df23c02002cb63006200343058a1f0142106c073803f1c1e02546c8821d035635f41348647100625a442a870d088201342b58117045613846f185c916ba2bf477181e10cda33d428587c70b0e0cac18982ad0a261e2c062808909ea084c27b80b50a2608ac158809b0ed61b4400240b596ba07847bc80311dc63c8c6c88f6710ce) (q (ReplayFast.packedGroup 6 0x17542cc8d0b132e0b6c4b4885516a60cac1968bcd12123aac79185910836095c141856f058e23046e584af010209bc06e8b591bc2142c05880a305f616fc2e2886d0696230c1ce893107f2219c77c8b1d06921d0c30c872b04ba02b444188e11d2e23245b086a1081e060a000c00316c6000400280b90aea2d4c193804507da2d7c42086b8800b2d8c00081a709d60c9c0018293002a00142c7858b008a0fb45af800d0346007c0488381025e03e2006cb5f05e6068c181815b03d6085403e844d07090006022800307da000405c80bd0aea02fc5a9800d065e2d8a006cb5f16c613ac1d280370a1618ca000cb63000a26b400a81a7008a000c1f68e0f16be000400680010c162d7c022800307da2b0c01b89090c4500365b08f79001e372c5af8ee516c613ac022829307da00c4484832d0656004c684801d1a4221743e786d70019007600e814f109a0c22007c5590a1600da006c309082d00060018b5f16c600142c581a709d6011414983ed16a6000420980130ab20f84474857b01e20034028400180060fb4149804516a62d7c5b180050b16163c4d681a709d62d840008b5316c60cb4195800f16c203645ac400187c2068c01786670452089c2318000805f2d8406c8b58803b364421c868908e625a40bb8b5f081e3d9c7558f2316b237842df870f0f9a0d2c3c58053118611ec4268cf4802713ac1f68293008a21fc484832d065600740098417109a15ea00ec90906262134184400187da000421082188003255c47e8ac316c618cc060802f11fa000400e402f841a00d43af88db003b06dc08187c501a203c2007c75b0ccd00362ad89d6800b2d8c0d384eb008a000c1f68b5f000a0c9c27484010082003c0d1841d04c60d9c0b08034800b2d7c5b181a709d60114149800307da00c4103801d0c16287c01b8909065a0cac42b894103ba001405c80bd0aea00cc0d0815503d600bc196860b119a00345ac402f96c2053c5ac888f00710016018801d0c162d7c1038a1f00060fb402280371212250442b81dd16c60fc417981a709d60a4c25f877b04de00bc5b0841309de0b1c2828005008a0a4c1f6887f020a14bc41f823e800b00ec5af84eb008a00140788135021500ee33e86ab047d00be5ac8b1b0e5e155446680c303c500765af8031040e2d8c0d384eb008a0a4c5a980b9052a12fc1378b59007600fc7078b63034e00c46c88d0b08722d4c344862f12d2215405c84bf16b216fc6f0829504de0734001829316be081c75582f31ece005477284eb1e46372c38787cd06961e2c00e8413081e13bc1638063008e2d8c5af8413005d011e74b877100f23de405187c50216221c10d89cf14ee29cc4c188ca80771ab42678b6108422c6c39781950c061bfc1dc852a805f2d6458e83490c32031a016c41308ca1f140db401d96b203645b04015800600c45af801d002a13b4450889116c100565af804507da2d8c50f802d113200bc022829307da242426380a7002a03ba017c03b0d7100b65af8b63034e011414983ed040e00dc484804716be081c5b183f105e6069c275804505260fb448481e110ae001420f815513560b1c00a83a903d6035407680cd01de01f43da802d010607cc11089f5044a2344256838f12ce0e4c01789b301bd011e0f081a1000900760018b5f16c6011414983ed16a6080c5b0801d03121ae2020cb6300ca04cc5ac403b91fa24da01bc6b9034623f44ab8856803b2d7c2098909002a21342d6401596be0bcc275808d078e1ee4189400d95862424195833d0eb60a2c137817d032500161958045062600dc131400380062d545af81a1000a0a4c5b181a700ee35fc0068b5d1c1e00fc018803b04461f4400a84ed11222d8200acd911b960ae45ae8eab143e1a1444c8cf50fde161c239896916ba3c8c4488b611ef2007474b88a5002900ee0018b5516be0684002803105262d8c0d38077001a383c01d84ed16c222445ae403b9b22372c15c8b551afe2d7450f889919ea1fbc2c3847302ee25a47558ee316ba3c8c4488b611ef2007474b88a5002a008400d87cb033e24941f2816f05f61abc3b884f7001606146f188830b662112019cb63017a02fc222401596be103c7b38b5d002a1dc417d82c50f9a1c3c0058de2800b2d8c20d81aa80072d745b18005135a000c5af84ed11222d8200acee313262d7413d892d020e16ec39f400989c20c9c174804306be16aa002c00500062d745af84ed11222d82002c00d00062d745af8b63064e1384276841b10e62d84274837b06d2110402481bd008616ac45d82a50436023c3154003801a287c5ae800316c626b4018860b15fa2d7c2708005121224141ae8421115e18cc28586f316222c5c46387110382087c27384c30f661eb418d8317063212dc31d873511a602aa002cb63006236440068a1f16ba000c44c8cf508761fbc4d6804d1dc6383c79189371d2e00145b08f791b9611cc0bb800916ba000c5b189ad001500266f1870f07f616ec27b818511063be43a14005943e1fcc220896b00bd000e5af800d16ba1bcc018800d000a225c13780a116c6138450f804d16ba2bf400180091212231c3e3821d08821c345b0805908262bf411580148013000c0a88147107a2d740a684f5000a09bc04a8de3001a00c4755804d0b923b8c5b18e0f007e3c8c6c881e119ea1fbc401896910aa) (ReplayFast.packedGroup 6 0x3d9c50a83ed1e46103c095802d0a163de409b824700763a5c3b88ef900e23b9444c85bb0de60d7467a84b900be1c4400681c111061e9c020c7430f5a1bac0af403b942a1b6c1e8403796c6163c0188b5f09c20bcc130803b008200c46c88b6316be0fc401f8d7d04d22d542e485d5100625a442a8dcb0522378c5ac84e105e63d9c1f68f230826103c095802d005e0f6c7bc8859006e21645b18b5f005a3de42858d911afa09a45aa85c90baa200c4b48de309c20bcc50a860b026e3be400c8df71bf2008c0cf883304ba0bb201bcd0b132e07c477c8019006e044c0a583d10056094a020cb61043206dc35f84210afa1f14165807b0162145c28c851d02ca146c0b1806f0096034c2b9403b806236446be826916aa17242ea880312d2378c5a98d090c16265c0f8803900622d7c3058dcb052200fc42a8b6309c20fc41798a1507da104c095802d0a1600bc1ed8f79026e3be401b403996c2118c0ef8ac3028611b201bc85916be103c7b38b631e46044c00c83d1033e0e3445f403583be1104035846c80372c7450a88d300361574463401396a6182c50a801310ca05fa019c44108d900be5af89b3082a13f2013cf6716be2d847bc840f01c60c7c0c2401f9df22c747b38b5f0e8201b40108ae5003a1cd413f87290ff2201413a8561003e0572010cb61081e3de45b18afd0f8a3b94019401f841e23bc4c280fb0126291200ec64f035e057200dc8d30f1d00667558f230f9a0d2c25c818511061d0c1ce85b511861dc40888e96802b3a5c0c540138c9a14ec4d8400f921218e45b08a1f0c162d8c196831308520874163850b075a1e44472817b089100160028b6306560cb448480011afa2d540018e0f006236445af8f6700262ecc0d481bb09921fb400a808d16be0bcc5b1832d179a24245aa83ed006205d458e86c300f6175c00c88cd16c2223c007812d04ed006600583c9066e049a00acb590eb63be41978395109a18e467a8b611ef2161c207812d002a00c46c880011afa09a45aa85c90baa383c156803f100625a442a800316b23be46f18f2305621b3c36380870da2013c6e5811301c6008400c877700363b943be824f131e14d42f240159b960072009c00316be001448480011afa2d5470780311b22007c0138031000600045aa800516be007c1798f67143e2d8c5e689091d5636446be82690b9217542cc8e0f007e3c8c2df88cd16c23de4209840f00162c7432b8395109a3b9457386c3029233d4165807b0fb61ff42c380850d0a0b6c4b4802f006a2d8c195832d1d562d542e48e0f1e46004c6e5829d05f600541a5878b1d2e036a01acd09132a0d2c3c580531b961632017ceab1bc214c43e68dcb06961e2c2b68052804f0e54426863919ea2d847bc8587081e009c0188d91000235f41348b550b92175470782ad16be103c5b18413007e200c4b488551bc62d6400183f105e63d9c195832d179a3c8c2b780130b1e372c1488ef90e4e044a013cef91b9600766848eab0062364413485c90baa200c4b48cf50b0e0ab41a5803f10aa378c5ac8f671e46047c08980e3073a24c4010801b1dca0fe40cc801c803f182c5b1832d1212164421e841b058e142c1dc800f16b20cbc31183ad16c21e4410e812c801f1ca42518808800b00fc707803100022d542e48d911afa09a42ea85991a16265c16d896910aa2d4c3c98b630656242475580031e462d7c7b3800509921fb4017800f04363d9c5af803f00622d542e48d911afa09a42ea85991a16265c16d896910aa2d4c3c9890916c63c8c0058b1d0e7221347728ae7007a33d43e28b611ef2265477c840f0065003e5ac8de303e20d2c6e58ef9109a33d415f839d12620fe4433801d1dca09f42c98f01110603dc22587f708a61e02002cf6716be00fc707803100022d542e48d911afa09a42ea85991a16265c16d896910aa2d4c3c989091d563c8c002801f16c6003c263858f000a000c5af83f105e63d9c01f8e0f006200045aa85c91b2235f413485d50b32342c4cb82db12d221545a98793179a242475583ed1e46009c14e82911b960bec1a5800b163a228c50a8395109a1b0c77282cb19ea01ec3c580850b1a24c413e83f90b26219c44180f70896005474b80b71235009e2df8b63001e131c002800316be0bcc7b3803f1c1e00c40008b550b9236446be82690baa1664685899705b625a442a8b530f260cac1968bcd12123aac1f68f230026378405d87cd0696002c58e884d0d863b9467a833b138e01ec3c587a30fa2048c1b789310211007e5ac8de303e20d2c6e58a15109a33d42c6839d12620fe4433801d1dca09f42c9888301ee112c3c080271bee37e401187090b6220cc1558879003d00ce03f84b90f1604a2017c32b0fda02340dd832d07da04fc0eb830507aa224c5ac8351137e027450a887c803f3de403c401d932e378c2e28f23112206245b08f791d2e061408a8550802b02a449383b280271d6c4b0400f800a000c5af82f31ece00fc707803100022d542e48d911afa09a42ea85991a16265c16d896910aa2d4c3c98b6306560cb45e689091d563c8c2b78b591bc216fc05d87cd0696372c2e288c3073a24c41fc886700162c7439c884d1dca1b0c2108cf504fa175c16382310b26028c0a0400d840a2d82002cb6300062d7c1f88f67007e383c018800116aa17246c88d7d04d2))) (q (ReplayFast.packedGroup 6 0x7d44bd874d001500460018001000a00345af84ed16aa110409c8b63064e0fb445f838b0c162b0c047813b08d9003e2768b5302722d8c19384e105e608641b9857c801b00145b084ed16bd002e77c85b5048a0fe40904005800a0c7400280b916a600340058b63000200d45aa400d8062000c0008b55000a002c5ac8b610ad62d7c11580bd16c602fc287859101721adc00b800d001d002e002831d00162d7a007c0b916a6287c30580bf0aea02f428987ed0eb608743f5840b04de091c009848b0ca61c44044400d96a62d8c19587ed0eb600343f5400b800600c400080050172342470781f116aa35f4005400d84de003a005cb6309c20bcc75580310b92364413485d50b3202e4684899705b625a41a5803f10aa2d4c50f8575065e27844208905120e3a5c067880d0ee233d40658d1f02be0fe4005844108d9002e6e58de30b723c8c08a859311063c8c0064005800a00045aa800307da2d8c0188a1516be0bcc270800b176606a40de81bb0f8e0044439841b060a230405880150aae138401887c707e20bcc1f6822b036213ec5b080290ae215a44f2860716a600bc04e80d1056222c200acb59163a109430c80230c12005420d846108be010c09e401596c2118c1d188bd041100460088021006200045aa8b6316be1384002800b17661f1c0d48011084a2c742df800305e636446be82690b9217542cc8e0f082618cc00c8b531a16265c16d8969002a00fc707803100022d542e48d911afa09a42ea859916c6000c0028b5f05e613840058bb30f8e00440d484250032342c4cb82db12d221545a984130c66285479180a51b960bec00e88e108821c04400801b003d00566f0861901761f3400a806908ca1f144e740159df200fc42a8b5f081e3d9c7558f231ef2005401884250e2e0072010c0d916c1007677c803f10aa2d7c2078b6308262c7427082f31ece3aac1f68f231ef2008400e827504ca009400ac1530116097400a402596be104c018842507e20b7410984890eaa073c2eb88710ab6275c0794023884a04dc0e982dc80332c7401881a9142a0fb43058657111e14b409b82470b521e442ed81b30c9500465b18b5f09c20014018800b17661f1c0de81a900060fc41798f671d5636440008d7d04d22d542e485d507da383c01f8f2316b2378c401896910aa00b401f8e0f006236440008d7d04d22d542e485d5100625a442a8de316b22d8c5af84e1000a002c5d987c7037606f400183f105e63aac1f68f230826103c3198ef90a0a00ac1588dcb00462d8c0058b5f09c200145d987c700022d5430582470022000c5b18b5f09c20014018800b17661f1c0008b5516b200ac6e58ef91c1e36446be82690b921754401896903a2378c7bc80188047342c4cb81f10b8a0d2c011802716322384365860708d611bc232807304760ea43e285d704be1d6c0b18ae50ab60b9c0b6803d13ae0ec4030818f04f203cc24c8024804f3aac1a58f671ef2009c07189cd073d00b65b08f7708c62c64470802916a6342c15886cb132e07c46e585c5069600b43198ef913ca00bc30686030dca0264233885b01ae1f2c08d802307fe11fc094402f91c2285409b85650b8e0152016ca15034a0e9410d88c7032d00a65b088e108c62854305802902861e4409b834f00aa12442e340239d560e744618df71bf2008c1258833015a09741a3401987da2d8c5af84e1142a0bcc018860b026e104c319840f007e21541f88f671d563c8c01d8e97117e0064148824b023a1f340388ee511321e3419d8524805700c4707800300022d546be800b03522d8c5af84e1000a2ecc3e3803f1b2209a42e485d5100625a442a84130c663be45a98d0903e20fb450a82f30c1604dc7558d9104d217242ea880312d20d2c305824716be103c7b38a1516c63c8c016803b1ef23a5c03887711dca22642dd86f306ba33d425c805f001a07044418041098500460ef803280172d7c0028b6300161644221400b802200ac018800116aa00145af8011163a2d8c270800305e63d9c7558d911afa09a42e485d50b32383c01f8f23082604ac451850b0d8600b43e2807b091213443ed8685005e2d7c1798b1d0d8601ec00583ed0c1600ec292809107920cdc325402f9a16265c16d89691df200846e582fa805703645b0401196c62d7c270800500062d64008803116c600046c88d7d04d22d542e485d503a22d645af84e100060bcc0028e0f0b1e00dc01c82b10512089c0178b631b9600c40028b5f1c1e000c0008d911afa09a45aa85c90baa00fc401896910aa378c7b38eab1e46103c095802d1ef201145b1800516be04ac0188b591c1e000c0008d911afa09a45aa85c90baa074401b802d1ef2142c20784130072372c01f880312d221546f184e107e20bcc7b38a151d560fb4791860b026e00ec74b802b117e3be400c824b023a1f340388ee511321e3409240459a16265c0f885c506963be40718ee50b76062425c8e97004e1dc40b5402f96c208640db86bf084215f43e282cb00f602c40b185170956059a008c7c706fe141c20e8b6108c600440ef860b028611b2008cb530ade004405784de80332d8c5af841309c20bcc01783db10b20e340cf801880732d4c30580391d56383c0188d91000235f41348b550b92175440189691a1207c41a58b530c1600145af800316c600fc42a84e105e6) (q (ReplayFast.packedGroup 4 0x2c642c8832705e60fc427084ed083621cc4ea838906fe276427f850d03760c140048043060e0de41ba88c101a21d2422c817080132d8c2c8841b06fe06ec18284e10aae0bcc05c83ed04ae22ec046807507aa1a5a000cb5f001608ac0068b1916c61644002832700060bcc1f8841b10e60dfc27f850d037a06ec182854f001e002c0018b630b220014193841b06fe06f40dd830510e61384115800d163200045aa83ed001202f41a88097013e2052004c1bd03760c1420d87ed028a0022007cb53017208bc15881d7100e0c94183837904f100360028b6109da2d7a005c005001a002c5af84ed01b1002e0028b5f09da3ddc0018b63064e138417983891ece383c0188d91000235f41348b550b92175440189691bc62d6400685c1007e3c8c6e580111a1610dc4cb81f1024617142f780130016000c0028b5916be383c000800d1ece003c0088f23006236446be826916aa17242ea880312d2342c0f88b63064e13841798389086e048c6e58de3132e171401f85ef00261e4c27683f1002a15f427f850d002e099c67a87c30931005658c8a1511fa2b0c14d88250c0e238417a8989074d002e005801508a9005e1f68255049625ec1288849100e0f5c11a40159186094c50a88fd158620d2009c4ed1eee2d645b183270b820fb47078e97117e) (ReplayFast.packedGroup 1 0xb5b16ae00040038b5a8003000c00580050062003458c800116b2079c5a9861916be2d8c02b80b90e5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408041008848000040480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408041008848000040480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408041008848000040480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 186, 207, 210, 215, 219, 228, 234, 243, 250] 0x408041008848000040480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
