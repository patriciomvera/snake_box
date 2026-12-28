import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21842c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1c5)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0xea1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x14227448821) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xea19431825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe618c29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e43b869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1b432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f470881)) (.fork (leaf 0x115197) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (leaf 0x34c3985b0ae15029c43026)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232462889)) (.fork (leaf 0x101163) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1121ef)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11318f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2d4568a5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1161b9)) (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c54869)) (.fork (leaf 0x10117b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c63897)) (.fork (leaf 0xf21a432829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1111c5)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394668c5)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbc5712e0)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e440879)) (leaf 0x1ca2d452825)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x73066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f43683d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101c7)) (.fork (leaf 0x1c61cc35863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c6284d)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3545a895)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d80a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c436831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba3344e88d)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf616c2581b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d236464889)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb155b2b4)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101df)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xf21642a849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10d197) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10e18d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x108a0f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c440871)) (leaf 0x16a2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x72064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43a83d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a815) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x121892))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10817b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2b81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e470881)) (.fork (leaf 0x1422644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10e1dd)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2b44e88d)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1111f5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1422744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2644b893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11518f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x120810)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21e434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1141a1) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11a804)) (leaf 0x1da2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f44087d)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de3ac738e3)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x111195) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x107169) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0xd219c32849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5a034)) (.fork (leaf 0x1ba2744a88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1141df)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1be2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e09f8ad8878b0e0c2d7413995b22c5409c43c39c76393a0c1ce9f03063a821d7cf2b075d0ec62aa836086d30da479a43af86d23cca1d6c9f313e22bc21d4caa1153a2bc21d3c5bf0b650e8e56b882f0dcd0e7e550884515890e763c78a2c872f16fc2d6438d87722d0c1dd437b95ba155418643799db613cc76e43759e3e171c79043699e5e061c798435b92ba25dc1a743558faa1f4c0b4434f914a25121a2c6e515ad0d0e3c78a2c83df0864134414783de2b72098c131028e05b2199c4e7169213a20b1c16302d10cc64748168865f2294515432d853209c2195cad712ba1b92194c30b060a059a179c31505e50c9e0bc87cf0eaa1d3a191c19b09c10c860c7823c862305e43aa878b0e9d09b61388b3904d90c3e1f483e502d50c360f48adc860326a44d5816885ff11cc2da42fd8dd22b5a17dc96d12e22bc217cc955129a2bc217bc39f0742059a17ac6ed15ad0bce1878166828b050c0a2816a85e3175c04d823285df0e6c1cc816685db08f4598823885d317043f342dd87220e3c0b342c188ae119415fc8c9128d0af61b5837102d50aee0b98ad900f201f40b5805b00ca04fa15ccf511ec1089e1138db2856f089c6d842b5844e36ba159c2271b5906860d08ccc8563068466542af83423322156c1a1198d0aae0d08cc4835306a465f42a9835232f2153c1a919750a960d48cb8854706a465b41ad835a3282150c1ad193d0a6e0d68c9c851f06b464d4287835a3262142c00b1921070e0e18c3e8503070c61e427f838630ea12ec1c3187106ae0d58c1e836306c4607425b836230320dac1b51801069e0da8bfe83472fc40d181a717c5094e0d18bde84a32b4443e424f95aa19c2122cad50cdd090e568865e846b2b4432e423195b20274117c45b026908b60b986a711aa1a6a115c13915b108a66e282ed1b8d089e6d380011b51089665187631949084e0f28adc84232b6409a80290275083e02a8adc841b01fc03c41dd935a26bc0b44061866e018419f41c795b61ecc5b587b0836f305c60c81af8d662b7a0d6cc9502f2325a0d4ccb3196a06760ce8adc834b328c5958ca4834333040c08cc2833f320463f8c55164a315a005cc43001606e40e18c7b033e30bc61f8c4f0016070c0d58c7b033e31f46318c6518aa315c6258c3d038e30b20cfcc6d18d6309458c8c268017077410681c3188206e461981b7184606c460a81af034206940d481ad033e002c7af8f5d1749002e0058bb2833f067c5e041ad835a2f2a0d4c1a917b106960d28be8834306845fc41af835e301a106cc4318a507760e181b90356319c6348c5518ae310c6278c3f1862071e60f8c17162630620d1c1a3179a05bc5e741a383462f420e1cc3502f630da0dcc1ab036e30820d5c1b9038606ac0d381a317e62fd45f68be117c62f745e8811f179d070e0da8c02837306c460841b7836e06d40d78c04836f06c460941b597f6000c5fe41b1981205cc60541af834206ac5fb41a1834a06845f341a5835206945eb41a9835a06a45e441ad835a06bc7ae8f5b174506be0058bb0835b067c5df41ab8342069c5f241a1834a06845ea41a5835206945e341a9835206ac7ad8f59174106ae0058bae8353067c5de41a78342068c5e941a1834a06845e241a5834a069c7ac8f57173d069e0058bac834b067c5dd41a383422f0c0d181a51eaa3d4c5cd41a580162ea20d1c19f176d06860d081a31eae3d545ce41a380162eaa0d0cbb9033f2b4c5da400b959e2e9a004c00916d2002a0c6c00916ce002a0c3c00916ca002a0c2c00916c6002a0c1c00916b2002a003c009167a002a002c0051602001a0c0c00515fe001a0bdc00515fa001a001c00515f6001a000c00115f2000a0bcc00115ee000a0b9c00115ea000a0b7c00115e6000a0b6cad515a22bb20b5cad3159e2baa0b4cad115aa2ba20b3cacf15a62b9a0b2cac30015058e430800282bf215c005415b90aa002a0a4c781000d051e3be800682671dec00341318da2001a097c695000504b6345800682571a1c00341298cfe001a093c67d000d04963208002824718fc001411f8c76000a08dc0070c6e0012089c0070c6a0012088c0070c5e0012087c0030c5a0002085c0030c560002084c0030c4e0002083c0030c460002081c619001103f6307800881f717a400440f98bce002207bc301000903d617f800481e70bf400240ef85f60012076c2f9000903a617a800481cf0bcc00240e585e20012071c2ef0009038615d800081bf0ae400040dd856e000206dc2b1000103660d8800481af06bc00240bd835a001205ac1ab000902ce0d280048163068c00240af83420012056c19f000902ae0b38000815302cc00240a781620012052c0af0009028e0568004814302ac002408d81520012044c0a70009021e0528004810b028c00240778142001203ac077000101ce03a800080e301cc000406f80e20002036c06f000101a6036800080cf01a4002406580ce0012031c06500090186031800480bf0184002405d80be001202dc05d0009016602d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a4415942af9d1e0aba0c1ce8d0306122474c418383063a92114cdc304510a9e6e082a6854b36fc15242279b76089a003cd89000d0a3e6c3828e84bb361412e425b9b02096a24bcd55092b3504248cd2d090f347423fcd0708ef33cc155c28719bd0a8e64281b6850f110423b82ab0546329c641828688ef333c668444198de0ae66228c58834f2f740d3428197b6069a0e1c2b903860a047a341c383863d3a15cc2b908820a047a2444183863d320c2c1851e12121c77f4185830a3c4a15bc2b71e0e121c77e42b7830a3c4215ac2b51e0a121c77d42b5830a3c3a159c2b309123a72159c1831d510abe15784891d350abe0c18ea6855b0ab42448e96855b060c7514229855a0abc1148dd0855f12546ef42ad892237b2153c2a7055a08a46e742ad892a3772153c4911bd50a9615282a704523732153c4951bb50a962488de8844f089c15282291b950a9624a8dd8844f12446f34007844e001c25e8d96800f001c6d2428f856e0a3c25e8d94851f001c6d1425d856a097425e8d9284bb001c6d0425b8566096c25e8d9084b7001c6cf425384a60abc0da8cab054d094e6678cd4836f06dc15682a5051e32a20dbcccf19a5069e12e847f036e096c0d38253092d0e8e32c803f15ad0b0e000833f00c211041614035806200cc01a83a282e305e423b817702e102de0b980b7012e01e2237c17308dd15361c185bf072e2ce42d9447182de11c22a3c173013601e21cfc17300fe0e1403c400980120e7a29fc297109114e63e4822c8a6b2b5c3738b7305e904f62d98b390b5904e609c813c89c3138457245318fd62b7a297c7e915bd14a63f78ade8a4f1ed456d4521800221920c6c18d0c2d147e3728ad68a3b1b9c56b451b82f61b5228cc0010585145e0bc81708a2305cc03c4115822a2b5a08bc11715ad046608c8ad6823b047456b450f82de00aa181c005060514362718ae489d313a457241b3830206ca0f3c1e715b907660ec8ada83a7074c56d406b800601aa0eac1d515b5075e0eb8ada8a0b05e43a745018f662b6a27fc7ad15b513f60c68ab889f7002456244f98fce2b7a09bc13715b104d609a8ad889ef05cc34d44f58e322b6214dc71515b109fe004861e836b0a6c13f8c891916320463f819f09ea09fc644819f18fe3204645872518da31c462d8c43036913d656b814b18d631c462d8c43036909fe13f84f509ee09fc62181b518ba311412e847f036e096c0d3849704a62f6c5838bdc89ef09fc62b8c5b188606d227acc5518b6310c0da41d183a22b6a18cc319063e059a275cae50bb62b940cd828489cf033c065816689cb2b5c41486b105f90e8e1d18ada89bf2b740ca821289bb25045c5894689b72b740c781f3028d136600485f90c3d04ee09d8ad889af0d741b082df00ca05aa26aca2d171a289a24bc49717dd0dd61ba8f2489a70dd4791427f84fe31da0dbc1b7183511fe23f8c28899f294451644cd813a0a7411944c99e02295478143739c2e0dcc70c4461852e11843888136897f00140b544bd9b1a0a5c6c544bb9ac234fc6a344b9833613a225bc33f160a0cea055c0ab042512d616b83b4896708ec11984e9010e10da0f6c1ed15b912c65408a7d15e112be16b85bf098512b62aa852289531e2c3c88168894b2acc33144a1844608840b344998f261e540b4445f88f614ac261437d89ca2b92142c55908bd06e60b78644835b1d643f341ab91aa23440b4413f95b208ac58b813e83530f9c1f18aee834b385c1be8e18834325145c789408017069424c81a1035206c465881ad0016310c0d58c4b050a067c62f400b850a067c0dc8c6318f2002c6494499999e33620d2cced19d6126466d81a519b912660d88cad05520ac4150cccf19ad06c6150849904fe31e40d881b918c91266647827f18ea31ac6368c8d19022c9c63f427f8362318462181b58346311a0d8c1a3035631320d1c27f093212840d881b5092e068a250c1b71839126623f8c2a892f2b745f6805717d5001e6cc80071b3512566e980051ba912466f088af1bc51226749845d1d29121e77b85431df10a067a0818d1e85070e7a480091e9506e60d58c51038611fc0dc8c2e83570a0424381b70355121e23f8c2c836f305c60c81b701062b5a23fcc25013e309a0f4cc7f19021d0439d816c83cb193437240af95ba079405781e888fb05ec0b544799db6140476e44718c9a1912237c8db0d4a1a6a236c19d013e08ca235c54700c111a604a816a88cf35446a9880115bd11961ea80e707b5117e17584e088a3265c4cc816888971ebc56d44458e3e05b2221c33f00c2132c26180f5016a05aa220c0e502d510fe3758ad6886f13bc278816a886302fc0618166885b124c248816681f711741b340f9800a03ec07c8302884f07ec56e426b84d609cc59d881e884716fc23d85b4883f290c52282d7066d107676d89f91db9106e20d8479144d106e51389a715c9105e14c826c881b2b9417184ef081313ac59784e4872f0e0c1cb44058f761efc578440195ba0ec42aa837b06ba079407280af02d50cc6475833087f722840b443f99e4e177c79443f791d6250a0f5cb2d03d50fd64d289a302d10fc66848d1e827b04f456c43ef95ba051c597830c87af2b6414c813e830b3c2c0c28f0c87a70a440f743d19cca0fac73343cd9db63b745018a0502d90f2e56c829d027d)) (q (ReplayFast.packedGroup 6 0xc0434744b5887a255c25a417f82fe1d8c56d400389e61424572816b1406000a361c43d128d1b063438ec08d77027435446b99056292427e46b7967e0ee235ac2d50d411ace09a8b1d026d1abe21e895307711aa61ed8b4507b11a861de8b11076d0ec602a83b08d3f02741ed440195ba100456e804d0aaa0d84033837a8d3b0af419d41af90521ac428f4083810606ba07dc0fb128d13863e58a8714f1065e0cb84e08007000c0b6469b911a148234cc05515b11a5e4ae89428803015420043559282168445583548d2b10f44a983b48d270a741094691931e1a3e5518a7880bb018c02e81d48d1b027409b45498596059a08cc22b010a04d208bc117011a0462292c5250a9119c622d809d07a9111638e84448ccf25744a2457181ee05aa2abcadb0ec228f427f439f81360e7a264c03303a112260cf82a30cce31aa140c281091111fe3388570855b132433882ac856b0a0415a41838ce2060a112c2250aad089e3178226854b18bc15241a7844a069c23f8d70854f18bc15345658c5e15920dac22503690a1e0d38225050d06c611281b0892b069c1128494890f08940d384868d17069c112847f1ad511de11281a708ed0aae11281a705550a8e11281a70545067e11281a7033d15fe140857e830b0a040c245538502154a15bc281056d15de26485768ae713242b942af8ce20aba159c6711d0a0aca344c4c91d611a1e2648eb28d0b066c11d468384de2c8c138468195b615040e8803d00820d1225dc4bb1a5634ca33fc7ff0ff605b233ecadb04f20742225cadb0a4e2dec225467b86e200e419e438d88560e3233ccc810e4a31fa0dbce3f07a206da33bc29104dd19d60d3822519e211da337c36d06de2bba158c2bd05c20d9a129cadd0522066c0f6400b844a0ac41298cef0aba19bc005425384a6002a2aec1fb19b51326755848f1d5908966518ca50992089456f44c982fe2b6a140c4c915ca157456e41a78cea069c1d182808ceb2b6c1408041034d19c6744843d1d0d19be0da81b0808f011c016850e850b0a1457245f983e617e2336c4e90c3205aa334c45d12e60f7a333cc81029631fa331c42b084900be028802f0a1d19865b8851c808b00b4022850e8cbf0b3c32c465d95ba014c56e85590336084a32cc2e70a311956019850e8c97023c03d45b78b6e16d21bbc37702d5192614882688c8f340c1048d048c8b14f42e2818c836f391c72c8e6a83472b7c2978b790a61067e0d1819f036d190e04085de8c83388431fcdf71c1518f668187b91a0913a604083e9071907ee68181fb1a0900de56d816b0bbe00dc0ec437d95ca0df45a384e88c773af4767463995b2027409a4637948628a231ac31d062e059a10bc215042e059a0b0c27d04ee2bba0aecc8118fe05740b0816a8c672b6414c81348c633974737407b80f61442317cdb505b236da300c0530c0107be14981ee825713fc09585008c5b28dc5208af08abb3c042ae8f028c5734cc6a346298d4613da313c52d0959189635f84f68a931524291462395ae258c32b862195ae1ac441b851e851709dc145826c818b2b5c38e86ab05f9030606080c502cd187e4138615103d187611b8b2d0471183610c860c8c3728d451741d995b6074c59481d88c330b541f283bc8c2f018418746158f1a1e240b4448f891e269c572461386722d0419e461195ae1ab438e82fc875b253c4ad83ac8c1f209c3c7881e8c1b031c2d3460b80be018c08e420383fa080c187460993ea27dc0b641af835e2b5a303c23b163608f20f5cadd03d60c32302c78f147a28c2301c2cb0a31180601780c50a1d17e60be81d68bdf087c10e81668bd700cc2e145e9859e14622f3c1f303ee0c3a2f2c2cd02ce05dc241821d0bc7065428b45e1891a122c0b345df83e607dc0b545dd81a2114c21245c385ae150419b45c1890616ee2df85b48b4f0a4413c82728813102457245a1915a25022cfcebb1d990ab67578e8b0559166e7348e788b2f390c72d45959c8639522c9ce1d1c65163e6f98e0684b737cc706422784b6089a2c5cd571ad5161e6ab8d708b0b34bc6a1447788ee347a143c28719f5125e6708cfa892b0a1c67a449199c233d2243c47f092e35b223fc47f092a356223fc47f0922351223fc47f090e34c223fc47708fe348223bc2ab08ee342a155c287055633da106c17300260b74106428785460a1c671402b801e00340b78051065200aa03cc173017e01fc10b80788b07239c35181730fa21afc34d4581930219ea220cab50f890dd655a867485732acc44042a995661f0a0d1c1a3055106de0d18c71036e110464342a383460a8c15c8c72830b06141ba448989120dd22a9c1850aa515fe24485528afb3b64774457b9dae3ba22bcced91dcd15de75a8ec68ae73ad476245719d060aca2b7ce631ce515b67308e728ad738ec72845699c2638a22b3ce151c5515961148dfe800f35dc00345639af2001a2adcd4f1ac5002e0058d168563002c68a42a998e20a8a0d1c2a903463122154cc4518b9070e79c81c285433ce479e41b1836233fa129c1b119f9002e0d8800b1a0106d61298ce48363156c15082b1055206d40d88cae8ab7094c674455784a6339a0e1cf3b03850da6796836886eb3c741ba45539e360dd2269cf1909a512f678b84d2830b3bd40c244899de6061215bceef056d0ad677682b48567) (ReplayFast.packedGroup 6 0x19023fcc9570a3d1fce126816a8b6f029c0b544fb92f213ea28bc72f12e6252a144c7d70a2e0bf2021c5cb0b6d00b6016804284df09d4144826e8f8b27f45008af08e8f05fc0eb44bd897a0eba345c8c912e61cc233ac7c5188619d22c9c7470b25069e62187c5034d15ae3a3856a87871d1c1e1428798860a1a24acc430929121e62187c5090d11de62187c50d150fe662187c508ed0aae62182aa833f310c0cf43f18f8a0fc2005c7c50016349c69e436987f20da21d7c3f9075d1fbe3a38e368fdb1f1469247eb8f8a348a3f4c7471c711eae3f487ab067d1fa64b1865b0a3d010e021850e8b6716cc59b85aa8f5710f43d547e7806600aa3f2c091026d145e21e8336809f00cc027418b8316145a3f1ca3d0f1e28a22c3c58704b9074656d803d03a11f862a18a288fbf0cdc3eecb4b06690b160b582bd058a0cf20e8cadb02ee15040e847db81ee036606c816a805300a403183ee8fb30af4309427f88b209fa101c541066907fe10181ff03511f5e17e8b6d05e904c627c81310a611f360bb85e28f8b346410d8d1a897734fc6a584ba8f8716fc1c585aa8f030e542eb85a98f0216a23dfc155026d1ef6031816a8f77176413f47b980760dc434747b585ae1c3c01283368f671b0476947b188f61eb62eb83968da710ec369458b8b16089a1d1c2d70f5901061d1804115b501e604d838500f11ebe14986f304d11eb62df84ca8f57010428f47a78166036430347a185ae0cfa156c59505590f761ee8b1b07bd0efe1878383077d1e7e6a882491aa51e6e14980d104d11e662ef879782fa0752290c1690daa1482244cc4315b231ac33c82aa8547310c151848886ef34d46a38376878b175c1e2478d92a61e260d589428eb302743ac47878e42383a3c2c8a3115205a23c1c09b07a91e065ae85ae8eff1f1c3e4816885470a8c0cf867918d91df6353844f0ed9065e57285e105d6065a3bdc7930a091de612e8d5b1add1dde1c081668e9302f40b5419982ee130a051c3b501460ef20b8c19902e109763a4825c844f1d24113428f8e920a3a2b1c7490ac5001e3a480068eeb16fc23984ca8ee705ac18782d107750f662ed809507b11cf656f86b10e79013e067804f0a1d190e1de83b905a2190a2dec5b90b7a1d0a0c6c5bd031919262fe864880e701c403982328ee3066c276476f87be02241ea476d88520dfc212467d95b600f433e476b9052207a3b4c9990e2d1d9656c8055027d1d8e2a189b1091e130a324c677163e19223afcd030f7a34121bbcd5d1a561612001cedb1dba281400141a59c2e38640d283768a4f149c5b7850082ff05fc56f475d800a05b2058c293047202c4119475b88be14ac05ac0b509951d661498232878f02441e34757915a1a1a3a9c19d06211d3e3e8822c8e9b1f3c3e881688e97156402a835c8d5b1ab457245138ac2144c51646ad8ab20c8a308cad70d5a2dac30847499afa0a0c6bd41b1836233c467c47479c5e0e1c71640039db6000c76e474595b6209c2ab432395ca1754191474383f207d457746a58d4a13da3a0ca2f1702289a142cae5050a15641758b5b0a191cfe21482d700c11cf656f8a87106e1f3c39641e78052018c0f3473b89421c3c28b46c783561b1a39cc86d0356148239bc08305e906e602081b88e6b083c1094471821211c2356cad70d5a1c7421f4207830211120ffc1ff040e0c3a343c8df12e62502238c4a908e118be03684b48aef2b942e9848f0509156e2ad8d3f1a9512ce38785bf027911fe2598ae4856711fc2bb42a5856615da12ec25d054906c60d88d128aef1a1c2bb42a78d0e3b0a114c2a70c5e08a47004733854e37f2390c2a71bf50abe74082ae8d4f034c39045618ac22b72141c6a715be20fc1418ad68d4f2b6c41d8ade8cbf113c22e873087130c5c1c4865e8b37234c270410b8216166a2fcc5f915b500be05c802e8c1b17fc30646458f921a9c27b43a79342269c1d344b995ca175425c420d801a08321c7c48b071d189647086248007142c00144e38872191207acae501ca03d427142d98f8e1d543c4850484a30b641284497844a125a398c957128d04ee56c809102751cbe45688ab02d114de29e853715dd1cb63aa84f88e5739fc1574729891e26842d5472780a6143a390c0d502cd1c6e32b83a3066d1c6656d864d0aad1c5e3ac85048b370424465888d0b351c562ff89408e27047458f81148e1f120424181668b7716ec2e0848102cd1c1622b842484172b7402a8561061a082c1028aee857f255c15f46f3819203340b3457388fe15ca378c43315dd1bb620e8ae480af015c56e43c795b204ec58683c68d1339ac0c1c6891cf6060a202cd03080a3412375cd0304163412374c14f0e4a2b620aecad705fa2dac21f40218042007c6408c7f02ba053c56b867915b1166e22888710a410ab62cd82ac8dc72bbc2a581f906191b7e455849887f7229c1fd46d98b562d4c2d8437d8f262694513419395ca13c40c9837c8daf1b540b488ab128103ce079816a89132b5c62b84888dab237447081688cb322ac46e8942871f0e3c16583050cb11b4e018833688470e0c2eb84228da309bc58f826886c70d8c5a283608d972b5c41b86ca8d9f033428746cd8c9a06e2365cad712ba195c28e46c991a61b1e4ab89428cff354433f8d528d8b2b6c13c81d28d1f0cec59f833889e7))) (q (q (ReplayFast.packedGroup 6 0x1a6a075c43d067e0d044ae80eb15ad171621c85c505ae0ef244dc18f03da02f605e86069127020c1da475b85ae1d6a444c8d305aa224a2c3c4b70b0d1dbe46987308cd30f9416f86688143028444d445f863222220bbc17708bd0b8e57281f303ee177c171876e8887028c2214691950a237c34848b795ba15543cb44df95ba155402a84de8ce3175c33848b58ac2083c1ae88b396960d7a197c32f11632e5c51448a78ba6178409e48a395ae10ec08b489f814e02141ed47898e5e1e22136c27904d922760b383290e4d1abe4528667128a2b5c04086ae8d6f1adc1db489b81521adc44b4667914a199a03bc07701120eda44ccad70d62255c17e4897815202841db476f8ede102212ec2a3044a33e441a825c89ef1f2427b484f947a28a228cc5191db51c2656c8097109d07560ea8ada8c8f027c09b40ef9a06341456e864701dd04d604f8709026913360c784cc912b0e1c1bf89429077257446f883a91270e1c1f286a090ff0c3c350479783ee01340f544d995b60c3c2f3879689870c2426c43b18baa16b2115cad904560ec40a240ad816602b426340b5816a130a1d8c87f076113662fe847b0aaa14ac291445588aa174426c489186c221fe072835c89db0b8427647ed852e21fa225c18f08950e4e1c987ec911f026c43c488b831e05aa444c02f02cd221641387610a010a7e14f827e89bf0a7426f486995b20e8443447718bb60bac3b84883905e207a077c20102d5038e07780e28a1b01341b040e381c614320c4c175031210ba120c2410cdd22064b984dc8e5b1f1c396487f833a084a43ec55d1069201e56c8055053a201a225c201028d04b63298535025a112a2e7c5cf15dd09fe2e7827e90f7026c35448798baa066c11946858baa1a1243bc5330959065e57285d3032d0f1e56c8143078d201e56c845b100d21d6026837106c521ce6ad828e90e3123c513486d86ea093a434c15502d521265398a26904b006c00c801d006d15ae712856a8fef231451746c58d8a2b6a3b1c763144d1fb618b87cc8fd7088c064826885430c2c42441c38542070a3f4c8a514551f6e414881e834f34fc0d347d78e66383a157ce6d055d02de10f80b68d3f175c34f421d8bae087441247838bae1e0a382c3070e0906b656f87c7105206b23e2c19f09211cee71287468e73025c2884643870606a41ed402d805a059a2b2ce5f1cdd119e4b9894685f735446a984670fee0bea2b1c43b0c85065e009800f032d10be00b80130e75043e450810f0e7108a64d287c7085d001e003822886d3158c2b242a186d20a822b5c7e90ad51df63f48e4c8e8f1fa472541b183621fb2147cd75051d11f668787ea83df11f40f7452f860e1df20d1c1a30a5d1a663a38ad888e311744b9869906c1109608384708173120c212402b817200aa289c7d715ad11d62a18512871311d41c4433386662b92122c057048919ae02b8ad50cd511de05487da844f11dc11345198f8a3b72025c04b02aa08aa16dc2db0a31219e1d0816a90cb0bdc027c313009d042e085849890c70e8415e45878b0e2b5a298c5311db51f962e5874287432b6437487e485ef0e8417b47ab8466021c11d42f785ee1c3c21245878f560cea1bbcd5b0b0d097669f8376834f069c12e41af835e2b5a3b3c973128d16ae38785aa884310843b3446d88da244a430c2bd02d60b6c1b246d98b7e1b6242fc97310051fee6a88d5308ce1fea42ec5bf05ba1ca242dc70f0b652166149821904d111de6958476907722944b9894a8f3717fc3cd451792ae145a3cdc2190f3520b618287cc8fcf0984132823283af1f9c41941d583ae2c0c0ea47ef9c461fba3f3ca3b0f261e543c2883a818f17fc06341d195b609e40e844cb9902055463f44c589962ca426246a5819a1f9a0acc15702b1142e35281688a1320b456c447d84321ebc0ca8858879b3b6c76e83cd0a16142423e48598192033437981770e751ace3598ad8900f201c56c48578076080a42acd511aa61fce12487f290a7078c119484f853a04d2426c2190bfe16a2359c09d053a1aca424c033067509366a88d530cfe093412484be908f35446a9824d04920af241fc2a71da5031e2278307018d093e02b824e8f871c3c3e144c7898e2d74260483d9bde380c1b9859290771144517428d851a09c2264cadb0a82132241ccd73051d019e03380f2906b34343f5483394562e54513478387361e0a418ce210fdd1b1601e86c4905b0a74118482b8a8610f419a430386d60c0a02ec05d028120960ca84cc8a6314c476e43f187e234d23b1c7631455208e1f88584903b0dfc40dc30f08d1134e15a83af89a60eba40cce210fde391a40bc3a914f113262648ada88d30f7c1ed82df08d120566b7825c901b0fc469a8d468edf0f7c3b78570901700ec1b8833a90130274058415982b22bba047c08f0a211f3617285188ecf104c19b46418c821fba3a8c33f16120cf2243c487044d1d1e0658099026914c6284850b02d514be298852f05061d1a217c7510ece1dea212c21d0f990dd61ba8664805700c401540c7872a10bc0638424900f027435948058436183c56f480392a622944a546bf95262a3457846458d7e1912270c9a1154613822c9c58f0b25200643b89c88fff1acc56c47fd9aa209346a947fb8fee2bc2302c98d0c0906b63588a95035919067018def06e6) (ReplayFast.packedGroup 6 0xb6a1fdc77f0f49022e0b483fb0115143624785150fc10ac615e85590a1a0ac2033c0670ea10e4e2b083928c0f158402c433d86d60cf22d7c54311660cda0d2ce03034a15a22d1ca270ac2084a2c8c9451722250a042cadd03da177c04280a5047914d6168886e89f7229451d88b0899325cc3d286d6834f34ac0d344698ac223e2218c2330476021c2ef43f7808214d21aacaa5108a294c27d426391821c5a061c5610e69009e1318027120a2d7413383c480eb0b5c5ae87b500ea01c603683b4804f01c401380bf00ea034c03680c915ae2b6446f8973128e16fc25a4027920a009c06a870e804f24141fb807111be24144b986871102251c21e83550906241403888af0902123c218816715ae009c01282d70bd60cdc56d878f018611d43f68adf05b2243a1fbcad9019a1c3a038c90500e211cc5724071920a01c424084830d4e10c456b83f704ce098c5ae83830bae16ba1fbc4830fa61f542d18a770e5e239c48d89428603113c40e425f860e236a038c07101aa2414069870e84af1d243034071920a01c456c80cd01921c3a038c90504ce098c0388b5d0789030e3c7888280e301c45728add0bb6066c1424071920a01c406180bf0e1d01c656f825715ae20a456e8071114a25743b5835b112a1b2c28e8adb0cb607642f381f303ee11a2038c9050906241424082d715be2b5c414890504ae2d742d1859100e2241423d859115ba099c131825f04ae138c1f4891907ee22bc45585f90c1e0c0400680250d020f941f48add091e1c3c445879f05b21dec0bf84c88d030cc40b486a309ee027c38382330d86063c3ec43018602059a038c6a9013e01c4387816f0df6234c5338331077a1adc21e808309f21cb40bf868115b51bee56b88290c52247456b882912ae1b2439884e50dbe1bea48ec3bd0d6e090c21e86c301061b7c37d82fc86030c0417845f995b615042fc479f95ba06743f681470abe07fa1fbc25f120a11ec12b826709c624642d1891b12860fdc47483e507d22b740b4879f06f9246e5ae847b087a12d4036870f06521ed42f5854311fa2b6a48cc3e507d22b74456879508361e7e2b08511122119fe3cf84bf0cfd17e62fc8ada922f0c3c35b46fb8df6207a2fcc5f90bce0c3c01d81d88f7f2b6402487be9203290c480469786621a5a17fc5bf05fd239e45286968f430b5c19f87a111cd24562a1852b1459244e21d803d0b8524460ff82c2921316fc1c189088fe325443f8490f8b061cba485c52b0aaa148a484c5d70b69241e46f876692070cfc21e890285131dc414440d781ae02cc0f649038676010425b851c8ed71f2c333895d0df6240c3b5439395ba07dc46842cf859e0e4a482c26704c616fc1c185d70b69240e3ca87930662251c4a186f50c521b7a3f8c95f126a12c23d2c6a30c490b2616482da8d030d143d286808e5b1cb456f418b9086207a0bac19b08fd05260ba818a826704cc0a487f08f9b15841b1466d8b7e19b230ac2d710ad0c060ce819502ce05cc30a816906020c9a19ec2d106790f861c1830f07c11546387816705de115616687cc85ff174c17f4315862a195214ac2950aa21152480c8a511f923fe06b87bc8063030c018872683db2b740f68b0f028d23f63c788b088c7118c45a48f991f612a447c88ad116123ee4d188ab145d23e625483f5145916c62e885f7043216c2288c5f704fd09c63c78add052209c20c8c749032205aa045c6d50c9501f603e808b0a2123de0ce877a895b0c6425641db83e605f40ed48cf873e059a1d8c5bf08e60ec20c9cae50baa11cc0c942b1856205aa361c4290d8521de042861c90d3060c1e88e6a88cb2b642eb809d053a119409b889f02d5130656d861509fd03b607680f709811e5e35181688ee3010417a45cf8b92173a234c5d708d1075656d817d03e6075200fc01f00320e1c18786a884870ef421e8429128508d6020823481c32b5c01f824281bb038406e42c385862b7228bc72510d104b60968ada87f3232428b428985122b5a12ec3f904b91a6e3cb8adc8c97264434d444b8ab21dc20c4c44b15b9003e00781888c030c2443b44e1919a1382217c00f085d02de1c880b687370e6c11180bf0c9504d614b8134863f0c74300402f863e00ba322c8cf0c89043e084810e91e710a42f5426f843209ba478c01d003203ba477c023003e03ba476c297046523ae4758628801325d4529800891cf150c458461b94a2186a472c5df03a9018e56e8049028e018c0a045d98bb217343a14817861e0f72258c4b1102d1eee3dd81a891c7127c38d48db857a23623a4c1ed00b21d2246cc365161e0d9a420c84109f9189e23d862691af046c46acad9088a05b435e84f491a3013418648cb95b2115c02a8118918f10ac03f83b4841305ac2ef8209038d217e464885e85c30b84572486f86d60cf419a88af0616150c458886e91170134029816b0312059a161c1eb03da0134445423f8152022411f40dd859e0374161405983da016410948b1916228aa460c19d042522ce51e803d15b51d2e2ac805511661d2a45fc45d089e1372426c9950fc5019e0518067077902de03f80b68f4314ac3d04395872a2132437cae50bc20b8617086ac8c6f1e3c31b43d587020b2c1dd4017802e004417785d707a914d629a82f50a3a020c21e83b488a71174229894490af0dc442b469b90de)) (q (ReplayFast.packedGroup 6 0x1be037814b0576179c0f981f71052015c01385fd062a04c4041877307aa128404784930c0104c62e38533052e015c17481290dee04c409f80050dd2177a0a5c29700ae0dea05dc95d052e015c19586ef0dee2b640a580bb027d0ba617482f502fe1d8433e42bb8bce0a5c414805707720ef42b1808305a20bd42ef86f70dd204fc013417793261c5a080c219078901be299829710520b5c2df87b708f60edc30c817701461d6c04180f108860e8c179803b00da01fc037806904060bd437b82ba81e3257414b805701060cac37780f102021bdc09f408f862a023c0b347b785ae16fc1da4427852e0d0c3b08a3d0ac21edc213830c8c6b18d423e49259ace009a491c2190161248640588db10ad247e29585430a8a28a2417c82f0c9a1bba48ec8d314f11c161c584290e09016e08c805a8ef7052c3bd491b86e61cea48ccd470b090d0616b8340876f0ef435083b715ae020c21e88290a3d21de56d852d03a91036572847308190296052887692230084077490b8f2628a220ac8af08ba10544a048db915e10f420789428b9307dc026806a8b7317242dc813c88030c6c20046759bee19d23b5c8290ed522f62df85b2900311ec46d476595b20a643b24239857a08e433747c595b614b40ea866c8eef162c33f822684b737e412d425191ea22f41284385870a1dda3a3c7c51045180e3a38e031c151736018816684232b6404e821080a32b640288230837322b40dc424b86d6180a11cc0950b9a092c11c44d786d60b4c19d43958bae0e52032c21900c90db62fe847b0a450d9e1b6844906cd11f62b080af09ad097612e847d19e210d22c2cd2b0b0a34fc411472d8e5a177a304c5cb0ba219ba0b6c16d0c1220021f2c3e515b9221e56e8055053202ba442cad918d619e424a479f889e007416f879e87cb0fa41f28910903b208c2ae83e08d1b2b6414e868c87e715842aa8a2c860307dc0f9830087db177c1f683f30e852056113859283cb20bc0f24571910a2b6a1e4c497097508be02a822e87830f041e485ac87470e8c05a8570850b0a14572433395ca066c199419f833e11f467887c4800f002c24b855b0976001a3bec88715b9098e4c9826282eb05d4572428791da0a1a3a3ce270e8d1cce713877c8e431ccc70845158e42145233ac7211c210a3e6ae828e8b0b357440a41b1836234da24bc1b11a71002e0d8800a87c319d42c242a38cea34d212ec2a3092d08961518224833f067c24b41a7903a05a20c8c19115b9037e12e81a681bb037c06e400d801a0f8246dc309121515461948550825b04b456b42238446236a260c4c115b90a7e2af829e803f237c00f4455860a115217fc38305fd1ae654886b880630c2c01847138e262b5a084c10915ad063621c818c8cef0b7c33b48419482257c420490f92e61b544a548a18daa2202325c8a111ba192a1a7c94f069d1a5e4528696800f20e40034905914a28a2476c19f04490a160cd8284913f0204090467f8ffa23c43af867e8c070b4c25b41db8a82076a09bc3810c0503d656c8093113e04da02dc05b02d5038e07a80e3066916962d2888f0bc1239e0ca814691b7067456e829105e123364ae85908a4f149c56d48c195b2115c267407d80fa05aa459c0b90c69229e396830c899f2b6402a8708899728dc26744bf8042132c25f81e890ff01ac0b547ef8ac20d7a1aec02306b9142656c80550a11153e56e82910432153a0b1c38310fd04e601f803d09fd04be097816280cb17f4211405b80b6019409c458f8fde380c2c7469395ba01542ac869285cf2b9417386ac8d97059c019889c849325b436541b3849206ca396c40307fa1d0a330c309121519462b085550e59130602a837a887f085c0b881668213198421f410795b604240838a4d0ca213022a7cadd15ca153c074473994a228d451843e1842e1ce20e3cadb147a071a1aec01d05be0f82072c561041e07ac1ae8add06c203942ef489b8ac20c3244ac8b115c9196e32d8adc911722bc18386c8910f196c441c5d7110509fe2af827e91070e0c40d45678cb62b720e9c1d315b5148644d8adc8647223429040e995ba2b9425c832301d206422a2c5410f1e2b6a0c6c27b0be215140c645158ace380c707449180aa15541ae401788b602741728016886b0a8c24843ff833614521ddc08107fe10d41dd469395ba066c349470799f220d2212c8ad084915de51488b10aed19de011801d0e0d17d610c8676853f17d414f486f9546233453c47f98ff22b5a373cad7088a1b9a0cbcae50ab2065a435c5d308e6153229dc53b06692076443886b0a41205e4af85908fdb0ca436185ea8fc316444a388e10e5d1f664738b910ccd1f5645285908fa70e0c45343fb915e1ee21edca3b07f5021e04380a907b51ed622483e307b91e7e1bf88168ef7255c3b5c6b10ddd007e04a801e8eb3116c45a47498342255c45681ab128d1cd62eb8758875b22941d68944868728f41a147318f72206a396ca3d07391c1e18782d106051bee46986fa85370a6c27a809f11d91bee4ab89468d9725444a34685915e0c2441946818156178a0c5c8210315180e17286028cb7063c0f981ec87f722cc2a183fa83e301340fb81f08323066c02c868510f2021c0c841d3807607dc0e945158a2a2b722d7c82f0f1e207a28ac55904250fee3ee85ae85b70fec39742c7858e) (q (ReplayFast.packedGroup 6 0xa3e2df885a84ff28ec2288a2880b72b642b080c311220d840c7805a849f229446642458a2e191a079c42905ae088c098873f01e61d42121c737096908e64d0878f02f206543f385a3013e23ac39741199a7e351c08c828e80e701cc0b34235871610a416b85bf12260fdc2e1422385ae16fc05141f9837a226a0f9c5410b7e0b5c42b80a3074507762e68165887601fc3db415f8fae246a0acc8af065206542d1414b8ef219fc2c240359bee00d209fc2d70b7e04c4051872c82530fc448c412595ca176c14240fd8136190a078c19b0ab2084a05dc481059d023608f80f080df023406f40358e42180a014c29700ae01bc56d8029115e049445580bb0dee00d4014806f15b6015c14b812501761c0437b878f115622bc47581dd02d205e4193819d01f900d61c18219025205cc01a84830f5904a62eb828507ea05a40bc82d9033a03f2093cd3f1a8e21cc147867f023334ac41140fd84320e0c1788035804e20a42a880310e4e00d444c8771087a020c3db40bb804e08c2046c67f0ef100d601a850e805302ec0378adb052e015c1c1878f01fa17fc2fe82670bee09942f880290e161c544a2843d026207fc1868561083621243d64029852e04fc56c878f05ae023416b85bf070621ac1f7884d03fe00a41218a73123d023657288b10a8628f4046845b045e046404c81270906106c194847c824f116c16b85bf070616e42a680b507820f3c15e81310d6e1a841af843d024d03f6037882915b61e3c05d8383052e015c07e8219084503f62df82d701fa1bdc385821905fe2424572850d0902120c2978945087a12d4041810312021dc43ee828881fb2b6c3c7802701fa213451e886b112903f656d878f15b204fc07e88b10a860b5c046845b045e046404c81290906106c194847c82532b6404c845b02320b5c2df80b50a9a1b6415e83cf04420ca446c8adc824f020c2a5815902b9040e03c85cc811b1e3c4588543027e2b644d087410b46116c2b08759015a046418682df0f7900a616b85bf07061dd41f7802909de023207ec5bf07062b942e98473081a0fbc014808d05d61022046c4f111fe023448b40bb92ae02ec38581a11296234c1ca40bb852e255c56c845300ae009c31c40938902120c44e406f820622941c1806f12ae024c37b870b09ca049a049c06f12ae2b642298057052e052c04980fd0d62040c05d824f0b022144414815f02ca04a20afc95715b2114c34c894b119206ac0bc8027027e04640af863506f9057e57283ef0ba611cc171414b80de040c4ab80fd0d6202ec127858110a22b64229882900ae25140b281288127052c037895715b2114c02b829702061ac405d882902be024c200415f8a5a11ec2fd895715b2114c34c894b035605e4256414b80de040c4ab80fd0d6202ec127858110a22b64229882900ae25140b28128817720a432780ba825314fc359815f1131040e414806f0d6203d44ab80fd052e015c08186f70e161c043b584e5045a047c09388af0e5e09140bc80270e4e0ffc3398ae5094a0fd411a82d904461542093c957128a1832081c05715b2116c14b80270c7104064ab88290ef606ba07ec129024e1daa049cad9052e024c3ff84610dd2226207ac03d00821fe2037c38300de10a407a88a501ea03f40f981f700de10f402b86670b221174385846481eb03f42f3806f087a0a5c4148057086610ec080806501ea0494457806f087610e459f843301fa179c0f9843d052e20a402b85d907fe2b940818907029608c4133414b8bb2049445785e703ea07cc14b8057043209fc11c85bd06c60edc2da8561091e052a081c9a100ae1aec3548ad9012a1bdc15e851d0f9a052a080c10103f21bdc17e80830d6e16f4081851083f308c41334101852e09fc2de810081eb01bc21c843301fa179c0fa81f9087a0a5c02b8591128a117438585cf07be03d416f85de81e3049c07842e98b22251422e881a81fb01bc21e82971052015c18a832b114a0c341f7856115ca0df407e840b081e10ac208841305d22b9414b80571342289c091833112961c2c31c42e98b7e0a5c02b86390b661e0437b84810bde0dd428e40fd862a0cac02b8297061a2294037843d05d203f408186670e162b6422e8591052e015c26d868d08ca1a7c0a8854b03510ba6414843d00ae0a5c333870b07de2b941868561114a164422e829700ae136c2eb84650d660e9c1748a2f118a14721bac0410a1d0cae02b829706f50c56037843d08522cfc21d8057052e0c3426d85410b7e0c520ccc48303310c5614b882900ae175c18a88af0f72245c1878083076e0bf402086f70d1e0af41a583a0862b16444a2845d0e161cc456c83510ce10bce18783b68297049c0a5824506ea08d2174c0570dee2b6422981550d1901be03785e702630b5c2df83bc80df01bc14b805702620fbc186856115ca01042a082d70b7e0ef417487a90e3622bc47e42e983b21364408825505d2096439442e9945a289c26a88af08d50aee45c87f682971ea41ce4131852e015c1bd40f190da08d2037c06f057616fa059c2eb08b61d2a047c47506c501be408806f052e015c18681470ac2150404785bf10520b5c3db83b701e202cc0be8615061d02ce2638763016622bc30b408f852e015c0a3819d07de2b9418685410ac220a44c6883302ee109c39786c5004e1a8c17a86f70461) (ReplayFast.packedGroup 6 0x26c00840b38d36158423a8a2709aa0fea00fc29115ca13ac32e85a48013002414887930f2a1a5c2eb801f0f261e5419885670f961df4180845d013e250447586de803f0a440fb804d028e065434d87930f2a0cc40ed87b90a8100260788ad705720d44004842b06fe201c13c829104e6240427488250ace02ca004cad7100e03c40048351031626843e58279057215044828901069e075451f8a350962175c2df801f111200da167c69b08ea074a078c29109d62b9407880530b4902ee18f80bb017217bc16743518f261e541988ad705220d4445f82b886a32b5c3be804d0d3607dc1b88147032a076c1b282e50205076e1a881da850b0af42e4816a84e7268426a8a510f962a1c48e88d30316200c482896f147e0ea20edc329082a1e0a0ecc0b905dd058e13c803d03b5015e0ec805682930a441ff405795ae015c06340bd831e02f40a340b38f3e05aa02bc27301660a1448087cb0c1e1e3c0c5870b108a268426582e915ae01e4018843b052e015c16b878f02b219ec10c85bf0aa21c3c0a4816285d3234c17c8946850b2b942ed828484e70f541e088d3070e0f3c56d8ad704f2268415c88a504e6063c41285d70cda10f4174418b8f96062a1a7c96f069d0f061e783d515ae02cc1e082b915b50f064d080090f960f021eacadb0f261e541988ad7057222fc13c882505221df21e7c05715ca0a4407840b3879e02cc56c43cf811a201c56b42f9950e247454e82f88783229426e89050c3625bc3858a3f0962208440f43bd90fa09721dcc75d01dd0ab671f83d105590e5e3a185bd0bbe020420383b88727256c35c40219046008424a430187060c3c35441df83be214a085c6df02150b8e6358226859f030446742b9807a10ec16b8913053f2d2c10142738522094451342678462351a130c8430c3d09663bf849902d20a44131425180ae158410941d98522023402b83fe823f2b6c66d863d0e8d03f617b85a8811b03f43e5821b0f6209440ec80fd011a1f2c2eb821b072e123c2ff87c70f921e1431b8adb049e0d6c130811f07261df2128c1d90a12099a0ecc0fd0bae1f2c10d83830b51048e443807c81fb019407e85ff01fa02345728829049e199c013826104b2240456d845d12ba015c128877d0df207dc41281d90082147207ec2e302460234572805712022b6c023c027089e0e0c10c85d705220a7c18383010efa09cc186804704ea09ec2a580fd0b75048e0148027011a25743ed82b902460b3c28442e3811a00a43ed82b902461a5c2df82190789016e56c8457053a0b8c02d43a78b1e391a1bdc8c506f50a3e10c80270b4d094656c829d0c7104a669f812884630a8c2ae83f083e731ac0cf8ad90cf21224093c8ed079204640fd8adb19b60a8c093413f81721c240b3411f9026289a080c6b101e902360468027060e17fc227876c814f1f2c348408d811a17f4400409382621854187408d812600a415c811f15b2009c0538765011a040208fc74912ae1be4381876b0a72047c3c440a7804e00a415c874912ae1ac402b860f0f920a4411887890df220ba049c2910052029c0498adb027e05cc01380118172154400886ca82330fc408c413f80520ae4053809310520b5c56d85410e5e03743e5881f02460cc44a0892108ba1df206ec21915b6009c2df80b90bae0e0c2d485ad04b212042fc887b0d95024e2eb83830572183c402878f0f961f243978291004e16fc16b83970b52106c2fb85f10ac20f9435483b70136010404940a780522b9414883a7014e175c1c182b90c1e20143c787c90e5e164421e8131072e16a420d85f70be215841f240a795b60a4402b80b9014e0e4416e83290caa009a053c2d70b7e150405c80291052015c09f81730f921a8c47083290b5e1e943148913004e196c046809f0caa1b2c28f83b707ae1c3c2f4843d014e037209fc1f3131a0b5c2df8541074e00a415c80570e5e164421e8615014604c4128813f0246126436a84db06460af40b589bb067e039c47d84150fdd04fe09f8a2684a326343978057077a0f04091849908ba25cc26d832315b205ac4dd80e7116a23ea0f9c02905720a3c12889730fc210f409881f3079e015c39786d702460f52128c2d70b7e150405c802910522b6412881730f921a8c19485af12261a94046870f0a3e10f42214251851e0b5c2df80290572015c3978591087a1854051813103e6123c12883d5883604fe0c685f70ac204fa147c2d70b7e0e9c01482b9051e25cc3f0843d0c2a028c09883cf07810a3e1d380b900520ae402b8ad907aa05cc147832900661b3a1eac5bf074e16cc24782d700ae1cbc2c8843d0c2a028c098825107790f3e3e487a48783015c39786d702460ef215cc7c70f261f6a128c123093219ac26d83230ce605ac15c800504a10ef62df85b30432106c0c6865b0b5215840b585d1114d0e9e014805705221f2c46f87db0b5e16fc091802715b6151405c82d709b624841d381730b0618a43658329011a027c1cc8481058e0f5c2db83b6874f009c3c9872f0dae1264343845d00021c24365431b863617ec313413f827e0c321cecd4702950dee461842905ae224c28f437582ce0654218814686c32b6427388c102cd06060c082010f810cae0f983bc805300a440740f781ee131218ac8c5035d0bfe418873285fb257416742e3918222ca167c8a5121d))))) (q (q (q (ReplayFast.packedGroup 6 0x164447088bb04c20292070c9010fd21f8c2b0848f0432060a052c98d075a2bc454589c8811f2b94242854e810b1174115403f80aa1554131402b80561e3c56d82b8807b2b942f082e702cd00ae0158ad90986023c45588ad0efe00fc13c803d052222bc004843b067a02142ac838f02b90216572898d014a04dc01382190ed2196c059819d02d6021444f40a584f200f414880271146196c059816a807f00ac56c84c3011e22ac456877f15b6183c42188af0012209c0138745007e1c9c3b08a3d025615c410c829112e610ec19e80e315ca263426580a5011a04dc36d86e102f21da427a819d013e083411e81670a520b2c33d87f2814b00fc21d80e10cca11040c080e90876020408b811d04ee09f405286090c2503a615e861281c715641c7815c8057130c04780e3115e09e401e843b0056050c0408027024100ae01e843b067a02dc3498ae5131a00ac02a829d0bbe239c074816707b619ec1628a2d031e030a071c4c3011e2b6c51e8571104e22ac456877f103e056c00480270e8a00fc3498ae5131a0d0c52983f309961d840958055053a10ec05b853501c606141318136830b10ec01f8055115622b43bf800901c219942208181028a1c4c041862504b1038e0ad803f00aa0a741e3853f1096129415480e1030208240a282bd10fd023e261818b098620cc004819b0baa023c2c882190dba1a4c56c897305360944148408f898620cc2b080090b2210f40c2803d01c62634458884f07b60b4413c80270522196c451808e81c700f4071418b95ca26344278adb057103a605b854881c717540cd8291043203a40c8850d01c506160cd8adb147a15da0c1c29101d105761ff819100a617ba06ecadb0a82135c06e4159862e0c741b041498ab21a6a09bc8ab05b5049656b8957035d04361c588bc80cb04dc2e6400980ca002204cc099045d03763cc816a817b089467c83bd092a08c41ce40478f7e05aa004c009008b065c57284eb05220864245865d111e059a004c009008a009c10c839f0f5a00c438740458706002406e80270a1208641488ad70f1e052451b8047115e22ac4568a110efe1f6c4228843025e08642eb80270a120a442df82d7096604940298727008a02f402082f2808f002410c85d7052203743c780630f5a043420d80530616158402383628293002406e878f11fa22bc10c85d70b5217c42fb829100c61eb424783f3145a0f9429086a9057a026c3e68053096504be0b982f10ea61cba092cad7104e22643588957035e1c8c3d186bf09f1043610c85d70b5217c42fb87ad0966106c04d856107ca1aa2082c241057903ee31e875f0771037600480dc815f1ed42de87d2814725bc4a78944811f0af456d803d131a05ac2ef828505860b3c2b08541020a1a1419c4087886e112a030c095010e187202bc4a3093a239200fc44f060e1db200dc3070bb9004656b86b112ae079436340098022002456d88270f1e04944d084cb060e031c00d837f15ae0a4402b87cb1202009c3ed8509108a210c21482d7084a02bc0a480a3011d006e4d087cb150e24745508ad70f1e209c01387db11a62264420850910861c8c258401183b6002456d80270a12007c00883830036015c212829100c20154587805302aa043421e812f011e03ec10c852081f7175c07d410d80122b6c41387cb05221e3c0138509002224040308b0f00a6055416b89a109961f6c4228057084a062c051808f021a052207dc30f02d61aa400282df0cd2027c07d84f5066208a42224155860a0d4c1ab821707ba1484187414985ae268456d87a10c260cfc45587f10082150c27f83450eaa1e5a086c07901e1023e587836b069a0d241b782bd05860f7429081fd04ca095427187ba80c3002456d878f002224044d088270522023c0048adb0f1e009c008890105ae268414880790062056403081490bae10ec16b878f0f96209c1488381169e0e142df8217076608e4086826a829310ec2748046811f023c0048adb13420a443c788af02b2168c04d818f061e175c354408f815e10f40978047011e1a3c0208345043216fc04180bd122d04be2eb8062815f0b5c0518047015d028e051857500c502be047833e80c702541f486a880c3023c25b404786de0af40c780af017a07b42af834b068e099412a81fd07ba138c0d4401b80122b6c3c781db004e142400889011342007c02b84250522336c026837102923b2400d80790876011a00dc1f71d720f447298e3f0032006c0da8cf119f223c441a84970f1e12ec4808def0016156c1b481a5078615b41b98e0318aa10d408c87870e7639747378e770e560a943608ed30afa0dc44d086790f96009c3ed88271dd60b5c030843d018a000c77182b7030a070c1d782b51dbe3b3c75e8183036e190406f8c6b08b60274388814100c605544a28947033a04bc0ae40618f1e01844578a27123e158419a805f03d501860478060825f0c4409741f78ca22134457836283b7002456d8ad7100e0a443c7801f00f200444d089010876011c078c03108760e0c2a8800f0cd9011e026803906e20564047833880230a44008401f8f1e1f2c413881f108a062c1488a8700222684265859b05d20be454e896f075218b427e401195ca13ac32e85a4801300441488009089e1df2008c009009a17fc02340098012007c4d080b30522009c2b385d70602) (ReplayFast.packedGroup 6 0x172090ca4311f104160cd82910baa1eaa016c3290059040e21b84ed02d5014e183805301aa195207fcd031a0a1bac01882050de204c207cc9730ccd01e603c853106e200ec2e440799db63b7423c85310a0e054403c40bf8bfa02fa077c04f06c103461d085128133154456c82990192026205fc47b0cc101460668050801706c4005402f86e200ba025c0bf009605aa05fcad9029e04ea03fc0d10e0901e60a98aee805f00ec017406b98aa221456b4065883a3b7a02bcebf024100f60f483e080730de4376403781a603543e140319a06341437580ef040a00fa009c01300722b6c13c80570be217dc0b185410d8a00c401e80bf073609b401b82bd07da078c0f082df05a60c0c281874308920d7a02bc01300722b6c13c85f4807b07442a840398026015c4528031115e08642eb829100ca00f403f85f7007205e40ca872f0466027c11687d100f100e601885d704320a441778551017e0e6c2a3809b05e203e40c78543057a092c0b5804d007221d430981df00d501fe0098057006222b44558219052200f403f81390aa226843a6812e80d703fc03540f9843219242eb829102e602fc1cd809b05e223e430e818f0ac20af443a816b05be0b4c07c824b05160d9c29b4057900e00f40328013043219240a285ff00ae00c42eb8291020a268446985990b3a1d044a18561020605e40ca85e30f5608cc303821304ae027c3a786690cee23d42d084ab01b205541254103828a04142ce859908aa040a082c03100f1015e082878b00ad01e62eb838300f212ca0a2c01304320a4436841398bae0864148807f05de16a2082c0570f221e32078c761147a05b2032c065090612040a44065802601e410c86490bae00f42a689a1020a086403c82910ac203c4032804d0d0104163a088af114a03c421d82d70cf500f657284eb091a0a4403c865d007903b60ff88d1061d031e0a2825c81833bac15b40bb848e0412054c5bf0b55029646f8387076102264118911103902062df83be80ff0884368407b857a182449140579486229419740438c2622bc3a0403f87fa100c577402b947a290c2a1844280270024009880710be00fc0098009100e25cc06381a1115622b43bf86450e5e00ac14883f502f20864018812f0aa100fe15c8ada8057004c40380c715ca156400488c908e619144b981a10e5e05e4457846712b21a2c10c8027052200c40c9803f0336175435680430432066c015404390f2059c1588175057a01a41ac81e70072182c035402b8baa0a443d54013808611ec0098adb001216fc403897300560ae41c1805700262b6c1c1802b0102010c241848101820c7c1c6870f0112087c03d405787d21aba015c009100e00ac2df8043091e004c56d82b9114a0e0c02b86a100fe16fc18f88c70e1d01fe440859111c2237434a849900fe1504059870f03aa05bc029816b11421dfc076829102fe23dc2d1405780ae2b6a021c01315b6002415c8043114a0c6c1c180a50b22006421e87c4814b010c0098adb005621dc2df8383014a22dc0b54043900e00240098adb0572229405485910086220447088dd0932230c45840a980262b6c05d40a585aa0292021cae508e613aa009c0130902120c0a44013900e04e400480130aaa02a40098139060e1f2c413878f004e17fc1c582190cc609ac2928043052a111c0b040a98d0e22bc295836c8027002409c80a9100e240421d82d70062031c34388af0cf6057400980f082bb0b74416814881532b9423985bf15ca201c09c87cb0c1e0a5c2ac800912e6237c05481390f962b9430782970cba0e2410b8559033601642ed847e815322043438947115e10f416b867b066610dc04083b3011202a410c82ec829300c416e81dc827304e4295855506120db20a2c55d0e0d050e07b81c282730e0c0158807028a240416b843b0f1e209c00487b70262088c0b2808302860ae42a188b1115e22b445582910cf61dfc312872f07ea05e43aa83110b9a04e4280819d058a08040f6414584322b941c183b082870b5c21d85bf02860e8c01c83710669050e16b84830e1e0ca436940a3833e157405141378af604741bc8ec8822f3af408b41238b3e3b82090c2a71da904763608578822f1b0476a400b8016156a08acf150afd041e78a855281ef3c5425e40e98192048a071c37515b903863718adc80cb0ca403240b3916e02ca06dc7c704c503661918168808b011456e402380461e7a006c0c9001902de12e82a280af0b5402b40a581ee1ad2051c2871069023e4c68a3314a228ba042c3c30add00fe572848b05cd00be2a083408057031c01f802b001200bc56c888111ba2384047803f0109023e51d88a50932075c51484fb04fe15842478ae502de12e417082e7033617540a485ef05221eac06c823a810b17f4147402f80560024051803f053a00ac00480b7116e159c01784df09820c6422f842d05ba0b1c0b581450102229446685910aaa254c21e80850a4617cc2f6808f072d028e3498ae509f61e4c3ca88a1100d023e22683bb01b61242042c1bf0376045201fcadb00561e3c4528a4d01c22b6c3c788270aae00ac4528761020e29341c98009011e263432586050e721dfc52980a315b6209c0158761020e0024047864b0efe0a443c780270a4e155405b805509be0c640c4803f11421b5404284dc81472b644b988810146)) (q (ReplayFast.packedGroup 6 0x743b8882a805b2b5c4ab8155010d00761c185d700c601947648cf1052200b41c185d700c60af40228173013623e418086a90ac2007428882c301da017c21c80ae805b37bc701863f18aa089412e8007079220e428a83731ca60f443c381930432175c02b8e77056605d456b80610cf234fc0228e3f10323964344883f009a20f406888f1044e31ac10e802c81a32b5c03086790706175c0318d3f18aa0344441816b061e31ac22c86770b8a089c28180fe80df10d412e8d3f025201bc47880d118d502be29e8334810f2b5c41b89570e7a045c44c40658bae08641488559033611cc290813680af05d41c185ff003e170435340179ace31541128ad715ba008c0308679002e31ac05183c9107237bc69f8e030f0e015c2eb838304320dcc6f782911ace3154678865b017a18fc17f814f0e5639dc18385ff0d06007c20c81cf0e61015e02b8d6718aa089456b8add0046018433c801718d6028c0038def079220e428a83731ca60f440228e030f0e064c1c185d700c620dc1488d3f05ae03f40d2854110d639dc76482b300721a2472c8cf10cb602f415e863f054220642598e3f01360514180879d0165015e56e83830046175c0318291008a268416b80b90a82196c15e82a10aa205cc04d8301124202cc47484a880472b5c56e8373004639dc6b38c55044a337412e83c910722b6c0fd8def1a7e018433c801718d606d433a80570e56053c17f825b19e2089a02bcd6718aa089466e825d000e37bc1e488390a2a0dcc72983d115ba2b6c0fd8ad700c219e400b8c6b036a19d40c983830432008c73b82911a7e015c1598cf1044e06ac12d85f7107a064472c868900723b242ac82eb0cba223c0578252802f06342eb83830432005c10e86a501a21aec37980f702ce00ec1b883e307ce05b42fb800d15de0eac1d2853a80af2b74011806100ca38fc73b8d6718aa089466e825d000e37bc1e488390a2a0dcc72983d11c061e1c0c982b315ae19e410c8adb03f634fc0228c6b036a18fc40c8e590d1233c4113883d0292015c02680871d91019603083830bae018c56b8adb0d622a1c469876f0d92222c32f8669115a22ac2ef874d0bae0e0c10c8adb0522150439881a3031e1e9c0be81b280c32b642848017043a1bca026c3d10d12052409181a11d7201940cb402386fe2b7456d82910432175c2ff83d301aa034c20c80610046196c3be825f009a0b9407141c395b20a4c22d821115b20a4c028807c837f15042e181cb095d05862148160836f0864387890881a308641c185d701a1069624789a104321eb20b0c43d0fc1056610c83b1071e0e440b040eb8d4a16fc2a082d70f360a4c0c6821915ae21643f585bb04de164419485cb0ba219bc07584b480fb08641c185d7013a116c40484b306ba032403e401584320ec4052838f002a0e443b38329087a056201cc039034906ae1c182190bae16a20d2ceb90181054669f8c55018e2b5c0948151017905d6240839908a9050614c8395013a251c0d5817900aa116c00b8140826f016408141178df61e2437a81b6810f175c56e82910cba11cc175819b02ea021c0ec823f07b103f610c82910bfe0c1c029854104d217d413780fd01a609ec0e686090bca0cea08ac761038d03de00b87ae8183045c09b8115038603dc0d280c106f23b2431d41bb950e01144d08ad70b0621bc3e783f8836f1f4423741b58556028c09480df1ace0024677415f8e5604e43d9863b1dbe065a091c3d10d1218ec7298e3f0292057c2ca8123029e0abc3d981978af603040cb410785fe2064042812f020d06165488184836322bc2c841af947603920d4ce77049e1a2c6f7883d1c7e0e9c09c8085025e1cac1528038833f028c1334197833e065c0e14145828a2b5a042c3d10109050e33a82ff1c0618fa083c5730e56041a08ec72b027200e2072c0e5114a242c17e4039907e15ec08a81c301ee069401c41078f66047408381a5028501be05b806e818f08940638adc81833b9406041079dc6041a0d2cee30181068675f8ece833f3bac26941159dd604520cbceeb0501064e2b5856c8323163c724417190623922076c0ed15b9012e0258ad8824f028c093407f8bfe01fa01bcb23006d005610a8170801b0054006418b8d4a15040cc8166831305a4490418592be28e427e418385ae16fc2a081990d4a0b720c0c7c90dad05d60cd855903e105b613a828c82d325743ea415582aa2b5a0b2cad712c60c5202ccadd0ab201620b1c75f0c7a23520b0c6a5087d057618988f2804334fc42a816b0042162a044cadb106e0222016c6f3005905662f5843e82ab193431040a381462b720a9cad7108e215412682d10e3e240a044c7910e3100f656b88370cae25740674005807a0014044415191de18f425f405180a22b620a7ce5307a218c208fccf115ba2b5c56c8679023d052672982ac828b1ac43fc41418de6050205bc0b71a8d04ee094863e81a3116c404881a819f2b5c35186e48197226c3a040c38f1e2b6c26d8ad908ae0e2c56b88290196033c273870f00020b1c24c86a30c520914289408b95ae093c56c8457147626340728829114a022c06186a301a103963ca88a91451030e56e8ad9053a28bc061819502b2115c07241398b2e21a2097c3d10ac9047e62a8c6b00d6207202ec11b01f500f666d8c5515ae047c01e40498092) (ReplayFast.packedGroup 6 0x33c3c588f90e5e1b542b084710e29014622e8973099d00ee15e803b031e18240fe81ec809b06c42c34039801e16fc16b821915ba00f42eb8038807b003c00b8ad7003a17fc56e868b002900ee15e818f017608ea016c2190316105c04b81cd01621a72012c5bf05ae08642a080b9016a12bc15e81c903960cb419d83050de5008656e800f0032005c00e85ff04320a440128015852208740288098801f006400b801d0bfe39dc1b982191bde2b741488d3f1ace31541128ad715b231ac33c868b01460f2441c8025002a336c24480b70296050c0108eb919e2380c007802b98aa089405183c9107219d400385151c7e0b5c69f80450c7e20640428003020e04bc2b981110e560f3406088f1102a04e2001ce3f0b7e041c00180950706175c016402195ba0a4400b8219003a17fc00c8ad9004a003c56b8def06e6005c00e85ff15b2359c62a822518d619e405183c9107234fc00a8cdb016e0064244814b02861a2c71f8e030c7e206409780070a2a021473b872b054a33c456e82910432009408e85930eee34ac08f400f9d9215642ea819b020a11cc1d8865d05ba01640078102802b2b741488017008a086400e85ff00322b640128d6718aa08946358ad70cf2028c0038def079220e428a868b1c7e20dc16b8e7706e634fc2a080151d92008475c803b19e2196c01580bd0cea380c31f81071db63b741e68a051406194c38f86e705ea10f40418080807715044b982d7008a123c4d284af02c2072c14f81be8043005c022801d0bfe2b6456e82910432006401280151d9215040fd8d6718aa08946358ad70cf2028c0038def079220e428a868b1c7e0b5c73b83731a7e2634678865b017a380c0a1863f10320214097872b054a04742c9802b0f5a126c33b8d2b004100ae0c480b311ba2384254402595ae1a2c4b980450b7e0b5c4d08aa311be16742c680250b061a1c361854311561cbc09888f909520c9c1f589df08d9006600b801d0bfe39dc2f885f71bde2b746b38c55044a2b5c56d8cdd03f602e412e83c9000e20e428a802b0d4a00ec6788435025219d400c8add005600ec01e40199d7200646f78e030c7d006600c8e3f0d16026200cc1591d921a941b9810700f2006403e40499a7e1ff43bc8d2b0c5500f656d86a50172150410c829102ea02743d6845b00fa1bcc25380488077005c56e8adb017200ac35285410b7e0b5c00e85ff004a026201cc091005b225c30e402b9ace31541128cdd04ba001c6f783c91072145456d854115ba07ec00b85bf05ae00742ff8e771a7e2b5c56c8c6b091219e434581291c7e00d401280151d9200ac75c8cf1044e096c1d38085025e15cc3958039107a04e2015ce03002e00742ff8ad915b60b5c2df8541004a00547648def1ace31541128cdd04ba0f2441c8ad70d1638fc56e81fb091204a401a867918d6001c28a8e7706e634fc31f8819010a04bc39582a5023a164c6788226804b2b5c3458973008a237c2ce85990d0e1d5c36188af11561d343488442803b086400e85bf0789007656e83d3003a033406481b680470a440ca80ab085d007656e83d31bde359c62a8225003a336c12e83c91072005c56c81bb1c7e2b5c33c8d3f09122b74635819f0046052c01a8373008a380c31f8819025e001c2b4808505ae33c446f89730d86160c4d08291005a39dc12486870eae241c36b872b115e257c0bc878b0f9e0c44159869109e6067475c8a7d004a17541c7865d00e50096764802514a6273c2028edd044e20f40af40258b7e011447c8915083e01d401282dd005500b606980d5036d007601182d704322b74148818d04de17d413481cf039a02e400e86a50fd60b742dd83290c120cea011c2190046005c0228adb15ba02e42a082d70522086413485f504de063400e86a50fd607bc16e870f0b760ca400080eb0c120cec45681c50e9a1a4425740238b7e0f1200ec01711be15040228ad715b225cc2c181bb0d86007400b8ad90376150456e829107160c1c32d80f2803b1a1c3ab86d7115e1f3c03a85c30d220714257401795ae005c00e8657106e257456e851f0106188c01e838304320a4402281210ac214842df87b7122e0c9443a401d95ba2b6c2eb838304322b5c00b895d052201140308063034a150402b866706b619a42ef865b0efa0b0c0e9803b0ac20a0c14282bb0e4a147200bcd6718aa089400b8cdb04ba001c6f783c91072145456b8add0046018433c83830bae018c1b9883707a2394c69f8e030f0e064c00e839510d639dc7648cf100de18fc0a1814f0e560acc01c86891cb220640b88e3f107a255c0aa88990c221c9407d822718d61bfc0a0401d9ace3154112801719b609741e4883915ae2b7401180610cf2175c10c83731bde33c402b8e7700de050c0a7872b1ace3154112801719b609740038def079220e428a802306e6394c1e880451c061e1c0c982190bae015c73b82b315ae2b74030867905ae33c4037863f052200b471f88191cb21a241c18063106e019402f8add00460e0c2eb8063008a018416b80651d92359c62a8225002e336c12e80071bde0f2441c851506e6394c1e88e030f0e064c10c80571cee0acc56b867919e201bc31f8d3f147a02240438e3f10323964344883f009a20f400e88ef099a0b8a02fcec91d7220fc31d81971dbe3b6c298800301ae0dc4355871d018a))) (q (q (ReplayFast.packedGroup 6 0x2b5c007879515ba0a742b3802d02d200ec3e4877f0216196421e8383012500ee0168009000e003c56e80b9005601543c987950daa2b5c26485bf007622bc1858305065210542c882dd0c5e04fa01dcad7000e20a4004802b0a82003c56e8055053a159c01681690f261e5426482d7007602e402580070012003c56e8ad7005a05a43ca879300560a742b385410daa0b5c4148055099200ec35184f70706024c48681608097126432c843d0bd61d4416e803f84460af201bc055004e18cc0c683d708ba058401b403b95ae1ac44ab8899009a0b04431402d8056001c0078add053a00240228567017201543c9854115ae20a401d830708ae013c43283610116120416680390592202c4338898801f15040158045131a001c56b800909f6003c3e387c90e5e20cc4588add0d26083c4dd808d01b205bc0dc802d0172150401d805b06c20b34210402d8b2210f416b8056801f0114003800915ae20a427d802b004e207c3528293005a003c56e865b00aa02e401482dd007e22bc18286850652164409f856102e6255c22e80db007900fe022898d000e2b5c414881f005a00ac0048219014e2b7405986a501720b7402a82930cb606342df82d7001e009c27d804300b2012c0bb80db033a15842a5855f028e01241a181f501ba177c020803f076d016641985910ac210f4033830c80af1f742e1404b8d4a2b7405c82dd00aa0a4c32d818d0b7e2b5c456872f0daa05cc35184f70e1e1b2c259809f026a16c416485cb079611340b5814d01c1010e2a08ad710521ac44ab889901ea0b0426b804a801f00b40158ad7000e0a4c414881f008a2634004821909f625cc3d2870d0dfa1a2c56e865b00aa02e416b85bf002e02cc007803d008205dc06d819d0ac201241a1868501b900b603f802b98aa08940058ad7000e20a4022898d0012029c56c8c6b0cf225cc0d780a315ba33c46f783c900d60da4093851506e600ac0048ad912e6001c56b803b005a1e4c3ca8181099100b60038ad7008a2b6456e80090172029c01d801705ae15044c681af12e608641d8808d005a1f1c3e486d702c206e43ef402d95b200ec0228009000e0d5456b8829030a263401688af0fc6023c2c8804312a21fea016c009008a001c0538ad715b22b7414888290432196c01d868b031a25cc4c681af0172005c1d8808d0f4a00f40bb819d03da07d401682bd0c121eaa016c0b30a82054c34781c1008500ae56d8cdb01121e3c1a187e3147a1d8410c802705221d1470188af115604ac02087870efe1c9c3d2881f0e5e00a40bc822902ee0bbc46a819d13c2046c764802b1c7e0b5c2df873b005a012407d80df0c7e06a402b8cf11a7e31544238d2b090d015e347849f0f59012603b80a1047900b62ff802c8087001c0048045014e2b5c56c8add06e619e46358c5519e201ac093898d035e37bc7018787044a028c1e4800b06d2145401d868b1c7e1cec05c801704320ec476481fb1a7e337406f863f035234ac243403d85ae1b5c0b081b904460af4101403b8a82001c004804515ae26340d7882900761e4c3ca8307007a1f2408586df034e00e41038234807b011456e83070a822b5c14887a50ace042c01c403b800e2b5c0228add001202e42a0898d035e029c10c830700761f1c3e4872f116226ec16b801708520ec406c8337011a06e201dc30715ae2b7414885410f4a009432d80f3035a0fe201cc38b01e500de56b8289067e1ba40ab807a80632b5c414816506f500b62148ad705ae238c086402b95b62b5c3588045131a2a5408a812d026603c2005cd2b0015009602982f68013001c0048adc80431134105400f801e2b5a00ec70f0652110a00dc59102d2255c21e832a800b33c462a8cdb086a001456e40198b7e11cc3ba84d10279005e4b98ad707160e441c382dd01f21fb2007c2430211001e56b8017000e003c3ec801588520e2c2ff801a801f2b5c56c8007002e20ec56e80f9043217fc1e98036800f0e0c02281a519e2315456e8017008a007400c800f007200ec0128cdb086a3ae46b38225018e001c6f783c9107214543498ec900422b5c41b82d70bfe39dc2f885f706e608647018787002a38fc016811302361aac0158c6d018a111435e8951087a257c3b88131006224ac094851b0c7e1fd408385310a320dc45298042805701146b38add1bde08641b9801d0bfe39dc16b80190042315467880c7001e1a4c7648225000e0f2441c851500723ae401d802519b610d47018787002a00b40898ad7023607a471f873b02a200aa016c0fb0276000a00acadd002e007400785ff15ae1a2c00a402580aa16fc16b82910a8202e4012848f090216243798417005a06f445780ca8077315467880c71ace380c0248d6718aa089467880c7079220e46f7867502f600e475c80070a2a011400786931d92008416b801d0bfe39dc1b9821915ba00f431f80028073008410c80390076127c3d6403b95ba0a4400b8045043200742fb85f10032003c02a898d00762b5c02b8019147a01144c68add001e015416b8219052202e432d82bd00b222bc182884f0e821bcc0fc827080b31ee40b58ad7106e01143a884d7087a01040e080cf08d20c3202bc08900ae22bc182884f0e821e2c2b086d500461c5419486f300a1015e56b8089003228f441b82d7003a005c0228add0d1e0cfc020843d0aae) (ReplayFast.packedGroup 5 0x257417e894b15b2117402a804f01860d844658860802f05a401880170f921dfc36b865912e610f456c8019053a00cc2b382dd0125005e3c98795006216fc16b8add01721b5456b84c915b2015400b830b060a0ca420a88db05ba01c409f401795ba2b5c3ca879309922b6441482910ace00c416b816901721b542a0802b087a164436f86a309ee027c01b400d801e1504004800715ae08640108169001a1f2c3e387c90e5e16444ab843d05ae16fc0cc8add003200cc16e801d076212d4036808d0372014436b400d8042002456b8007105208640078027103e0a5c56e865b00460b5c2df818d002e1a9402a81830036008400b800f000e002456b8829004e207c14b865b00462b7428488ad115e2b5c0c186a505ae0a5c0b482190a821bf42648289004a020c006870e8037006c2c8848f10e21c3c21e80b30ac204c40f580e90806039c1fe84630e8500ae2f582dd005500c656b81690daa2b742a088290d62255c44c82bf0d161b1c07a865908ba2b6445784d70efe142c14e8055013e159c1d08046805b2b5c41486b1021e03d400cc2d70a82015a00bc009008a003c003802115ae20a4013881f052e196c01182d71c7e05a46f78c55044a002c67880c707920da456e8029017207ec1b98e770a823ae456c806b06aa25cc3d28843002e046401e85151c061e1c01688af0d0e0df440b8591003229444a88ec90a321fec083863f1a7e2b740fd8c5519e2031c035880d06ee34ac08f402d98aa08940108cf1018e0f2456e81fb00d6046456b8007001205a46f78045001e20a4013881f052e196c01180b915b2005c4b980290f4a00f44d28e030f0e02cc00583690a2a34fc40682d706e639dc10c85411d72054c01284731d9200ac21e8907018a000c31f83771a56047a015c2d7007e1d42012c045134a06342df82d715ba1504257844302fe10cc21e8505120e06742d685b10fca07b2011cad702d2255c345859115b222bc0214021808a001c10c800f0a8200843e387c90e5e22c418382d70b7e0e2c2148031005e17ac2e18015008205f405a8125076e131c38787b708ee01a456e82910641008656b80071052086440f85ff052e00841838009008a001c56b8add0cb602e4012805305ae16fc214885d002a00c4072402180fe2b6200ac54115ae20a401c8101066d003e56b800710520614022898d0012029c015800f15b602243c784cb06861f8c08a8027052608643a28add0ac2294c10788af11560104011877f0e4e207c0ad8021002a00aa010c5bf05ba008414980db0089008636a872f049205cc35184f715e21c3c0548135030e16c42f88020801f00ac02280070012)) (q (ReplayFast.packedGroup 4 0x162c6958004802b08644b983830dae2b741d8808d0849000e00380270006142456e4003801201140038ad700022b6c3c78829103e003410c87a515ba00a421284c907ea0b640ce8735000e011456b8009001a000456d878f1052207c56e8029084a13241148973002e003c004804515ae001c414800115b61e3c10c8019014a3b2440f82970f4a2b74014842507ea003426482d9033a16fc00a82d7070e012446f8e03120237bc62a8cdb03e61e1c6358373044a09741e4800b06d215a467886791cee3ae407d800301be18fa00cc38315ae00243d2804500022b6c003878f1052207c56e8029084a0fd44218355001a0924265846712be12c428c8e03120237bc62a8cdb03e61e1c63584c905b206741b9822504ba0f2400583690ad233c44b98679002a38fc00785bf05ae0a5c73b82191d720ec40248ec9020e18fc06f805d02c5005e08888d6802b0024022800715ae009c00684e10d16070a006c007004e17fc00f4001801e00240038ad7001a1e4c3ca8add0172005c0228add01721e543c9830705ae16fc1c58429005e006410d87c90efe0fd4000888d005a0ed4098801b0a820b5c56b842905fa057400a816702fa02b403484c708ee175c11b401b81de2b6200ccadd060e10a401782d701721e4c3ca86d515ae0a442b38015114a) (q (ReplayFast.packedGroup 2 0x456d80030f961f1c3e4801515ba1424006837318aa08940008cdb04ba0f240058045000e2b6c4808def06d22b5c0048e030ad21e3c00187c70f921cbc4588a37102e250417d8cf1086a2b7400787cb002a31b456c80111c7e39dc69f8eb9124a20e40a8863f006a021440c8573025e1cac0608139107a) (ReplayFast.packedGroup 1 0x2b7c000801315b9000600080bf15b9000656f8009000e2b5c0008adb0f1e086400187c70f921cbc56e80050daa029404686cc800b003456b80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000040000000008002000a0a0000890040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000040000000008002000a0a0000890040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000008002000a0a0000890040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 55, 59, 77, 79, 85, 87, 101, 115, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000008002000a0a0000890040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
