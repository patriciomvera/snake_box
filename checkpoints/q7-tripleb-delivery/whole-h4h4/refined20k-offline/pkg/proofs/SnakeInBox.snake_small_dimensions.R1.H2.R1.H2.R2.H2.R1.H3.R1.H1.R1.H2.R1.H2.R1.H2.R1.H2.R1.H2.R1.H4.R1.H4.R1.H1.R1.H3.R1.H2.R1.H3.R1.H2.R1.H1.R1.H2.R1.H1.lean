import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xa21342280d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1558fa)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11318f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c53867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5602c)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x176ee65ca)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xde1442784b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc214426811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x19a1742680d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21642a849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1538f6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xde17c2784b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xae15429813) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xe21b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xda1442680d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1141bf)) (.fork (leaf 0x1b21642b849) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1141df)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1528f4)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1a214426811) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a631461883)) (.fork (leaf 0xf21642a819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2344580d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a214427811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xae14c23817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1548f8)) (leaf 0x1622b454831)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb615429813) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xb215c2a849) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe615c29843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x112a23)) (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xa213c26849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0xde17c2884f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce19c31827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe214426811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21642a849) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc214427811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e6f52a6)) (leaf 0x1822c4568a9)) (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d44c839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109147) (leaf 0x20238460881)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x104139) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35469895)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1d62b45588b)) (.fork (leaf 0x19a17426845) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29813) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xde13c25847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31461845)) (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16a2944a835)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d63346588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1518f2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x108a0f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a631c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b5)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe214426849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x181efc2a8)) (leaf 0x1622b448831)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e324638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2cc53837)) (.fork (leaf 0xe615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1762b4558a3)) (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc53837)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x184f022aa)) (leaf 0x10e1b1)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x11718f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e72a2)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde14427847) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394628a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1a21842884d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1578fe)) (leaf 0x1762d459833)) (.fork (leaf 0x1a214427849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625449883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe15c29817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17def42a6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354668c5)) (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4768d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722d454839)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc598a7)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde13c1780f)) (.fork (leaf 0x10d1a7) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1762b45582b)) (.fork (leaf 0x19a1442680d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0xf21642b819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1181df)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c61847)) (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a6ed2a4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e1442780f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xea15422815) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44a835)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x151872)) (leaf 0x1da2b45588d)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1b21e42c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b3)) (leaf 0x1762dc59893)) (.fork (leaf 0xc214426849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1816fb2a8)) (leaf 0x1822c456831)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b855) (leaf 0x120890))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1762b45588b)) (.fork (leaf 0xba1442680d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe615c29813) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1642b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x152874)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xde1442780f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18c7112ae)) (leaf 0x1e62d459893)) (.fork (leaf 0xe214427811) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232463889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x154878)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1b616c2581b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2e45b897)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3582f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642b819) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xea1742a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xc214427849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x153876)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x19e13c25847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x114a27)) (.fork (leaf 0x10f18d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615c2a853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee62a2)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1762dc59833)) (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x1e22c456831)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc31833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc53897)) (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c821) (leaf 0x128820))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24cc5aa8aa686fb2f1c40488d886f727bc43187850eb10de64f18a8114b50dde4f681de86eb21745e5437384121a8a1b6cbc111da20241b643718cba2f2a1b7cbbf14de1e2c3d2436d97821c84588882886d70f441e581da86d32f0c0c6860504fd0cb61ee832c86bf2d6c5a3435d978a0604162435b89fa13e40f04359965a0d5e10a8bc286ab00245958b7317450d364d68c8513610d2e5a58bca869325e459289aa868f1ea45df43458d121962198ca7d15062f5a197c7ad177d0cb61ea81da86572f1434480a305750ca609a813703c10c9e6198870864b273c4e981de8647121c24281da864311f423d81da852b273414a431f888a112c0f0431da0b241a2146c28d1d710c6e1468eb686330a3475a4317851a3aca18ac28d1d61083e1078dca8627083c6e44311841e371a187c20f1b890c361078dc2846f08dc6de430b846e36ea184c2371b710c1e11b8db6860b08dc6da42438486367a181c2431b390c061218d9a85ff090c6cc42fd8486365a17dc00b1b1d0be61338d3e85ef099c69e42f584ce34ea179c2671a710b861288d1c84b7096c68642df84b6342a12ec25d19fd09ae12e8cfc849b33bc135824d19c10b661358cdc85af2ef439c42b997721c9a15bca53191a295a15aca731502295a159cb77055f253c56242ad8ada049a14dc9e3052b2a0452842918906076a147cecb1d9a2542146cead00023aba13fc2111785097e09380490259095e043807c80bf105402f841c84a72c94566424f9a2a025468b42439b2607a46ca42379b6236cc0c7cbc3031e1fbc5e242319b42304c6d1420f9b7e07b46e041638f1a2f1a08fcd811afe35646078d5a8017002c6b78d7c801709fc08f82671a820994699825f1a46096c6898163046208dc121824f041e002c83390651945002e0058cb0841f083c65f424f84a63322121c24f19ad08de1218ce6846308c467b416384ae341208fc26704ca094412d825d1aaa355c6a18d451a7e34bc6988d251a3e343467f811f049a08dc66f8ce119b6333c0b18ccc823f33bc08f8ce884ff099c13282511ad635b46ac8d5b04da354469f8d311a3a34545fc8d1684db356c6ac8d43180e3512135c26b19960794666426b846e333a133cd3503d634da132c25104be3482128c26504ce0944126823719e233cc6758cdf19c2336c66781611999099e12e8d0084cb096c687425f84be097412b8d0284bf096c688425d99f2000c67d425b9a0e079c68442578462094467a4231848608c46724243849e090c66a424f84a6093c663425384a6095c83290631941095e0058cae84a7083c65e4251846209346714231848608c46694243849e090c662424f849e09448319061193d09460058cac849f083c65d424d846208dc6684231848608c4661424384860934830905f193909360058caa8487083c65c42378462330411b824320ba416c64c42438016329a11bc20f196908c6118823720be417464d4237801632a2118ccb7041f2eec659400b976e3292004c00918be002a105c00918ba002a104c00918b6002a103c00918b2002a0f7c00918a6002a003c0091872002a002c00517ce001a0f6c00517ca001a0f5c00517c6001a001c00517c2001a000c00117be000a0f4c00117ba000a0f3c00117b6000a0f2c00117b2000a0f1cbbd17722f4a0f0cbbb176e2f420efcbb9177a2f3a0edcbb717762f320ebcba1001507565cf800a83a72e6c00541d1972a002a0e7cb8b001507365c4800a838f2ccc00541c59522002a0e1c95d000d06fe4ab80068377245c00141b99226002a0dac90f001506b63ff8006834f1fdc00341a58f96000a0d1c7c7000506863e28002833f1dfc003419d8efa001a0cdc77b000d06663a98002832f1d3c00341958e9a001a0c9c74b000d06463a38006830b1d1400341798e1a000a0bbc709000505d6383800282cb1c0c00141638e02000a0b0c6ff0005057e00386fd0009057600386fb0009056e00386f90009056600386f70009055e00386f50009055600186f10001054e00186ef0001053e00186ed0001053600186eb0001052e00186e9000104ce00186e70001047600486e50015046636a8008822f1a8400441158afa0022089c57b001104062bc800881fb0f1c00240fb878a001207cc3c1000903d61df800481df0ef400240ed87760012075c3b90009039e1db800481cb0e1400040e387060002070c37d000103761b8800881b30dbc00440d786da002206ac36b001103461b48008819b069c00240c7834a001205fc1a3000902f60d080048177067c00240b9833a001205bc19b000902d60cc80048167065c00240b1832a0012057c161000102b60af800081370574000409982ae0002049c155000101ee05f800480f302f400240778176001203ac0b9000901ce05b800480df02d4002406d81660012035c0b1000901a6057800480cf02b4002406580de0012031c06d00090186035800480bf01a4002405d80ce001202bc0650009013e031800480970184002404980be0012016c05d000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18860c78bbd0fe1187e000838a8c3b07a40b3461b83da200230bc1e700f9040e0818bbe821b04345df4105820a2efa083c107177d042e0858bbe8c2307940174217842e2f0a1e4c005079106a60f681a88c1f081c313421384262f0a0fdc1fb178118360fa8bc080e3000c03841f183e22f02303c1f7178107e60fc8bc08c0707a43e842bf857e2f12160c2c117890af615e8bc485870b0c5e245fd905e2f022fcc829178117de1058b988be32d245e545d996962f2a004c009174517565a28bca8b7b23645e345b7969a2f2a2dacb47179516ce32d8bca8b63079c3ac45af91aa2f1a180c8d1178d0bd600486d884bb0c0417a8d891b0235fc2d782f51b12047c6c58d6f1ae6357c12e8d4302c635122d7c13d177d0bd66b782f4804f2f1c47680268b5b13ec27b822f04662f520f9c1f317810fa6534878b056d0f8e1f183e903b5169e06f80db03b516865e181c1030e09fa2cfca511912295a2cccbc30302087c10d459786c2014c093459380c607822c2caff19162be228fc51f19d90bd617a8d768a1b143481645818a1a40aa127c24f1a3113862708d288aff00fc03284168afb2f140548361057515ee8038b27201115e678f844d1e4113760f3847909b915de72a889f1cad15d672a88a51cad15ce1368571025115ae537842b14a625ac0ef4569882a03d420b455f800a07822adce9304da3a422abce631cca395472b8e49186a39022aacf1f137e3c822a5c88b178914ce5df81051806040a298c41d17d6106204cc099012609fa297cb0f09a914ae1ad846b0a7e12f2292c5430aae00c415b421984322f0a290c18917850d161a28bca87732efc0868beb02110d9e5e282c905850bee30581b10bc50bde402880d03bd0b865c7872c84db0d9c5e1426787722f2a132cbc102e60ce40f94251901e20440ef424383ca1c3a0b9c1730fca2f0211bc9d913aa077a118c12b17fe04c2107c4fb09ee2f52074ca5519222942005c2310a42083c11b825b1b5e090c17b82e10016094413282671b1e364413682fb1a8a350c6c08d7f1a2a345c0748797177d0bee68e8d3105f6350c6bf81111a490bee69f8d2d1a7a354c6b38d6f1af10b861708d4d05f6047c6b142f785f6047c17b8d671af6002c6c845218a0a3762118cded1bd614846ed82311bb9148612d8dab06160c4c181c5051bad096e181852105ea35ec12d82f71ad114866c682f51ade35da17ac25b1aca358c136825d849a352212dc24d05c2353a126c2f50a42149412d825d0a3e0932292c24f1a3514862708d2a8a3f33a402d8cea8a373a7c0038ea08a2f3b640028eda8a2b3b9c4bf8ee88a273e7c2b88f9c8a2314447fe8b1b1ffd14465e08ffd0bea3ffa286d0290942409a283d0490416412a17cd0510012414a17bc2e11aa60be427082651a5d0b8617b8507049e0b82283c4e11a5914166e68bc71026373a15dc2bb1789140601881df12de294227acbc30c0a13941ad84e78306087c10c44e59786088c271c04d06ad0bc672a82f11cad0e3e5e5838f00622d12270cd250156349a26fcd7f1b021eec3da81e289bb022403e421588da0e4425e421197860844059821489b7078c0f581e089b30e8c1f1838a89af2f2c4eb849689ab2bfc6478afa89a71da443844d19556320c55644c588d2117c0f044b18bea017a257c03f08d2105a256cbc5089e11fe05081e0852311fc14842c5858a2f12255c65f179512a65e58b771689129e27480ed09dd12964058bc689432d643388bca88b30b2416582cf03c2116c22c8bd48937091412381da892f2d545a6449591e20cf45e0449381d60782248c5e50bd22f52247c8e711ca23ac5df8bc10082041a1a8cbd506a20b24160448d8f562efa245cbfb054912265e081b109072f040b8821f03f10a9e1658171054d11d619481e1007a043a22cc5e508ba107222bc24700f911564b8897703bd016e02d8bc288a7163c2c681da88a30b2c161444f85760b0405a8441859a078221fc091020910f63db87b917ad10ee56b8ad315a22b540f187b10f662f5a21ccfdf15b23f8221bca33146e078a1edc2a117ea0a921d3ca7f150a2f5a1bbc68b074d00ce5e286570c860aea018c9ef06ed009e5e3880310ca234a012c033178200c45df8057004a009c5e183db07f204c45e28bc7120a23b4404878b11a910ce4b281de885727b42154431a05e1a54818442b92ca294a213c8ed11a5109660a82168847382470f44219caa0b4472b440b8fda102a1bdc75b06f50f0653783c0881b2f0c10d8c1706ad102e5bc8409958e321456544058bf62f52201c80307ff1f643e843fda022081c80943fb9eda13fc7b743f986c204c21fbc46f0cb90f9e237865e87cb3d0c7aa43e19f5207bc7d543bfa0660efa1edcbc7006200cc5df8bc111da20241ed8bc507c224143c588d487c3009c012805717fe04aa1edc027004a015c5ff8bfd02550f462c18658878f313433043c592922b221e1cbc70f16235a1e0c78b12c229521cdc39b20790efe1cd903a877b2b4c5688bd687772dcc5b48bd68773198c6158658876f202457f43b58cde0ece124865e876319bc32f43af9786182c1ab43a7849219921cdd037041240e21cbc86710ca077a1c2c9eb07090e3e431886103bd0e264048afe870f25841bc438593d2077a10dc21b17850e0e4a389aa87032efc476836e86ff) (ReplayFast.packedGroup 6 0x10523b7c2bf182a0b023b5c7eb0c7d1d9e5e085690dea18323b2cbcb0d16099a3afcbcb0d160ed23acc30118ea18923abc71704851d5624a86248ea72f1416581810e351d460db81da8e9f249449e862a8e9b1594064853a89b3201c40181de8757187c26c83ab13551d2e01a843e8e93076c24d87448e8f05b437fc1890c39033e5df80cf0dfd1d160b681ab0c391d0e5e282cd01420afa3a0c18f0fda0afa258c05f09621cfe58d8bc08de7169c37943ff90060ffa39ecaaf155a24bc3f081e28e7324a43154737924e197239ac68b0d2a1752399c229045e0d6a396cad515ae078a395c1b117821294213472984da1892393cbc1044600fc0fa472397f612ea38dcbc5058630041624425978610941ab47138cde12842da470f90122c3c581470d9256197221fcbbf067210fa385cb7917891c261a7836317a91c1e1c8861e8e0b2f2c33783b50956217c5e247038cde022425a43b5876a2f2a380c26304c2076a37fcbbf0672021408246fd843e088c1ad46fb830e187237cc58b0b12076a37bc1f1183207ca37ac21f04460782379c5650a751bc65e0803f0446181a297c8090a5d1bbe5e0833902da07ca376cbcb16aa16d2375c16903c11ba601b81c90c211b9e1f583ed03b51b964a3862a8dc70fec7bc46e1977e04345fb810689c33f8c27046df9f823f5236ecfc11fa10c5e7db8f95062d1b6e7b88f828db33d247b1469d9e923d72340cf251e750a3e1478f0e8cef3be4787451b9df23c5228ac51b0a2919c672d8e708cc7396c73b4661861a391232fce2f1c89156e7178e4a85fb0bf470f45179bc237ea18acde11be90c1e16f855b1e4d0b7e14785171e210a3e14782df060e0c54761428f851e3bea16fc65f05be1a04744465f8a0a19dc739450586a219c472e4351861a198c723430d861a1984718430d85fa197c7104305985619b45e2866906a10bf617e85051c150bf617e830d1bed095e0f380130642095a17ec30505fa378a017c00f001a079402a836b005d136e23489c1138e117c26d437b83ce1dbc1bd440383d221942014511965e1d02286cb910e79141e5c789ca849b093434e426b849a35cc13585111b0d0c1612683050a0e35d21fec3fd0a191a661fe86988d0b1a1434c46d79fba3fb236acfdb1fd91b4e7ee8fea8da33f6c7f546cf9f7a3f32366cfbd1f951b2e7c6831a8d933dac7bf46c79ed63df2362cf691ef91b0e7a18f568d833c6c79846bf9e3a3cc235dcf1d1e651ae61888f04851b39f414646b59cfe0a32357ce531ccd1ab67288e668d53394c73446a39c4e38ea350ce291c79002e0058e168d3f002c70a469d9ae60c12126c69d049a352a34ecd471ac10be682082f8862740fc17c430ba0824112181d03f2089096e12d8dfe85b3096c6fe400b84b6002c700425d85b2379212dc69d06060c4c185825d04b636b234ec2d91bd11a6e16c8de685f3410c17c439ba06a0e6a286d0250a191a66811850c8b0340842c04697a03e16021fecffb07f91a167fc83fc8a3f3fdc28f45139fea147a270cff309c10c6e7cd831a86333e6418c43e19f2e0f842898fa287c30f847d7455b9e1a145e1478ef686233b24188430f9d8e0c3a184cec5061114567608306851f0c5428a85171d7e0a3c76745178a2e3b7228ac5151dd50a36747828c85ff3a3417f42f39d160bca28dce8705bd0c5634083150a363a142ad8e948a37146c75146819cde19de72c86719c86198e71686619c3a197e70385059be60c3617e8dde860b361413542fd8a22141418683051b4a360c17e45058a0a3742288cd710a0f351c6ae424f99b6093a18eccd9049d0be618e82f90a0e413a17cc2f920ad0c7618e85110a0e4132288c2f920a90ff61fe900f0a2240121fec3fd2031147e28f900d0a22400a28fc3fd202d1386270900b0a224002270c3fd20290c6e18d85131f4d0c6e1f08fb286330c642898fa486330f847d84317862e144c7d0431787c23eb2188c311062e0a3c76b43178a2e3b92188c5151de50c3e1878311051e3b52188c5171dc50c3e28a8ef086130c24187828f1da50c3e28b8ee0861314547774307860e0c241478ed08613145c76f43078a2a3bb2146c28d060e156c74e43078a363aaa17fc31b05fe156c74d42ff8a363aa2179c31905e6156c74c42f38a363a9a16fc31705be156c74b42df8a363a9216cc2d9062209746d4830885b314146ea426b84d60c3c18382ff1b4d09ae2828dd2849f0bcc270824f05be09ac16c851e89271c8c0218bbe88b30b3422c438b8002107402f84930715115e02b813700c605245df841714d61ea2227c44f1789028e0f380a308ad059e0f481c1030e059a32ec00112de2524490465b83ce1d7c3ac465983ce1d9c3ac465790f221d4562407d83ce021403e44d98002136232ac1e70186028c03e449797822c3c3f2882e89170b2c0b8848b054d0ffe0f483fe88a3125c5e5443d978a0604228443b95a22b4c21e843a84a70ea41d5825287bf0f5c1ef829a8ca713bc62084f08ca313cc5ff84ec83ef2efc3d38c67065d07d65e081f5182207da060c1eb0181192e3308bca8c8f19645e546458cc62f2a31fc893178918e64478bc48c6b22445e24633911a2f12315c001124108261048b8c8417082c367410982122efa314c7a5177d189e3d38bbe8c4b235c5e3462391a62f1a1aaca8506a9))) (q (ReplayFast.packedGroup 6 0x24c5e384e311ca23ac430c86103f202cc1ad44e386820a7a08ec4650aa200f420b40d78f162efc47288f101ae1e2c3ca88f10771035e448832881ab01745e386a50d6218c4324863d0c9e17042dc80d51782138c30e84fb11b60474068882b0eb21e2c3ca8bbf027223bc05c80d706b6012c11848ef84320d4c5e148db89ee13ec24848d9805a0d6a415c3670e662f0a1b3c26d04310346428885d178a0d9c16480d1054517965e3826d06c220ac3ac44e3812623bc06a8bc1178e2144154835b0bca138c46d88d891df0a8414f80d90bca083a470cbc7168600c4403862291b71e2c5df48d996ae2f1c42888e503d2188c5e188070e1600c45a742a982f62f0a0becbc710a22d5c5a7817d06b5035646b85e702da083c19982a901aa139246bc8d50c3a0d6c0bd8bc2821b1e2c3ca88cd02191c2e04981670e15234601d8bbe80bb170c02e48cb86c209fa271c20f02a2138c45ecbc70f2a22f2271cbc70eb209b45e1822f09c522f610788bd009a2f0a45ec23106a62f0a02ec6490c9e235c35e8bc700ba22f43fd8bc1036e232a45ecbc703d222f404a8091177e0dbc3c587210e4a188c5e18bc10366234246bc091177e22ec1ad4381977e1c841c0417d82fa1c2a46ac16906b5234e5bb8b4e91972f0424a88ca91a3088c0fa48cf8c4a09b410d48cd8f1604dc5df48cb82da218245ec867168602445df878b0ad50176324864f117a232c2ed85cb0932127c324864f119a2f1c467803f00ba00b45e088ed118221742128bc4919f2f1c2098065009e233c47a87fb0c19233e460885d084a2f12466c8bb06b5232e0488bbe918f05cc30348c591ca23ac30648c3815204a2460c3c304da0d5a45ec499093e107402f80fb03c222ec0488bbe91772f1c3c588bb10ba2f140b58167178522ee5e388b9178223b431184a5178605ac0bd861c917306dc0b4861d02f62f0a45ac17f036e1872459c4b9097a0224458c39103b522b60958069024d229e3c98030847f08fc12f84a703c122965bb8385169d228e7848f291e56155477a867691432de42ea423f826a027c0964105820a01bc08342399c06381411c823f03c1227e2b6889d815213a2391c46d07221c8c10a489783e602e4306473f8bda1cfa44ac961112729bc52a4891853e02ec151488f8726107209cc13902762f52446cbc10fc62c3c2fc488b8826311420d48898966312c25a488188de1ffe33784b48a3b154c2b8851d14b5037606e80d106ad1e765e18183043e085a364c1ed03c515ee53a8a7b17ad0c762bd87ff1f6a3cbc7a08f290d91097618e8df117862f046ee87c904ba37e470646cb8af61e7234dc7ff0d950c5e7da87ff062d13862bd84e087c31ffc1f04515863a1a6a282c7a70a290c263d38308849f0c7412785051ced0c3e3d3830e8d731e9c35c42d9863a0b6243ec31d04b9096e18e825a85bf0c743d3824f05bd0a3e127831d0f4e0a3a330c31d049e19821a8c31d049e0d42183c24f063a1e9c1838f3a90ef093c18e85051ce10bf618e824f05f9047e18e824f023d0c3618e824f061a392a351c00b0d451a8600586a08d0b15ec34243fd8af60ff234cc57b0d31147e2bd851e8a2715ec28946cf9f6a1b3a366cfb50d990c663ff831886371ffc7c7831a90e73ed47dc486d9f6a3eea435c7830f0e077a434cbbf026e00ec086418b83161872431c1db05220ea4274486183e601740fc4857831a0b0a42ac4211cc5210e5828b0b17ad210645a88b303c520fe0f1872d12862b2241eca790bed20ee0858be902111eb64a487ac907327744ef81de906f18140c4827e906b032409648338426308410d48319e3e136c790450b90ba0df2281c5030a162f52417c3d307b2076a416cbcb10ba2dec2ea482b90ba2f121d9cbcb0d160eca135cf4507f609aa414cbc50d22063415e48278e5a1022411c4391fcd2086223844917a920665408a5c902b29945294813977e01042a8843e901b0e6c34b83bf0ff9202e1288af8900b2c3458047fb91da02445df469f96aa24ac553400b863a1a7c4028def10021fec005480585b2002a400c7c91bb50c766d081731b45093e400824f09260c72400cbc1063a011412747ff9f26154c7c847fda08e0be23fdc25d04b51fe659f8ac48fef2de45a743a187421fd627c86508fe3360409e8d7e837f06fc56547ef8a8614ea02ac0550fcf00d430847e58c0a178a3efc94f159d0e961d2861e8fbb00e430841bf837e2b12364cf3f1ea63d9436447d5810e195211ace03046a38123e8ce551152395a3e7cdf1062909ae7a6824d9ec23dd208fc24d023e09aa3e6c08d0de91f2e77e8f128f93380c1138e048a1f3db42878f6e8f8f2f043ee88390bf91f167e18fd28f7b02a409347b99c5638ca3dbc95109e51ece72a88ad1cad10de7b684371edd1eb6493862a8f4b027406046c98d921b8c3658f890d9a0c643d247ab912e1eaa3b5cbc511321daa3d5c89d17ad1ea67b28f7880ff01fc30b47a79d760e5475e41978bf2065c2fe47a58da23eec3ce8fc71fae3f9a3cfc94f164a26ca3cec6850a260e6c34b8303077e0c4a3cdc89b03c51e667198e488f2f1d842d8478f8cde16ca3c6c57d0f12063c5624789978a1a440c6857c8e7b1cb439e47818c8e1a2c5e2477f94c629c41de477d965a182c4d5477b963e2c145804779925a19723bbc5ed0082) (q (ReplayFast.packedGroup 6 0x5cc5558b1310361cfc25c8095050e18a419782c314c606e44818bd6855705b45e0407180e207045e140718c3a01c40c7817d081106ee5e38bbf03d200c41ca82b707d2154c25e416f89de30f4276410b978206dc2f6839303c21c9c5e1409b9056026c0b78395021603745e0416f9056142c0f480310c92193c5e380d5178a059c5e1410b82de2aa204dc1bb105607a435e850b006201245e386a50d6218c4324863d0c9e19341f7809b0216024c41581e90d7a142c0188049178e18c431e864f0c9a1fec06e892b072e077c5a7875904da2de415d80ab0b6227f415b410b82da2f0204dc10b07b6125c04d861d00e2063c06a8bc5055613bc5bb88a5158e1edc1cb409b8136176c22c8553056d125e0f4803107de299415b43ef897a2fdc25b41bb905607a435e850b006201245e386310c9218f4327864d0ae2167c5288a5712fe154c45c87fb0eee2f041f781bb178e03545e28167178506ee3bb8bc103d205cc24b8aad01ba12c40dd89fd03c20e5c0ef85b101d62d3c0558b7709d9116630e85c1083a017c22c80d51789042e085861d03822f0a1f7cbc70c62192432783ef05522d3c43088e502d6188c252861c91732f1c0f4850b006220ac324864f072a22f406a8bc51172059c5e148bd8d7a07a428580310b3e0e5452b855314a225fc41580dd178206dc02085ed0ad207842bf88c7155122e60b480dd1781218602e8b7917890fbe428885d07dd20ae02486310c9a2d543ca47b7929a1eda285c0490c621924327864d0a162cec59a882b16aa142a415c795177e053409985ad178205b41f9861d031e20ac20447958aa2024425c45ad978e1364213450b829a04cc0248bc70c7a193c32686310c9216b402481e90d7a2f1c31e864d10ba2d0c5e2850a8b5b1e545e084d90b5a188a3fdc551097905460a6813302a22f1a2d6c8ed177e1fec2d64795836e05b430e818f0f2a278c59f882b158e2544328482b83122f0a3cac61d169e1c2c5e1473f8aa630ec3148095096d17362a98a528b5b154425f84b9126e0372285c13301b225d452885710a0302a4277449782e62aa455689370e7e14c21f9c1c117850fbe02e8bc4866b23b40b68bc08483239c3b68628847b2f042f6806082172f1c085817d8e162f0a0a8c8e509b2188a085c85116b62d3a06ecaa918de2aba06ac85d16f22d3a05dc0030a120782038c5210c39018602081f280bb05ac16583da809307a45e386310c92193c326805d0092173403088a70f161e4c3c88bbf03be03442a8810b12de2f1c315835b048221440be8b570c3a2d3c0b98ab51551018602485cd00ba2f1c31886490c9e02ec02480d500ba1a9435880dd0b9a1a9435881510b9a1af435286b10c62192431e864f03d22f1c47688e1000608f45e185e5009a20dc2fd820f056e0fa42a98889072a0184038423d978e23b431185af10ba09b45e280a90576061c5e14151978200fc11d81f481bb2efc01e8551178617ec1078151066a040a05dc0dd03d20d6c1208b57017608f446b8bc086ff2534315437d8bf6083a1bdcb57169d08f65e388e511c102ee1ad8bc702fa18740b480bb17821d64136871b16f22d3a06ec85104820d6a06cc29b150202664ba850080e31ccc10d40619786063c0c3870b178a209c1bd865d09b1012606a805d03d21af45e386a50d6218c4324863d0c9e02642ed80d9178208f41ad80d101ba23b447082b707d2154c44483f307de01c40248061118221742128bc480e301c42d68bc280e301c40268bc281bb2f1c0688bbf0aa200f409b810317861794026835701ba08cc10740d18f161e5446680d086cf2f141618bfd057d085e5e1821717de0862120c16b0c3a02d4150423d8552187405c8bc3042e2fbc10c40d981b208f45e3885111ce22e41b3835a847b08f411d8bc710a20df45df803b178e024c303813704821e540684241978e2144120875886fb0df43ca88cd01a108f646a835b0552187206ccbc703ba05b45df861d05420a7c05a80d9092a0d6c107823d0c3a063c5e384650c1e0d9c42e8b41178a062c56c840886cf0f0c120c26d09c907760b68339053d04763c58a6f14a504362a8877682170e5449584b481af259439c40d1977e00f42a8810a813302640e08bc28133035c086861d0a1618745e381dd11da23944788bbf112205cc1ad8b0f01322cec5a180d1154e083c08e896906fe24d45298553110102663ac826d06ce012c04c41dd978e202427c86230b5e2174068826d06ce083c05c81dd095a090424b450b82da2f0211dc23b047a083a1becbc706ce189447388d1118904365e3850b06fa2394086450b8136024c5e382a1053e02d406c849506b6083c0868bc1047a00fc303437d978e214404d809309f22f0443088eb0c4a09b45e186f502f6181c46c8356821b024c5e388090c4621745e281671785035e5e380d70126043442e8bc502ce2f0a086c09301362f1c3c58bbf021a0df45e3879303d21e440ef897b0f162efc27c880905520d6c19488bd023a2c9447b437d97822fa419b8607041e02cc11e835a821b2f1c3c58bbf11b61e5427c886105520df41ad832904da23bc08640d781ae07045e140d78c3a23ec5e384f901ae142c1b3882b0172083c1ad82331785142e5e3850b0afa2f0a47dc16d178123de5888b0291df00b411848618136024c43048db8136) (ReplayFast.packedGroup 6 0xa524abc4730ba925562fa8b0f1781254e054856509d1252e741833d1d01096e12d8df11bf1251679b84731e691d5e3c38756928312845aa84b88c5b128431685d8853f024419c829f127b309c14e493b94ca154c0a880f9096922365e088e5111901560de805492732efc2a880410a650036049800c926f2aa46408aac926b2f0c0d8827e925b08941108bd4924f0e5c5a748f58ec616c203bc1e10882023c037c06f00ee23d40604923960231dc57c425f8aca097a490cf511fce3d947eb8f79121a12c248fcddd0a2e2f047068e0f0f9237bc18a45c1846e170248ecb7910962d5c5a7490997061a1c56248ff81220a7a41cc839117908ce7f2851e845708ac119835a916b39541758e5690e712ec5fd84bc8d9f19d410546af96aa1b3a354c6af0d52395472b8e4d1c8230d471f486d96ae2a9a3d3c97d15f50676313819d0c511b3e5e585b518fe16da1bec60906f919ce1078bd50ce612da366c3bd17ae2d7c554469b8d361b3a18dc31b0d9d0c2618d86cc85e70bcc18442d985b2384212dc25b1c251b3e43686ce868321b47e4431186823dc47c3430f861e1e9c1888f0690a70c3c78143e1861e3c021a0c3e110e50c667c58318867b0cf45e0834111fe2efa41bc15712111e9601087a4878b25241e28c7315991c2e0b488b4815b02b43854055818a01523d6c95f0f5920ce0e088368f0321445e58853108a1e023a3c1ab0e8d1cde5e58b55168d1ba64ea873684af0f74374400d801a095a3f3c0530fcd0e962c483a48d93270426289c70d910f6e2c383da900720cc5e147598eb22f1a3ebc84d0fae200c301470d93aa1c3228bc5150a2d23e61de843b11f20d1a48dc97d12f6077a48ccb770b6d245e42885b4922b187c0ed491388a6187a488cb551795243e196861e921b3e2418c490b8be6082a484c72d0fc22aa2483c7db0c0524164e7894d117923f659282b28e231c4412148fb8ace14ea0b1c3bd04a5032e0658163177d04be0968bef025d231e34d86cc8fcf03140d787e6917722ec4638bd4826304b45f8813091eb019c03582a287732efc04583b891e325bc4ba88d691df2c9438748eb9eea23864398f8507c1236e47688d08edf008400c8bc5088202743b748d98ede2f1203bc07500f60a8a037c06f00ee0a8a46bc85b10b2077a411c021003e006422087a48ffb36040a18d7e8daf3efc7e18fd90dae1a141cd87fd077e1a5c411851291ab2d842fb4495978e1254468c5af18fa188a466c9730f65231e78f84671e4122f6495862a91773c842318f1e8db73c7c6248f20862f1b6c18b48b992f60942219c96b0865192e5e585b3189e192a457cbc71202238c31248a5901e2be21a4c94f069121865e081fb17da07e2424cbc7060231ac2de4841827a1ed45df42af964a0aba41dc7850ec221242ba482b90762efa40dc0fb03c120565e28e3f0aee392472f44e789ce2f0a3fdc29b18da0de23dbc22303f91ece52d8c6d14a11e9619487a488830b2c220479588ee1d2e337866481a72efc2a18bbf01a61d2a38cc9e113ca077a2bac9e50eea16c223dce551cae15d44578bd6874b11ec1c883cb0749155e73285571c7e392238ac9d71029107e1c8841e8dff1c5412146498fa21ecc0f145db93ae17065348a528aff39544208e56813302645284521883230ec20b450b8b8216e41ab448d814a185a049c0c3018a076a038c54d17a9012603880490c6218f4327864d01261232085c5690a41024e0858bc70a160354049857d178514862bf81e08a17275c2a88091097112c64368fc6891b1934318804900e22f1c32786491786042c0b38bc501aa275c2a88091097110ae054816e87e72f040db823c866323a458a85f683ab02440a841bb8856294c4b5839682fb0e4c0f0410b96aa1e52038c07100921af431886490c7a193c326810b167607540b9816d17822c3c0b68bc1178e2efc19a878b154e05f40dd41d58c9218c435e80710c9a193c31e804902162f1c42e8bc502ce2f0a0bec8070e2a17e20bccc3b0971042e5e38bbf0f160fcc0f484b10c3a176c0bc855314d212f445d817d021505e65e38bbf0f1607a42858bbf0962176c5e3878b07e618740c781e911ce238c47a88f311da0a7c04a81790a421bfc4f18031066210ec0ea873e86632f045df848d0e3217b40f94179978e1e2c1f9861d031e07a41808bc302ce1c2c31f8b4f039e00c4198817914a9142e311850b0062275c0b28629012a12e461d84b682fb23b40be88e1169d1cfe15587f88bb72ce437f8b55178e1e2c2a984bd1176042c3ac8bc302ce176c5e243318ae2059c2a580ab15a20cc427746ff978e1e2c15b450b978e1e2c15b44b1978e2efc3c58093066a189413684b116722d54285855309720a1c2ed82c289632f1c5df878b066a18940f486ff11c212c237fc26d012603545e280a90575176e48089030efd142e3c582b6896305b45e044978f261e440ef4459824e300c09443db83821bfa0a8c55314ca12e204dcbc70f260542038c04903d22f1c318863d0c9a01c445387930f22026c0f481df07b625ec31543db929a0aae4a8865081bb25bc31589471296194204dc79303d21e440ef878b177e0e5449583ee80e3012435e86310c9a142c04d81bb0136012431886490c7a193c326807105562f1c5df83350126037459d87590c4609b45aa8b5316a2)))) (q (q (ReplayFast.packedGroup 6 0x39ac2494195832a0d1a424c4a7089d1d2653486288a13115428446e58eea23d2291c25103dd04662e781190ba2159429d450992561b92182c92b0dc9083628f880c828f067c0f141198e92046423984810dd904663a4811916aa14245e186090bf61d2408c81630b92173c6058a3916f22f1434a80a9094e0d8459f824906ee2afc2278305041a051c094450993ae2d3a1d5c50f03c2094e7b685091edd07be58689631605058e4e8899e82332f0c2e785c90eca2f1459282670b522e0c5e380df01b6094c5e587490196174421888490c4622bc136890311e61e3c12a81db0c3e058c4a88ac5031e07bc5e585cf0b92099c33c81190b7617442e98b250a4625cc53f89b7075624b402d821a907b273452645b382b2057455c4253978e20444078237164a173c2e482670b521744065874917962bdc5e38765178a2e0c457885f04a223d42d982550b4e187c4a88253158a2b44569887f157916ce59285cf0b92099c2d485d101961d2457b8bc70eca2f145c1885f04a21d8c45780c915de16ec2e985b309422a845688ad3157a22dc481883d0876287255ec0cb149e23cc5348abb874e2972550c4d115962b340b9818f12a2187455d443783d61bd2119cfe71fa608cc40640bb9eda3dbc28780bb086d289e0ab815b157124c64988a268e931d245e3485f9256252431547498e922f0a228c6950d1611423a4caa110ba2f144338865157a092c2e485bb0ba2174c592845511de20e40f280db06c21c9c56087450e921c6c148885e95832f141b08753031e061c14885a70c3e25441cc8ac50d2a12b255fcbc50afa287c34a8450907321944338455072e252441c4abd8c0a2f0a523c33d11da291a55dc61f0b4d0bae72a82eb1cad2a3654688d68e231cc4128871103bd2ae63968acd0812250c3f581e2954b05b430e4aa18b9e1724125878e953b120413342af97020aba52cc7eb08111e3e5e584770f1d28760fb804505de29641a34945851e1a02129c951159231cc12946978d2e0efa42fc9f3088110c619e8622851b2514218828c8daf10c436b431d928a10c418e4681928a1a02127ca1d10be093a361c9450d850f964a283e4851f287442f828e8cc3287442f866086a3287442f835090ef287442f887685fb287442f82fc823f287408f442390be108a186c85f143a0c32351c85f0d45002e42f800b1c4e38f21cdc43107350efe21883be952b251479f4a9390be3892548c85f1c452a3e4a28f40951b252445e4a8b964a2c3458182510f592a26199822103f12a1e432886708aa2a0e1288b02949b25cc5264a7d8fda2b1253dcb8114f3253c5664a759796191461785b28f3722643cd4a7394d21e2c5294a61813a04a252cc5530829293e065862493bf00e44ef4a4d94d21e2c40c4a4b8f162372183c5470eed0b7e42f8945143a0b7c3408733060d20362188699101929262108e3e948f2f040b88861017e0a92521c4a101222222520c173155128f67308e2b0cbd28ee587880915f501864aa8b0f00c22f0251ccbcb13ae1bb2346c97314a90b9e1738bd48cfb19f4346892c946f198c179491797962d5c48b44139886104a07ec0fd019a0782031c07900c6206a0bfc17f02d21872399cf090db510c6218902f170640c2218c43117891a8642f8e250d41155e727855684571ccc115820e85df0d1c631832e85d70bbc17581e0946706cc5e1485f9c32092c70d4855978a3904726885484972f1c42f824b178928c60a48128945f00fc2258520945b12c47eb4a2b92de25d40ef4a29808a1052513cad5155d1d460de8750892719c42824045892601145e043178d3a0c5a512c4f1180213ca25fc35b08de12fa16dce5505b6395a50ac78b142928860ef87190c55287e345857c858b11041624a17942e28766a180cb1a8926e671a8e4913710f9e34583e692db0f8478b496792ce25b40ef43b58d1611bc337837118ae0ed250dc0a709d12866426884f03bd285e6b7811e942b23b42d74603901e180a509cac9190e2b2a20cc173154d013e027802d083128465df813713952276348889c8ca713f404f8652941f3c7c2628f20941b0bcc72f8e7494173c7c3648f209413032c2a98523056d281e23681da940b02fc0f04a0388de1b2a4a5c4e9189613aa490c03f047607d2365c35b074213bc04f81e085ff12d403a84bc85e7252c179428d92961aa4727828d1cc61ae473c86c105fe0f941f086c51e2e231c79686d11e822484365450592961412500c94b05fd1ad64a586b493ff252c14642df92960b7a147c94b051d0c1e4a5830693fb07841ad8393097527d634880a109d927ce1cc861e93d32c9458049e789de13b42b889511365277e06f80530c211f3625e84b907261f324eec6670cd624b24e5cbbf00761b824e3c0b503c11a4e34386930bb114ee29f846b0a7527162358473056d0d7e5e589d706bd270e5e589e30ba9270612c8487014a01f23dcce630aae15dc3dc49bb9e3e271c79049b98842397a4dbc66d041526b6532896114b5267e5aa88d2837706ec4328496933b0cf4314499b8aa629943bb4999829604cc3c980d8932f022c0874993872e234a411c08b1045262e09a808b0205260e16782c917a925e604e813087732efc09a83b880e31564038496b8fda180a4aec9690e29256e3c882508fef212c3fb4959964a16ec57f429592e6) (q (ReplayFast.packedGroup 6 0x1402594c0a906c211620aec15f02b2057441f4b2792e62be258fc97315f10cde1108336963b0d047eb4b15808a18a216bc05b05ad2afe32f8670908f211c55f4b1382ca18a20cac1950c512bce4a8894a95cf19e41b84a9d9bba2f045e18df10f922bca451ca950db6228a4dbca3d0842397a067c0cf164a2c344b48b00903729944b48a528e5f2f2c3438a9c8ddb11ac10784f28cb307b40f0459b8aca166a0f9ce791401033e06781f30dda1abc12587891785033e40d8bc1164a25cc57c8a330cb2033c32c85650cb22f1c5928bc103e625cc57c8a331786305c3438b13000222f44a88ae7136e277c2cd872f03b52c4e58a880f1466305c128886b03ce26dc58940cf977e01042a38a410dde033c4174b1b908a239c3124b15978a09243c449b7982e0f64417859b0e5d19665e38b251782206c4b98af9178628cc5398bbf0672010437781f50cb2147404885328cb308141018a73177e010419c8b2515f2116405580a9178a19640008093102519665398811101e094424b88d70cb2294c2a985328a8b1a9c2a289b68b371a1c2cd8ae70df12c4e0f3868710b623d44ef80ab0df21cbc4314a418082290240dc955164a25cc580406580ca206a584ce0d15212c1e222888e8d5f1abc5e54ae7890e2b9a1fbc66f07ed286e2438a1a951b3ca454a41f38f5a07ca18eca65092e0ada0f9cbc7063a25cc5928b0112aa2f04020833915f222945e18a33102207cc0fa86ef040a080c100885f0d42079c24b85cd105e0fa452980e90aa615c4299845904ea0a1c055871b151a19622e6ca410b9a105222dc45b13052bce18a842295e3095412c81da95db15c42948a5a8f0b1e142e04aeb873a1942574c44507912b9e05284e88f5b258c3d64ae5984e0af244ccbc5048a186e0c3857c85131fac56b87e11132186a134c269051212aa150c2a118220a8a571c4231c692b8637a81f495bf2364526c4a708811a864078a4d04a1197e211865e8c9311ac2c0c35b08fd103e208840f0c190efe2c083be8beb3bfc789450f9e522a547a6431d977e17d45e383e8851b00e40fa425385d6001432442399bba21f412d8a93142e247c5488e390aae39e450083e11e2e1a8435489ff0d721b041f28f5917820a3418e850f04a63c4c11c8efd061a283251ece3514792b761798e351cea28f671f88151c9228f223fc4f309de0e7423f4adb9cea0bca040c0810c2d2b3e0548596958709b43aa4ab58cf219a425549b7867626da20ec41d17da106a51acb0b10860ef45b88aca92cf092450f487b81b6029409345f5964a25cc43d8bbf164a17d44b98bc1164a28cc57c487b95f22f1c4088839979620e451c45f597822f1c240856512e61c3457c8b010ef6204412885f516162f0c393887b178a0d84124868b0152212243dc97314d21e2c52e8a8d115e23d40558a8514fe0ef41d38b5d16e22b2c566887b12a2082451a84f08f5b2c9440245d39e9e3d841fd8f748a6302ec5df85d10b9e259c5e385310f5a29944b98b2503de203c24b899f14a514c65e18bc70c12259c05d8bbf0b9216ec2e885d30b9e14c45e28257156a25cc5e38b250e1d2ad65e08777008215342ac8ab4958324b419bc3370c192afe3f68906956b2f040fa86ef157e24b419188f78cf2099a3fbc09f025d14c605d8bbf0b7617442988bc312e62f1c4b38b250d161fdc2e88b25060e1c3c5e047f781520d843878bc10eee266c19c8a0914b6122455a425780a6031412b47e9901223da3e9c7d30fd2180a397c2550e891436286872e806f2d6c3fb402f806e00ba55fcb5501a92af60548458956b15c4540812d0652018c07584ea95432a044b98a5a867f0cfc2ac89b6926729944b48a5c8d0324cc5868b67154d0a3e14785790d012a2e33b8680950f06140f14a418a8e10524b3c73701762efc5438bc117962f1c2e885d3164a219c4328a4117962a1c5e3886510ce02ec5df8bc10ba20c1c4b38a8a9483266c48d8a531192125c5818339179601845aa85b7117a24ac55a8a40950f2f1c5e58a8717962c94433886512361c3a543cb550b6902ee05d878b178d293622a885e944f2f1c40488510c45198e3a984ac817702ec5e0866311da2f1a50ec91b0bb5267e24085470e9923de4b188f68cc7198c05d8bc1161e2c945e388090e1e25c45438622916f216c372466381762f0433188ed178d198e331824b01762f043b2cbc71012188a331cbcb0b92173c337864a823304e411840bb81761e2c5e340bb8176046453489d7056d02ee05d878b178d02ee08c899f139a3d644ea89d91796276c45b8f811f7e17242dd85cf164a2f1c133825117061a1c21c89730e1e2c0c0748b0b160a2c3477a8495017617242dd85d10b9e0bec5e140bb9e12289c5428a7f1ade11ec5e180bb1c562114473862281771a8c6ee887d04b62a4c71b86a90eca38fc7268e630d6a1ae408f891f152238cc7248e5f1cf628041f08f170d762f2c13386871f9e122441880bb1e5a28746ee887d04b62a4c71b8e4d1cc6047c48f8a911c66392472f8e7b14020f8478b87c9091220c47968a8f0cc6197c2118df10629287654786d10d861b14463499f82322f1c1f448b797962f1412483b48b6731cc2d94663a03a198c1798efd1e263ca454a8f531eca3de448684b11fae3f9c406851f1fca3f4c7e188e11eea3d847a786810cee) (ReplayFast.packedGroup 6 0x8d67018e05178608d449e4bcf8156049a5e6cbc5030215f2450cbcb10ba22825e4cb79139e2f1405484a6977b21742ea44a99796278c2544bbb88d61bca4e1cbcb16ee270a533c47309f20fba524c35b07dd0bde17b8b02946f13bc2b889aa91ab088c02884248ab72efc04883391271108e53388d4849f285c28a8df916120c54211855b1c560d441278a49146d2ee63a885ed0bc52ede1cb87348d43258435041318652078404b8130935b27344d64bb584922f123e3c7c706ad2a4e4768a928e571e2c3954ba784da2e9a5d9c3970b692d764eb8b5c97630f943624baf84922362455c441174919ee4558208867f1a9419f42cf978a092433d82cf05810e7e1cf844508852eb60d886f50439015602a81da8b430d842d044e3867a138a5d5c18f15891f5e3f687d686bf2f2c428835e80df110403781e097530d845e2493d845a0782271c93d09c502f605e829c87030d841b4422f977e1db41c040c7839208ba05bc0b7018e085a5d3c18f04fd0ba617682e903c12e960c082c687f32f1446c83f9026e11025d1cbc506c22e523a3c2550e8d1f3e3e78ba190022c225c7c05906c22e3a5cfc9a7134623da319c6330c7231f45e2406f811601ba5cec97311dd2e6e07c844097331a0c5ea4b9784921a2c1b84b95978a1a240c682ba90af2f1434488569727239450c862296672ccc5e245e98bda0bea19fc5e9067d1f3e28b87cf13cd25e609a89789723095c0ed4b8f8ada2af2117c1c103b508a6114822f03c12e364b18b4b961a2a0a573c0c906c202a42b2823e9583239c549c78b0c45276e72f8a008fc305c40f0452392aa2c0214cc7e10a462c945e385cf0b7509e614c827906e119a63348ae691ef2b346398ac88fc3148c549450d8a1a0b5a38bc2e303511abe0ab87e1169517465df87870e2d148e0678523164a2f1c2ddc9d513b215361288b1e820f01042a381068a4716ec35780cf13b62f0c4eb85230b9223dc2a64523819e2c942918bc68a9b18242fd8c21178202ec2e88bbf0eee01042a6855915822f52291c9d513b2148a357cbcb13ae1abc5e24b8b8e3e189a5c4cbcb10ba2de42ec4b87908e246c57c4b859e5a1b0a5c1c4930aee1e0a5bdc7830cc22dea2aac5551de92dfe00c808d097d2dee2bb849296eb087c4304b1399222c4c11b4b7397820ce411e499f87ae267a2f8c86b106d0c2e42e85f0810302040ed42f986160be25b6c8e714951df602d877c8b2f12042cb479584921e525b5c951129e254a2cbc5650a6100ae01585968fa31f4426f4b6990a63c5a5b2c03b03e92a465328a908cab098c32a4b618b1e114c191848c96bf035c0ef48fb8b4e23ea5aecb5501a92d6e337846f06ed14c63458500819f14c4067461b978a1a2c130861a933326644c9430787ae0c1a1dcc0cb07712d2e422879b10e129e60f2845286272ddc53c430386060c4a2d9c5b302b929de1b080a90aca212250dc68b14350ec623783b0902b205456d4717977e29dc38b8240963716a42ce8646956b047c18a49bb9e5a287a151c66f01220a8a2bfca8d152a26ec33b857f09252a4e2e780ce9523058c0dd8965129a1ce2547c46f041e13ba4d6ca81135926de5c0894f1589156e7158e330ab626da544cbc106720a6411e49158fce245245bc0a9025d1f4e2d385968f0738ac1a88493149221da230cbc513be076c195c26306550bce4c1846105e51426407850904a10cae5e2836106550bc63c188b685cf395472b82f105cd1f365bd8b4e8e231e1c0998710802715443e6400d80260054006414f8266053a35ac84d0fa50c3e35a830e93ff27fc18746b98d6a1ae21cdc9ff0d710c2e1cd830a86070e6c18146c3951e1b0a51eca8f1ea5287e5478f5085b30b64549425b84b62a4a500ce7b1401279e7078a90939f2e0c34a8bc49327278c4c9486390c62f1243ac875178d27060b789e692b32c6c5e34859956a2f2a1fbc3f7179520de58d8bc68dcb274c37247e9964a1fa2182c9cf060920d650f8bc48f4b2a245e043b5876a2f2a1f3c3e7179517ce0ad88368a8b007c3d240c58be61512017c0c5005d0bbe1778bbe8e17030c4e0458792aa2562057c5870e1502b605780ac906720cc5e1467190b21fb41ff445b88b628f207ec07b01f9141633885048d43299440c4139827220d2067c0cf164a25a440240cf819e2f1c59287910d41277e1ec89de8147022405140cf97862d2c5e080cf178e0a540208b2516b625fc580895516b220bc0f386a096b72d2c5e080cf052a2c94520895512e62c025accbc103561bba5a5cbc7019e20f45df4081812e02025a4c1af0356076a43bc8770a092416482825093bf06bc4ef4b47811e03025a2c8f311c60ef2530c14314c12cf64b98af893730aec03582c28f0b397c51b445b8f0a26e2179c45b0881093e12782f2848309045df4b3795021e7a245c48b0cde01da599c68b0cc5233654088cc9663108c2ad46718cc2108433848f991f22efa126c24d06312846508835a965f07e45f4860684bb0974548491f923e2a4254acf2b1529218e343848112a60ea42b280a9143e098413185a70b2e218a596c79112351e165968e5e829336040a48d7e829f053c3c24a5f94be29fc52d48758f162c6a0dfc79b10f221d40df4b2d8aee390255fcabf0a092c9e043848c92872b544a18acc8d431a845934b2b8aca))) (q (q (ReplayFast.packedGroup 6 0x272a0d6c1b10bda010446281a38dfa004a02ac3e300a905960c08bac812f087c04b41478062247204bc181043101fe04b807e81db2d5c5a740dd813e029415a4075977e04d44eb80cb092e20ac495807501b902ce327800d09fa0ad2002c6bd178e00144eb83e9177e02cc5e1899b056e1f9c065804f12e62bb43fb80490e16076a059c6bd000a275c5e3897f07d22efc5e1864d0c7a193c0768553141214741bc8b5d016503b632786bd178e00144eb83e9177e00345e1863101da087c11184bf011a012419640ed8b962efc5e181b10c62085c076804902f62dfa076c64f177e0034027809303b600a421f400d814a0032002c5dd17862f1c428864d0c621af40b28005028e1934318863d0d7a0e8407689e3119903b65df83ef01da0afa0a3c1470c9a18c427c83ee828f2efc3c58ac111ce13e40a34165978606c45e388510c9a18c431e86a50d6206ec2038bbf11ce0f0c136843100a6059430284f50f3a103413f84e50ca21bd4365859500e615741b9892c82cb1af435886a50c9e18f4318864d1786101c5df8bc710a2239c1e1826d02ca1e2c59f8b79056e2f145e6855314de02a417f841d0582078423282f282cb193c31e8407177e10c45e3885102ca2f0c0298bc710a2239c1e1826d0f1606c410f8bcd119e142c1ac818f01622b144a48b5701aa27bc2d680390c0d05965e186bd0c9a18c40298bc70f1606c42f680390fba05945e3878b13da27bc2d687270991059615b8a0914de10520a3c4b7097a02542a98629032a0d1c15b8165167e2ce401881a50346102443881ad028d10c62038bbf178e2144560843113da27bc12844c986b6078404784b6898312d420a8095162910c635e86310c9a013c2038bbf178e1e2c15b855305fe012438181da880f2f0c027864d0c62193c1f784fd00920e2e04987e7164e076a0ddc6bd0c9a18c40dd8bc6857f19343188c570aa212d417f80870092245215ac04903b506ee4f181bb13c625841c3811d0aa62efc04884b48377043415f40fd84da13d2027c3d518ae1af45e386310c9a013c07e83910c9e18f41c583ef0c3e13040dd8b3f056a0ea44a880011786101c065849701661fb45928ac4880f315c35e8bc70c62193402780fd07221ac4352864f0c7a0e2c1f78bc3045606c40dd8b3f0c3e0ea44a88851080e315c35e8bc70c62193402780fd0722193c31e8001037627bc1284407860209b42e78219031e2c94562440382e61f8c0fc438b83762f1c4288bbf000227bc1288ac083772f1c30f885103760bfc25e84c907162f1c0dd809109690e2e5df878b11ce0adc5e1862514de09b42f6838b16ae03545e28181057506ee30f82b50aa6282415b878b177e0fbc2608b5703750ad64f184cb07de12f45df878b05690b765ab840285ab151416a82dd17a9100e4f188d287f32f1c42888e711810e665e388df120218921aac90306a903f61c88bc70d7a013c07e8091177e1e2c326863d18ae0fe431c82b713c613e41cc865087f32f1c35e80fd01222efc3c5808f012a0004326863d0c9e315c33980e307f2154c53785ed00be0e2c5e181b1080610c44f785b1080e09b421e88af110a0ea443f89030efe1022218c1b1177e17b45e3878b0b5a120c128843087f32f1c5df878b00020adc4f78b430b5a0fe2339c64d18ae0f5430f4639802e00542a9887301da243a203cbc70eb21d5424144039686219c432885d01b202645e2857101522b7a1fccbbf0f162f0c1b3c6f5036217b439381f503c201144ce848881fb013c32686310c9e1af462b82a101fa0e4425a8073096e154c00b8001002a2f1c2f6832d0aa2187c5df80ed0f160adc4f78b430b5a2f0c0d886f50e4e07d40f08045133a224211fcbbf067200ec2994199831e18e207ec6bd009e1934318864f0542315c35886a501f9044e3c580cb177e0ce4448886903c103f600b8001002a2f1c2f6832d072205e45f1861f096a03b408985530aa22efc3c580fd080e0adc0cc8b430b5a2f0c0d88ae081fb2f1c3c58391002e0054196861f01da17b4000823f03322d0c2d68bc303621c9c37a81e101fa0b8c33985fb0c1d08fe5e3878b056d013e1c8804e837703545e180b3978a02a41b08bcd047d013e326863d0c9e2f1c35e8c570376005c00a832d0bda275c00089f307d22d745df8bc50672266c3bb8041056e282424b83b9015202cc02783f9178502ce5e2844103c21d041b381710166100c0f841bb96aa1af44eb80010c9a18f43278bc714ca06ec54883e912c20adc5df8aed01960ce40488b4f10d22d745e48bc5088202a446c8bc29523275c5484be9872612fa5c8c70b172116865e1860b00b2168249cc33d11ca239c49c8bc097cf1a2c44f4be580ea019c277406980f201a4277417982f212da5f1c07b02f201ca3e7c515178637c46fc87ce97c338cc42a8e4f0f71224e4b4889297bf007c00c809f06b613ba5eecbbf0eda29a41a34bdb950225cc4a789aa80e701ec03984b688b713f404f813501810c363fe814903c1093e50b85151bf22c2471a830d08b6093a19bc337178122761d4889c97b33f9c406c51310192cbe12888d08e53213c2d842bf919a2efa15ecbc503020b2c15f82bd04961ca23fbc1350fed21de72088768cb72cbc5e0419b8336196a5e9c7710b612f462768951164a2b2239cc9490e7124f65e580310b69) (ReplayFast.packedGroup 6 0x13e0bc892106b5003607a8bc70d7a01cc3c5800d0bda013c326863d0c9e1a943588089011e01240ed80390a4210542a9849901ba03ac32889e3056d03760918bc501ba049207ac5df00e600342f6804f0c7a193c35e86a50d6203d41c980891876023c02481db0072105c08985ed0072023c0488095024629c45e3885d0f162f0c02986f503ea23b454987590bca233c40e8903081a063c197843b16f21022089cbc501ba049207ac3950bbe2f1c35e80730bda001432686310c9e1a9435882a1022603d4200837302f22f8c08b811502a2006c1718bc3080a04820a8cbc701ba2f1442e878b115e01940fa802715261d6440b8807103e240c01882b70efe2aaa089c113178e00fc3278631000a0a842ef86bd00e6193435286b106e605e45f1839303c20b8c5e181210bf6083a092cbc5178602a446c4123978e21740478091012a1e2c15b89ed13de16b41b38bc281bb0b2c06e41219786078437a80b5042d044e00685ed0a41037616682f308ba11940f04073977e01cc00286310c9e012404581dc80e72efc0278073177e095c5e140738e16076a023c08f17c60a82012c55306b605e425e808f02f900364b480050d7a2f1c006811d177e1934318863d0c9e02440128047000a1af45e3811d177e024419c80cb0c9e18c44488a10808f05445768047012205441c340478ca214c45ef8bc502262d7407383ee804b193c31880050d7a2f1c006811d177e0ce404888910546193452981d5127601ec0dd400d801a0e5435e89e3009e193431e8bc700e61e2c5378a550ae2009427c83a1094e14c406e8bc503ca00c45428a7f0246102a012c63d0d7a275c32689e3001a0e540398a6f178e1e2c52a857117be01244f78b4313da16b4002804f0c62193c3528025067a0ce4608875504da2f0c0d886f5008e2f0c37a81b106660a0425b837d09ca0682023c2a1012a022431481db0e4a014c2858606804b18f435e864d13c600341ca807314de2f1c3c58a550ae22f7c4f78b4313da16b4002804f0c62193c0d280890ea2049431e864d13c62f7c024804f0112076c3a889ef178e1e2c5a189ed0b5a1a943588025008e04841118bc2824307d42f385bf0c222f0c285835302422a3a092c1e102e20a945e180b5017e049424441a58d7a275c4f1800d072a01cc4f78bc70f162d0c4f6863d0c9a29bc52a857117be0014318864f0d4a1ac44488881096e078411d81a503622f0a0d2cbc70f1616b420741a1938e085a092c5b9042d01ce4eb80050c9a18c43278bbf067202441518a67112201cc0dd400d93c6275c59c8005009e1934318863d0c9e003435e89e316862cfc326863d0c9e2f1c35286b10f160f042b88bdf03420e840928bc3020606c430287890dea09b41a98361115e085c312818f11e6152c31f80ab039e2a3c10383a6824b278c5ef8bc70f162ce45a189ef13da2abc49b85ef02e604945e141a18d7a2f1c1e08a7f150a15c44f7878b168627b42d689e316722cfc027864d0c7a1a940918aaf126e10242f78173031e068401881e501ba2f0c27781b10f4a1bf41be8216801b2efc19c809100ea1c2c0ee889108321d440ed80930bde2c6401a800d1422101c5334125874216b45e381b10dea07e45618102824727bc5e3878b168627b45a282510c45040e5e181b10c0a0e84272808481db2d940f04075867223fa002c5ed0c9e2f1c0028bc30f162efc065804f0c9a18c431e80ed0fee040c3c58bbf019601fc3c889d704ae076c0f48a2b0a3a01d2081c4fd011a154425c40ed978e00143c58bbf009e01240768bc7000a1e2c5df8bc30bba1f9a076c70b03b502165e186f503c2060c10b4029831a0d84163400d977e225c0d24005800a03b45e388510c9a18c431e864f0d7a2f0c0d886050f1202145e181b1000a03b4027864d0c6218f43278bc70d7a239c5df800d11ce2efc19e8bc30c0a04d40d689d7056e154c020848f0206024c5f281890246049449a400d809200341d0838b03b61bd401488c4810b189413684e709ca0afc2a9835917860014327804f0c9a095c0428bc302da0f6a042c09303b602142464359977e0dcc1d080fd03c2023c25c42bf978e0adc4f689ef165d06b647381ad177d02ce02d89aa815b1f8c4364005978e214402780ed000a07943c98975015a2efc4088ac0815b037432686310c7a193c35e800d0166076c27780490ae2023452a80e90aa612e2002cbc3178e2144027863d0c9e00145df800d04ae076c5ab81e9006203545a780ad0af9069619486e08237077c018865c800b1af45e383730c9e18f400280ed1786214447383c304da0afc560811b03620e5432686310d4a1ac42f6839316ae069411585cf07f106961e1826d055605e42188031034a023c1ac87f888632f1c3c5865d01aa16b45e6808f06f1101e073865087c71c9c3f087a486b31bd41ac43798e4e07821b9c9d707d10afe473878b036221444f787970ec202ac2f6839316ae0354160832702e61f8c378844e82372f0c0d8804f0c9e315c029811b03ce27bc0ed816d0df624745e2411b9786014c002811b178e214456082bf13da094215fc3950cba094208dc04f01da0374326863d0c9e2efc00680b303b613bc024811b024602342a8882a81db03b45e342b5977e087c37a8329011a20aa076c9e310a22ddc07641bb8652013c02481e10126)) (q (ReplayFast.packedGroup 6 0x1da417747d1809a28c208ec03102391ede1d38a6314a90e1e5e18223070d1c8639085f885d300fc3db42e592fa090a171c2e905ca0ba417181d085cb074417281e08e571cac5e346938d261b2a3e6c5ed079e28ba213cbc71012109a162c08d0589068e0d1860c813727b44f78bc709b2026a3cbcbc5030e20d23adc3950e5a2aa23acc73315191cde50b8a9c839307245e085ed00721c9c39b835b0e832f042f6821f03e91cf67eb86d317b1106e1c9841a8e6f1cdc227827104de05e239bc27504ee05e2119cfd704651cc64eb8736899313245e0431d846e0c721e8c68707a106f60de83dd0fb91cbe5e1821917e6086a392c97b16011c7e0ef894714411b86125885106891ade59289428c1f101c0c181e08bdf2f040d88b728b4b1c640a843a18d0e11bc1d0454588de16d2283cb570a890fb61f687e687f324b40fc43df89422ce432243138bda0cb431e41d18bf618245ea40eb81d6183a006c00d03b607441944301978a02a414042b38bda01042b441d1978606bc1b080530b3107364aa8b02838b2c9418941a793c62a044ba86e114ba07140d341c7964a2be20e2c811178d070e23582f2834f1b8435b8975178e1bdc1ef814b026603642a9894f15022c9458185ef0782016c3988bc30e3e2c9458181d10bde0f7c54089e30362069c0d88bc70c16070c0d8838106c20fe415941c3978a20b442e86bd0602152c5d38583136d069e3cf81c5038e069c5e389e3105a21741aa80d50d7a0c0413689010b4a2f5c0e68312834f2f141c0836105660c4c2cc81a70c42070c26d85070fe51c7e5e0897511dd1c4657282ba8a0f141c4e443c1935626d4121844d07811bde0a681330de32c9440545a5978618143f285a504fd1bbe5bb84e118f61752370c793178d1b7647083fb1ee91ade35b8bc68d9f09b41a946b7829a04cc25946af81422d1a182c97106091aae0c787ed178a259c5e140698d1602a41b084a7025201a40f046a1939e1a1c56246958f162a1444a4673976a2cca334cbcb0b061af4397421d86c2016410e4097812e0d6a2b1c6b70ac519563b082ee8c9f0114197464d8d161cd4323c0311795158e2b182f48c7f19e45cc463d83621f92252c6230c4a2f0c136805904fe12940d98bc08c730f3c514453b8aca14ea16cc2d91c06096c43e8ddd1bb6309470242b9808a0ae21bcc8e706f118c653b8bc488cb2b7c5e243e39172119217ec3e31781044e17e81128c2f2cbc5e345f18be22f1a308c15f0d5d181e4f187cc8bd3053438845e796ee2f221c0c3811785177e46a8bc2812f025c5e145bf95262f1a2dcc9cd0d4116de5cb8bca8b2b19a45e54107820e2efa2becac1178d152e1e785e88a4717b429143b187622f2a1dcc78b07710f1e5e583c70c8d15165e585d9192e16d21a9c353178d14b65a68bca840f11f4103407f818601fa22dc08d08b5142e1368bce89eb23445e342f193a60bc2276c08f02f1138648c8bca846b008c00f823489972f1424d82808993010437744659022094440782371179049e09385350a5a1d7a053c0a708ca185a25fc39309f221ca25dc9ef0f2d049e5e385370a4e0f3425d83d70a5a25fc09389cf0d162c944f488a5167a204401884a30b6e2a7c32e412797860d84054812700b622dc12f8b2517b601a4253807303c112ee293853709762b3c5e144bb87a6126a12fc36104bd07be59281ee89672c945c644a380622eda24cc4f910e6039c278448f949a0b1a246c68f0cfe24b2232c4a309dd097e054825e88bb1d6c5e9444f8dee2f02218cb570e7910665de8bca881f2f1c4048b9283ef2bc424d81f688172ecc5e544078432012c502438d871a27ca202cbcb15e21e3a106cfe520360832200c5eb0d9d0fe60c7893484673efc11941a98596087c0d442339f8608ca1bcc8ed148e0de21edc85116ae17621e0c045082d03ee1c9888f01f621ca119cfcf087208ca1c5c39109690e1e02883568707159c02c88ac84171aac105437d8bda14821bdc66f08ee12d2036c07b00da0b1a1b3cb251245012e10c804b04fd0d665928b3c86a716bc63c830086972e9c1a3cc1904250c2e4738627068e1c7c3b4872c85e7023c162c4fd09710afe0c7827e854f092c42e8851054e2f12152cb0f00822f02151c0cb0f16204a032c2ff00ca12f2140c2c51789026e5e3885101362e4a127cbcb13c620b211dc91303b5081e043865483ef22845e241d5979612ec2598473094207545e282bb0d2a2d320eacbcb16f20c2a0e7c56d025100f62a8803d13f906ee04782a0835b279446641a5964a25cc49141a1894219bc2ec417d83ee0cbc31380950aa612d205fc5710aca2952024c049053a02fc05a880282a324a41bf412596f61f44249412392a2253c27641179796212c5bc834a822b1b742704113849e2b6a07ac571150213ba06eca81070502e6428837a80e70b2c5d2404f86c225e2024c0b10172200a002c00517822f1c5ce400d8126076c0298230800b003402480730d7a2f1c3c5800d12fe176c2e585df0bda001432686310c9e0a840bc8be309f22f0c09084e50bca1c9a024c089011e0124196400d978e1af40398373009e18c400680f5178e1af4039878b0c9a12d42a982b7178e1e2c4f689ef16860944311404f8c9e18c4002800d0bbe2f1c35e80730bda193435286b111da291c0278bc706e5) (ReplayFast.packedGroup 6 0x180c50b89ff0f9e11b21cdc2c7073620245e3439b87363bd41638b1112d22c0c59242c79be20b6412e878d1cd627fc0f98737058d04764b4811c944b159459449cb8d52272a50ec1f313fd272e51289fe88db11b40f9439b873637c416c49c78aa20e4c44442c79c72271a145c1870df60a2c16349c79c6a155a1cdce6b07361e3450b87ce933b160c31e4923978a3904210899c90ef2f1471f857713391ee609a808d021d1e5e12d878d801638e4354446d9c7239343dc43a388da0e8a356c329021d18de4328a1c8c0738fc5e2800b0d5a1aa42bb8e2b1c6d10462088ef4866b0cf40d583348abf06ac0c3821a86a32c94402407586a201d223cca6f0f1620b21ffc8e5144d028e23c80a2825f15c4097434b978609b40c7834a877f1e4424b891b06fd0dde048866f03b90d9654c87de83bb09540ee4075970621da01dc075067205c40f0832900750d66341892c85eb0d9434186b305e9005608a8015092e19c41518bc082931ff40a4855f09bd0456592815302aa246c08a892305462f0208ac1150f162efa08ac1151786095c2a8846f0e1602444348af1018e076c068896702d60d6a131c60905e904565ae8015802a2f0a019c543138d00560198115002a2f143cb878b177e081c12b81da802b2f1400a8011090a0dda08ac249178900ce5e18b25178a1a2c019879112e61bc44a482490f1900ce019878b177d00ce1518bc100662f0a067c115077d00ce3858b790066273c44c84970002076c12b81a480fb1204573403380fa0ffc01981730bde2f0a03ec80f06b100ce5bc8bc50152032c0198263090e01f2019cb79178a2f0c1ff8bc103620d8400281e901522cfc5a08b35154a180c0c78ab70bda0cb4020883500662aa42f183370c6e0e5430485fb019e0d0c4e54aa59786095c22943ff96822cd41ff87d9156e2c3c556461d88d612fa1a3cbc30c2a0634465836100b20d1a0b5c16b02f6163c30e45f9808601042fc4a7794ee2f2a218cb570862078c64085f28327064c4d548a391462a32357c2cd09fa1aba550c96113da1ce21bbc00508a619bc1bb40818522020254acbc3125a06c410b49cd8cde19da485c9cd154119de51080050b0619922acca8d152a1ccc33b43438ab20d0c4854a9d94ca2bc2549c5510715232e5e180590c2a232a548cbc7101222a22a0c92903bd082e33a833b0a82082a547c3d70d7a178a3becbc304361df410c43af80b20eba505c1b10046007c00d86050109236e2c78aa491532f1c3c588da84832efc3c58240908336046bf87fd1082282a096c56502590b4645482d117891c1e237870684ff0d1c13f4a778b060f1a39ec4b10e7929c67eb8bd884673f3c368823294cf25cc4f44a658aa221a252bc137007700ec0874997826a265a526c0410bda151c1eb85689497024c0874a49803a2fa2512cbe103e51d265df878b0e9128862558c5706e122160a6813311090d1638083448bb725fc09385da940715c422c48d3894219bc5c4428186b62f142c089cf050101de00c802100ed13b61ad84ed03c1183e51a8b028583183c34588d280d72f14050806b0581234e237858088ff183c5e14281978a11fc5128c0112a20e745d582809057234c5e0419d833a1cb23a3c94d144114762b8851d0f6620aa381c47d0e051afe2c587468d771aec35f87331e2d274e3438a02923f35bc08f891f153a274a18aca1706291846473876d16ce184207fc0ff0461291e125862494871a9c3598bd492a712044a94a318f162562465cbc3031a232a514c023003a2922497c92f15aa211a508c95111ed282621d830a8cb31ff40a4865909bd28166fc8b0893e71d841b749d3849239ac56e49cb841e0fba4e4c46f11b1271e093874c936f2d5c42b4643939e190c4ab48d58046007446a493f89022daa3a4c749177d01ee28d807a924b24fc4928a20933b393473142538292094a3acc82d14ae279448d457f92fe28ba209cb0d082501ee3ac857e80d701ac03d84ee93372d54521497988a6152a4bac9ef169d25c62298b5a92cf11bc3378178926f0e443bb493582f6086a490ca69122b1db43d7491390ba17621ddc3bb17ae2d445a7431f863e110a1e4c1e107260f22487c72d11ed241e5928973160123fe4b4880487132c3c1c448f3945e16021dbcb0f076d237e4b48b4a91b30d6c0f08be502f123561ad839315d11d2e25f86628e0f1a1c3a543d187a22f2a19ac33510c10e8e1d1870690af273c34585d88c1f060410f872e88270a944aa841280972f140c6804b10ae2e54035860e91a700fc111860c91a3016c592836915f11e9e1288b0f0fc628ec57f87a7155a246c5598a19120d1bbe3778bca85df239c17748c592aa17b457f48c191da2302390c7211781064e0c989b29183202452548bd907609445b648b78fd62b5c5634413882621b21e3cbcb0d120f1a3a2c675121516960c387448867077c21985a4911f25545878482910b09443f2444592aa2c3c393441b888a106a436c955054a1052434c0910cde0e2a425cb0b11e629c45a985f689532f2c43384a8908f2abc6388aaa905b295464a8a5290171c644664507901e211a161c2bb058601ac37a4065843e019215fc2bf120d0d762838bca85970b2c1ae47e788aa071a3f2cb25167919262b086488c5b273c316471b92e6071a143c2870e351f861ad817885df))))) (q (q (q (ReplayFast.packedGroup 6 0x3de24f88e7036217b402d826d1006063c33780f706ae17ec3048b25081a04642e5805f0eee0d6c0df815a8233127c27d826d00b62c94401818f081a057c136805b037e03c41a1811882bf2f140af8b5a855306d43c589030cae06fc3bf89951342180c52a41bf836a1e2c473890310f206fc56581910efe189a14bc8b904a22c0454b837e847709241da40f784da016c04a836f01e203dc11840578afa05d4407829700b615f40ba8057101206cc3c588e7097e19bc17986f5119e08ec04d4297979600c448b423b85260a5c430409b84da06cc25f866f05e61bd42068b251012239c4b3838b0476079c04d895514cd08ee0c7880f101206cc3c5826d03be22e43928523088a07d404d8673054a24044818a3514c6029405f86270f7e04a204dc72703ea0d6c01c817b03b5015e2be81b30f1609b402d85ed00ae08ec62b84bf0cde100417986f506ae18242fd815f072a09f4154820f0972022404d42a983661e2c473800705fa207c31a8aa7015a211c43783b3178a240c3bf843b0f5d09f625f82f30dea06cc2018431052612e20afc5ed11021c0c04dc2970526057c229405783662f2c48b8b5701360f6c08b8bc50b3212fc576805704fa13b211dc05b04da15f43c585ed0366239c25f866f05e61bd440183570c1217ec11d83910802121c25c80950122022413d8297052618a417481fd004a00e40b581da847712fc33782f30dea17b43c588e710e6220438184b7012a09ec14b82930c520ba40fe8403004a0aa401c8871065a08ec5ab84c707ed121e0d9878b041e109c17e44018d4a1002218c6f50366205c20182fd0676083a0afc03903f9056e2cc8bc482af055c0ad815f08610a2e4ee87e083e325fc5928af8825b094445f88f481cf15c4627848706c2092455e80530646114c145409d81ce03e41e24079813a165c03c812c80af273c21e84ac805b07c4016805711862f0a0fdc9e302a507c600c8bc1003a07c437a8bc283e32f040fd81f1183a28cc4aa84d492432f147208421157d04f609e8920922b15e44dd48279c921ffe2108a0c8e7b0c64184873c8f2b10541ca837e896f02443ff43ef897a0fbc25b8bbf012a154c47386288e7300542da4677964a2f6a32ac571150202a4253452791ce1952278c97f0ae2149c52844eb90ee38ac5f044dd9dfa282a248c8e71229035e0ef8719129a035a1e2c4eb189e13c21bdc1df04a225aa004cb2316fa00220e4c3150cbe124c7848a8b10820b7a0aac0a509b9054e537873682373bfc28d4115831e209a06cc001178603640aa814d00621c343bc8115178a072429f83d712de054c08d80050e060dec0488bbf178e00541aa80d515362d445a988af09222c841e285830c0a2ee45488bc089232aec53183ba839321745e3411581b2001434587950b1e2b1a06ccbc702aa0534018801512de29442b881c91786054c06c82b70aa6046c1ca87390e1a11bc29884f709f600141b0868b04c602a45ad82490e0601cc229811506b6014c02f88c3028a12420e4c14d02a6055408d8031178a07245e380d515362c941e241c98cde2f145e1814d02a6055408d896f006200045e3801501aa0adc4fd868708de19dc592870f0392273208ac58f029a0554018870d0ef20f5c1968bc7022a0adc2a98702940f14fc5dd447188e2281a066c6bd14a102f606680bc873f185402c8567073d072e0e58bc295db2f040d885ed0e4d2a3e2f68a8e91932e1439986c2859b232443388650fcd06ee16681ba95d33de47b28a1f9376287c399c7331e2520a63c287ca89df1a2c24084ee8c6b1f8c5b18b17154d18ce31a8ba70c651c865e08b190e4110fe5df8543087d1e265e280a90f12309c41449e784fe2f0228bc51713ce37c418a427f84fe2f0a572ca9705e92b862508b5709552b7e4e7868915992b7621089ca89c30e142704adb86821b5a461c36111852b3e111821f0c912b1e09380010a7e2eea561cb5513ae0352560cbc50e022e8a454c8a9178d2736237868715e2273255bcbcb0d0e0fda42ac99f10a92ace344824913992aae18a865e955308dc1f448a989b222a2552c6bd01d12a662b88a8113a50ab602c82ac83072f0c10c8357030601341ad4a3d950227945114a318d7a00ca4e5ce3f0cbd167e2b885650b3d047e08f89e71be22ad2351c6a3139528764b2899f0d5221dc50e4a2792ca267c354885514390b061608bc2801b00345e14a1f9e5e287a510cf2f14791b0e79786c290a73cb451e46bb90a61aea50bc8531e310f861f086ba94170f8478c4a019cc228024ffce6115b50b6616c8e3880170b64005425b84b638da4cfc25b1c71259612d800a8a2f285c28b4515942e145208fc11f0a2d0c2e1858bbe8103169c0404925924a077a45ec8451179012e0258bc2927f072c2de433591da0cd21a2c34517951c7e345893e85eb28ac38f41c18ade0bd20b5c1c102d500de4eb8036875f0ebc5e148db836e236a4afcb2515fd246648c8bca80ef007c03b48d594622f1a019c46b006521b6586886c85970b2c5e243db87b62f2a177c2ef177d1cc63c5889286632d8c1984401867610022f4c7311795052e0a585e887ff0ffc5e340a381b6028a40cca0b17851f3e5108bca8f1b0e7446a45a5848a169239cc95f0e7105464b289e102a11cde4b088188c071af44cf446d9cd637c416c8bc51c7e) (q (ReplayFast.packedGroup 6 0x88c4e94153942e287a0a2ce6b0ffd050e10f8934827b15c42b287b28027004c5e08b9c81e703cc5e04119910e220c5624103910e220c38f8ac481ff3bf44868a1715d103d638c815281e71f8c3904057978a02a43458bae8027015c4b48012813b1a1c081401380260d7c02b809d0f5902ee59288a4813b004c534878b017e019c02b876d04da239c02d80f70bda03d44ef887b0c061af41eb84530ba208bc2f180bb0b7215f440786e9046e24cc09680ff0156027407940f58f16206c0a789d504a215f2079c6f503e9015e02b801308de28e204dca890f9d015e4b988e700261db402d826d00ae03cc3a481610f1629a40a182d70e760b8415c88ee80af004c4b98a3902321e2c0098a69028609b402d80bf00ae026c1ec83d310f614dc0ed823103d204f40b0814505ae08dc39d8a5d05c2269415c881d15f9026e009814f14e62754128857c80af004c534878b017e239c02d809b00ae188c29c81750a16203c11b812d14ba24ac31589a080af1e2c53481430eda239c3a6857d0eca1d240ba80568137004c534878b023202fc04d88e70eda09b402d814f14e620b44ea825115f6255407a8bc5164a2e1a0a2c161104a015a09eca690f16239c09e8240828706440c28490823325cc0098a690eda1e2c473835f0286180c3a481950eca04620a1c01314d21e2c529814f13aa09442be411982c2015a07fc26d013e11642b9814317b903de02080450e9103d62cc806908ae230a009c01308de11cc48b402b815200aa009c0130a7e25cc07a80130a9e152407b86fd0442089410f82230aa61e2c02d882d14aa15c40eb814501fe2f2c31f806905562f14592890114fe23dc5808b0b077903fe3c58a550232269207ac78b0026154c07b85490a9e03d44b98221044a2f2c31f821f044609b452a857101fe1ac462b89dd0fc209ec1b840ff844208945e5863f043e088c13189dd0fc209ec25540f592e603d45e280fe828b087c111867d0d9503fe00985530f16294c52a854f1876152407b86fd0442087c11189a51342051430281d116f203fc0b083ef0cce0f6a0a2c78b0aa629544d089a5017e20b402d834b16ae1a4c5bc8ac481ff2de453e803081eb03d42e7878b0026154c07b86fd0a92153c24680ff02ee03d4002826d1832016c48b803115ee0afa07fc82d14aa15c428040f581ee004c2a4854f091a016c112821f0aa61e2c4b9826d14aa15c413180f481ef03dc0a28b2511fd03ce07980fe82b706445c541458026154429f80f700b609b40d8840d164a200c0c785530f161a5444a83311342282456440f78026154c136805b0a7e1544033840d04362c940c7814500b609b407b80670b9e0d5a0a2c78b11ce1a340ae8a6703ae268453f8b0b159210ec56b88f90c4e1da45434117931a264452a40f79be21f2400985151bf22c2477a826d00b6045c136805b0362200c1ab840d031e03da08bc09b081a086c592818f0712377418a8ae3071210e47e78fef0aa2356429f8f810aa63d143c589730d1a05745338d6f105a04640eb8991134229fc4d48b0b1cd640747908ac91e122b5c1de84df1f7e06d472b823881ef004c29f85530f161a34592878b0026154c29f854f036218242fd80f7022e2f144818901056e2f2c47389a114fe1a842e48a3507be17dc1de8ac8822f2f2c136805b0b321a2c4b980f481ef004c2a7853f0aa61e2c5ab80f7022e2f143c5826d00b616644db897301e903de15b80f7132a1fe207aca55015215cc07a835b028a083a08cca5315f222940ba803081ef295452989a10ff1035e41d80d681072f2c34385830c89019e0d9857c8027004c59280830cde019c37e821f044612f41c984ec81072f2c48b89ed13de1532009c013179619bc03380830726088c10f84ec81e3027c0a0855d025102b619685e28107019c37e88728027019c37e8013030a05845ab80830b6a00c43ed8873072610dc3ad40838026058403386fd16ae061402d8083015a2c9407b8395072617cc37a81eb0e5a078c3ad883f155e16cc3ed8621131203c43f940f78dfa21ca078c2e1057102b64128873072a02b2041c0051832087c111826d106618141b48583178a0c4c30383a1010a274c041855d0ade0a2a033c013008a019c04d8b250712299c4aa81f4813728cc2be4067836217b400980450afa20740fa40578a1a0ae2009c57d00262f2c48b89ed13de0942009c0570cde004a02bc66f04da016c07b81b30436063c592840d01e2202402b809b00ce04644aa8a66823304641ad803f03e9019e25e839302b602543c588e703d60b14033832f037e06445e2872d0d16284c5e8415b82b62554533415b82321c9c0f0409b80b609b407b81b301e205d404d821a823309b402d821b031e2c94206859901622f1432d81be81ef03c45928b1e81e303c433780138dfa015c0da878b11ce12e425e8013012a0e4c314832f0dea298c0c8819f02861f043e1857d0a2205d416b40f18afa0464473878b036217b402d826d1006063c337805701ee12f41c98395042a0d5c2fd8609164a10340da827d01e221e41548aca81e32f140ad868b000a03c43e7415b8bda06c41368bc50d1603c45708aa7052619cc40f882a823319bc2be81b104da016c1ab85fb0c1212d425c80f909fa17b4200848681e302540c78701056206f409180f1158a2b2431481d30efd) (ReplayFast.packedGroup 6 0x11ac009856108fe0b042c089cf07b501460098357069e0d5c00982bd164a23fc028416f857a21440b7857c869f177c592858715f216142bf416f857a21441ab836100ce004c4078811023a00c43268051122e038e4078811006211fc3c58851058205bc2b880ab0f6612ec45c4051901e2044018891710a20d84111806700a2086c0c385df164a203c40880310f16038c517852312e50af60098357171e2efa071c42d06d613c450d4013834a21445e080e300ce25cc00941658152165c15e835a80272c945ab885106ae215c071801301520d74091816517822c94291872682cb0d6c0548b5710a2215c473878b02ca0af2071cbc101c606cc38d40e392e62f045df80e306ae21445ab885706ba2f04592852300822b9c10f81f481c71bdc59288a513d215444288b5706ba0d5c42b834f02ca24f439c83610152186c1038a510ae219544a5800d01c2038c4364123824628da1a6c34d135e15c457943718936123a1b7c97314bd0da6054869115820ea44a9435f80b21854273815c83071bf4312862304da06cc0c1435d88e615121abcbc502c90d3e38d8885101e00c20b2c507110a05921a5c5ff041d0d0e3db88428663298c55d432f9dfe3c4c451432584d60c6218ec55512890c5e23585650d95068e5e080410345004e42882bf0026239c1e142d19cae0b4472a43138046008450742ff8032006c50742fd9376155411c42ef979621441ae42e997962de41ed42e19742145a16ec25506422a7216bc4ff02f10b0e7a283fb062d0afe2ad8b9d17810ae6536833085531dc43ae872882df11bc1ad816e84ff160c189402f835e00ba115c8e91616108a110c7eb0fbd074e45c89048397095c4bc415b8c0a160c0ad419f964a237a0c8c70d164a141c46f8133063905f65928a7a82eb2f144228773113618ca0adc1b1151d040638c88cc80f7124c03d40f38062294a06fc2b102b60ac415c80df08de001c343878b11ce016c0c6800901e6214442786e103a629dc58d891b0b22168c335866714762f040be879d04fe10941b18223045624b427989f502020f220adcbc510e903ce47382b10f16189206fc78b01be239c5e288450562189206fc0df08ee001c34480f310a21c12079c78b0562239c31240df81be11bc003805b031a051c079824b109a213c53b8b1b06c2246c51d89e681e7051c003818d0f160ac4473805b001223041b08b1b04fe2f0206fcbc5056222f44f088cc81431c544b940078f16001c5e5885111ce0ac446e8175101e2f2c0188916800f1e2c0038bc5108a0ac44738624800f072c00386bd11ce11bc158805b0142036c06f84530f021892003c00711ce072c079846f06c202a40038a6f00b6067c14587310ae2280c0c8815a8397001c3d640a18aca0282079c1cb036203ca0fdc0450c4d074e00483e6839f15647a6417d83660d4a02ac20700a9029e4ef845281430d843de40659c8208845e2403f8f3607ea004c24b0c49001e003878b056220da003c1d310122f040d98973164a148c0e78bcb0f1611bc15882b902ea2f1401f88e700b614fc15f8a470d7a14e429485350d4e1acc3ee8625109e2864483800112921c3405086bd120e2c2c386894912e61dec35986a70a6a14fc4048bc103662c94291878b08de2a0438c8009052e29743bc8acd14c61074520841516de01145eb8007014e10a441084250cce0192053c79f08c6119c521866705fe05f43d886c881431a2c16182d7148a28fc4d984af05520e4c16e862f014e12740ed84ef0df6028437542dd978a2f2c3458bcd13910aa65e2868b0a7e1074520845f08c6119c2608667014e1c2415442d79292197454b8ac9031e20d2161c68b145e0b04567834f084a10d430086ec857f073c5e5846f0ebe2f120e9c2b111ce1e2c2d741cf90a20ac447383c2807f239c158803f179621443c588dd02ea2f2c15c8031122d00fe158803f178a23520b2c03116ae035201fc03f02ca214411d41658f160ac44738624828f214416e411782ca078201fc2b10572073c592803f0b760fa201fc2b10f1611bc7f78f811dea3f3c4738f45028e3d641fd803f1e1239ac41b862506a62f14125885110121a2c80e8ddd04ba0b1c43e885503e60f844b683e50d8a3efc21c88c70da220347f38fd7096224347bc8f6513763c7c7908469022e154c1b0874a839f2f2c4288b6d02ea00c448b403f828e1e2c158805b106e0d4c5e2880917820d844b9878b007d051e592827a80c73f3c7df8439028e12c4368901d14e100fe345846f11ce02a42b68be70856073c37e88370c4a0d4c12581b3179a0b041ab8063164a00fc21681d2857321344078b6c8563004c42281b510a22f1412583b4836b004c45f884f109a11540da42a9978a076c5a481870586086a0b0c161061507ee26981e2837f2a3451041b98f1607ea0b0c1b9037d056e586892f11ce056c31382ef0a4e0c2c0b081e3108e1ad42a042938196188a145c96908f107c61eb81f084fb1bd42d3838284f723340d689e10a99098e29f83cd11f509065b4891484733bf40a94231974e2b12117c9e104a108865718826842b2b8c59841d78f1e09ec1c541d38a4614820dfcad115a610ec2bd8330837b203c17883250a1106d65928af8833f2f043f1836c832302a42cc87d100d1061626f8b7a82ef1e2c311415f836606c40e3415d881a))) (q (ReplayFast.packedGroup 6 0x4e0068bc10362182c5df88e7064a004c42883c30afa09b4408838700622d5c48e8b4f178a273c23f864901c5004e80e8111177e0c946ac85151be237e4170899f17821f246ee831515c6155c4b286a91cd607cc187800d0362182c3c588e71eb215dc42284f5106e12946b78af510222bdc136818f00b215b41d784e508de08441d580691c7e205435d8fbf087205741ad811900262dec3308eff142e2324362807b0ada016435e89df10f625e203dcf810b82231c7a281531eca3de448684b10466238413585b300f63bd444988d300c613b208cc56d00b209b445686f5073a13cc4e78acb15b21e32088c00d04762f1207fc97b12fa03fa081c1db08a605a40b340ff95ee28642be4063973e2b643c640138ada35fc3fe81110dea0e741e2400d8a5e004c5e58063001a03fc4b48b25100903fe5e0846f0ada14c437e868b17ce0d8402c8b2512e610bc21a85230426060447940799eb21b8c03c8f6480fb3d641fd86c480f3214c3998a2080e736043dd8d7e80cf06ac0a1406380c6377443e8d6f023e267c43b8e6b03e628745e087c9178a01cc6f88ab515c6205435d80791e8a0f947ac83fb0d8a004c5e5846f11ce2c9400686db0ada38fc80e8fef079a14fc3c5883709ea09b40d9835f1f9e1eb421c85b31dea3bf411c8f651ef23efc18486d1101a3f9c7eb84b1063209ac4b98a8d0a46146c5178b070cde01ac2768d5903da0612031cddd10fa35bc08f899f10ee39ac0f98a1d17821f245e2884500e637c455a8ae3102a1aec03c8f4507ca3d641fd86c5001a15b40098bcb1f020c942be806711aa2044136835f1fde3efc3d688c71dea03fc031407980262f2c5e2812d00e7156c5e0402d92e60af2006c52f00e600b41fd8f450f5a3bd421c8013179600342408fbf1bba21f45e08e6b02de1a2c784901d1fde3d646b7812706c202a42b28177023e3564253830d1f9e289c42a8efd03e63c4c0c183e112da0144361826b1eca1b1c12e4073964a04e4009800d178205bc4ef8845179623540bf8102805b2d9c09c876d11ce004c5e5800d178205bc03e802d13be05940098bcb02de1a2c24085650152129c5b58361164a239c42281190a0e17c4527800104be01e4380807303c105960b780131796159434580a906c2239c3c58bdd0fa205920c1cf091e262a3417f867282ff02a45e5868b0902159444e87010052165c37e84fb09ee0634473878b00ce060c467859b0bfe01341a2831705a6290a016c18d09022f04345886306c202a42b289df108a22743808029064e05cc142802d06e105de4ef836882732efc0098bcb02de0034093cbc10f5a010459284810d1628941b080a912e62dac2b285970066016c29189af09f61acc353813908ce049c290407d978201040098bcb02de1a2c03e821f164a2f044b98b1f0a4606cc0fa41138b1605fa035c66f041100361638df112e63e047df8ddd10fa2f043e48e6b00262f2c0b7868b1e1240747f78f591ade0d84054811f133e2ad4571855703e62c943d680bb08723bd41f0896d022611bc0358f4507f60f9436288c706ae3e047df82c71cd6377443e8d6f023e267c5e087c91be22ad4571855703e61eb477a83e102de004c5e5868b022611bc4b980bb00d63d141f28f5907f61b144638b2502ee2c044aa8af903660d84784901d1fde003477e80511e263d947bc890d09621b5c470826b151a0bfc337827286af3f3c00386d10246203427e8fe71fae12c44868f791eca26ec0288a0f123e01ca089c55b178100366b780a906c22f045e5868b123e044c1fb86bf1ab21624103800c869f02a42b287d2861b02a434581139bba37c41b08bc10f9239ac48f811300e60c32192c84d101e15f2160c7270ce505de054868b09f20e84003812280d71e2c473897314d205dc07480bf0496211432a8361015201ac5e681e1009a1f445948bdc857b15f4407817682df05bc40487e484bb3de439e416f978a004c5e5816f09022f043e48e6b04ba0af46ee8d6f164a141c6f88ab50f5a3bd408f8ae3102a3bf41fd8f5910fa267c43b81f31e8a01447b28f79143a0f841f286c51f7e0c244698f091e2621147f7897300ce21d444285230e4e08241368d5904e6068c1928062857b2f1412e8013179604b63b688e717822c9442289730f16019c53480f70afa21d438685bb120e148c1cc872703ea240c52e812d043e29fc43f8a991469055606d815484bb156c5e041a39c7e2f14784832f151a21045bd416f92e623bc4b98b251782148c7358ddd10fa2f1412e899f10ee07cc0098bcb08de0fec2368df10f923e042bb8e3f1e1240747f78f590f5a2c7c0b789071dea06cc7a283e107ca1b140d188d51ade09b455a8ae3102a014477e8f651e263de4486831b11a611141048d5904e616cc56d88e104d62a3415e807a83472f045928b1f03662f140b789730a46004c5e5846f177e234c0d142bd90821982139cbcb08de2f0434383a109da139c241859d04e60fda104cbc103470ce40d141778afa29cc408823682df25cc5928bc10a4602ec422870d163e16ec5b3822b0ef6125c0d983e906de0adc1cc8a51177e2a141d38041077a1eac5b8820913f2099436640519e122da417e401380262f044288b5714760e243f18b0f12f62ab43d38ab112e9004e42882bd11ce004c0d98176802701441ab836102de) (q (ReplayFast.packedGroup 6 0xefa04bc04b00b20154305800d028e2f2c5e088e50fc60e940508bc5108a2e043eb8809161e065c0578bc111ca20245878bc5108a003414980c70b8a24fc1368096815f05d405787930f222cb449281e30ed609b43e340af91ca13d2050c00d028e2f2c1d28207018e232a02ac04b079e02bc0d880410bda01e4006804b015e01545e28507108a0284408871915ea2bdc5e28b8100b217b402081b1079e182c2a8879504a2125c3ba862514a218cc4d186568143012c0578055178a2114149804103620f3c2a8841b014216f415a826d075d01e6472833d0aa224e4046876680ab012c0068147179602bc05c86b10d4a0d8402c825700820f3c3058551021a106c1be807907221124223818700aa2eb4496808d0a320b5205cc0af001a051c5e5804b040e072a057cbc11739025e2a883cf160e2e045e087e30bf217f40cb84150a420e54225884702622b54396822d0f361dcc0cc8802809700340a38bcb15022e745e080410172025c4b9804b1702206459285dd0f3e0df426d8ad70441012e12b89730aa201040d8894f15022f14103807904c202bc5e28689031a0d844dc83810096016c44584c51361025e00681471796160c2f68a810c7a025c1a440b9973a2f040d8800d129e2a040a38bcb01b62e0405c897301ce2f0412b80410362253c1b0820700f2061c130877d002e040c11382890bba038c3cf40e7964a173c33b88b70d6e064c02d817503c5038e26d837c81b72e745e0800d028e2f2c5e282570c3601e205cc00d129e2a040a38bcb012e25cc59289aa809718141c88393018e012a050c00d170221142be8875014220ec57a82510c1601644a68230814b013410d40a1801a001c33b407b9e1235bc03d81c88137239c00683cd0c2a0e7c3c584a5031a2f1441d861500b2239c41b84f5094a09b40d9825103121034000827c80fb15444fe406b81de03aa01bc5fb041d00b640386fe80270d8c2b1400d973a2f040168851006e2d5c00681b100260d74020855100d62a2457684bf0e8213b2035c25716ba17a403e85e9000a005401980a0806f00b45e2803705d200541ff4037805a00340098bc516f22f040d885ed006e02e4239806b05d100de0168037178900b65ce8bcb001a2f040d8802d0026160c3438257178217b45e58b7309920c8c13c407d8c3601e202ac60b036201540c3821c805b00345e08bcb002600b45e2861b171e1a2c054820704ae01042f68551065a01e40ed841f12c226fc03e8b25069a025e06f82be80fb11bc1b0868b036225840548b250b9e025c4e04079840e1544196893703b500b65e5802d08de004c0068bc1036217b4035402d805a141c24b870c805b00340098bc10f9206c4422825701362f2c06d80fd014a3c247358ddd10fa35bc08f899f0fe2038c2ab81f316d20e6c35d839908723efc7c0901d1eb208ac4b98191005a2c946f880e91dea356c2b88a7f150a3bf41de88c91e2623dc03e8951131e231c7908a8d00f22434258823311c2174c5458b7b1c7e1a2c05480e709d1029600681cb0a0e079c06180a512360ab407486cf13460f8a07ecbcb01fa11bc009800d178206c42f6806a81fb1c3407e8507092d03f6009800d01fa095c77a8bc103621f2404d8efd002603f41cd8ef51cd6377443e8d6f023e267c5e087c90fe221145e580e30aae07cc1f081111e1225b44648f13073210e47df800d18ae036c7c081b1203a3d641158b25005a25cc6ad8aa51be229fc54283bd00fa23dc463898f1e422a3403c890d096208cc47085d315162dec71f80a901ce03fa04dcbc10bda2f2c04d84c9064504462838111092e1c32088cbcb04560034422839912e62a9453f8a85077a2e7a07ec01301fa003207fca890b6d026e6ee8d6f01c62f2c7358815123e1a2c04d40fd978206c42e1868100820992071c11f15c637c455a40db801a2f2c009856501921af42408bc107da1fbc1f585d7080902765d4878880272efc0098bcb10a215f448b89ef13da094204bc4e5012d01a60ef84d90dfd004e5ce8013177e01a45e2809d10a20d842be878b001a001406f80d910a22f14345846f178217b40d880ff164a094425d80ab024613e4160409d80d22f1411d800c80f72a2c16882db106101a60068bbf0f16239c03480d916ae03544f7861680d30fec7ac8d590a2a37c46fc82e1133e2f043e48ddd062a2b8c2ab89650d5239ac0f9830f00f63bd41f0809d1e8a0f943628fbf00263c244b6800d01c60bf47b28f7906123bf4789901d177e23541588d6f087206c407f8b2500d211bc00686bd07ae14fc4ef853b01b6114c46981d7080901a67c0890d096201a411988e104d608ec0d1406984da11bc343806901fa2ffc091409d801a2f0403d85ed03622efc3c588e70eda1c3407b809d178a04441b085db06e614fc2b482c082230034386809d178a08ec006409d977e239c3c5884509ea18445df8a6911ce1e2c3b6819516ce2f74192825115de2c4c0cd893103c501ee0068bc1002625845df8a6f0f1602fc0888bbf14de1e2c00688e709ea2354481807b013904465e2868b06c202a4034894b000e254415c8961177e29bc3c58b2503de02744d5830b150a10ea071ce6b0476205204ecaef108e2efc4738929130e27cc128407b82c22efa034c46f0ca60272009cb9d177e004c5e588510afa0c944088b571279) (ReplayFast.packedGroup 6 0x2cc125885680f337c40984055887a06a456c8ade807f058c43388650a121f9a004cbbf178e1e2c156803f1076141c00487e510220372004c00917862f1c156803f177e211441d8507123628ec5e0878b079a14fc2be89591022094415880d701ce0e5420e844d012e2c9201fcbc500122f0c5e38bbf0f160ab44738b2512e62a044a78907173a054c3d688850176073c4aa8bc11466202c1e68a2f160e0d1c02c856706c2001c2cc89b503c2113420e8417072a039c3b08a610c9d00265e18bc7055a2efc4738677164a25cc540894f120e221415880bb03261c6400488450346089c32e874f153e2a8c01f4009855a05945df8bc7110a25cc05d880b178619dc0038b9d1782277c0a98a330f162a040e782b1164a239c0ce8147178a01e41b08009031a1a240f68625137214d402a42b59c822f145e08ddd0f921412156cbc7001a2f0a039cd81177e35fc3da8073164a16cc4878ab90cb225444e787f484d73c2413582730aaa1f2a142cf090bea097a0fcc56d03f223620a1c2210a1e050a0cecb0d177e29bc4b48b37130226144de819d108d047e2b6889f085e23ca07fcfbf0872047c51680ff050a03bc17c427d8442082a03dcf090f9639045e28d5900f609720e7c53f0aa61d620a1c90d1ec20c6c475814280db046c0e7402997861a2c05485310caa13a44a888f7031a00a42d5806d080d04367df8439145a047c08641619ec205667848158821b0434142816084c309f47f2425f837e1554130425d84ba155412f429787f6099206dcbc71012036a149c0fb03c105765e18df10525050e58e86d501fe0be4077814302b90a4e3e48782810711bc041428f8a9e0cec3a241318a2a04c45e1415d9fd20572081cfe7020503f67f380fc85133f9c1fe42859fce057213ecfc30dbd09e677f8a1681ff3fbc07f410d9fde0432139cb850d8909ae36186c484cb1b0c36342618ab2288212fc5591e9d09765468f4e84a70cf4311424d851e05d20f6c1ed1795076646b837a834722f41264197832e2f1a09cc1a31795037e09c8bc2801f003c06f412d861e04b20c5c1f30d4604b20aac9df02aa076a06ec71900cf2a045158a5080ab25cc5e1800d150201e44ef86f9178a0d1c0c6836104962864000894701ba2c04230805500b625540c5806703b2042a117cbc7035a2334117857c837b20440de41df8a5e2f1a0c2c811101e2efc3c5825303be0bd400083950309094e0f3877513ca216c0ed80eb071509360068bc2814b02945e14033945600ca123c61d09d9072e0448247039509063c58bbe84771e2c4338636846706d40f042318ada01641e7831e845b2f045e1881904572bb40f042278fd62e0456b8b250fbd08765e18df10439033e7df8439019d088e2d585a90ca1081e1038bc684433d641fd87a8843b1f24555421b9eb20b0a0d4c1810351084e5e58b7716aa2744296420d8c260d2a105cf5907f60932104c96306a1081e0068bc283f30d6c57541ed8df20f1a0ebc6d90db906a60b881a883970a8425c8b9b0969071e56b8a58836b00645e280210e86305433140138c12004a0d1c86713d61752052c2230149066e1fa870283330ccc410419791da202427a4191836612520c4c46f09d9061638181da8223096c0884183867a23b40fc417f80b60b9203ace2b1ab20c5432f8075177d05de4ed8add140105661978f4c824b10ec2044075824a056403a41239f8a048a0bacf09063a0b7a0b7c9e3119901d6715849304a601d20b5cb0f05ed00be0178bc682d33f9c7e18fd3023e08320b3c5650fed05965e589e30ddd058608082f8826304c428b415d9fde144a0a9c973038d052e7f3851e82873efc3e241398c2a1e72098c801140904667e18118825b3c24360855507c104ae7ba8310824f0d04369412386823f6208fc4b10da504662588fd882232594354400b80161aa2086d01b0d09040e80d86988203406c34b40ffa03a1a1207ed01d0d3103be80e869681d702542d840558e5e0152073c74703bd038e2708bca80271a3c009409792de025a06fc011069d036e50a8bc6805b1e1c01640c7864a2f1a05cc23b179502ce3888bc4815f09540b540a18bd6082a04dc25511b501a61e583a2809f25dc0a5404b84820142019c86b00d100be02580c90142012c0578033001a0bbc01780b3001a00cc02580a10f16239c05788451702026c41d84f504a227844a68b25052e2b32017cbc5009e00ba050c0af00661eb40208b250166239c00682ef009619dc3c58973110a02840da852301761c6429a86250b9a1de450c402f86c2032402c85670256150c02083cd0f5a106c0178329036611fa059c0af0096032440940af978200cc587880912bd00ce0258033001a1af41774033815e00cc02540af978a012c30182e88143037c15f40979502251c4da408d84da0d4a025c00d011a012c145855a811b2f045ce4079978a0634195405584362c94059402f8082154420d802f00b20d8437a855f00aa104c57f8b2480ab081c458404b80962044407800d0202156c02a404b80961f9202ac04b17822024587895e809700340a38bcb0096015404b807900aa012c1a3809680f32f142838845036217b40208059079e182c00687cd0aa20e94086807908360e5405084f5094a189440c808515ee20440c4826d0652023438c80930a3a04aa050c7930e32)))) (q (q (ReplayFast.packedGroup 6 0x1bc2004c03f177e2a445e08bc3001206cc3f24009978e00c40048063079a01ea031c063006225fc5e38bc3177e1e2c3378009150201ec2378a67017622140e783d907a6111438c81f701aa091a031cbbf178e1e2c004803112fe29a409c81f11059002601f8bbf178e2a445e18063001203fa03cc66f01121f8439383f1033500c603c8bcb178e00c203ccbc701be02ac004c03f177e2a445e18bc1001206cc3f24009977e00fc5488bc100121e2c5e180590496007c01186f502e2218419d833304de1d5413682110c321804107896701ed002628a80091c56096c03c8be11cd607cc11a803f177e37c45488ddd062a043445a82491c7e197c24982790d461aec00f802317862f0437a81710cde3c241428b2512e611bc3f280f7006217d42918a331e8a0a5c0fa87a510c200e419d826f15e202141c5853f00f5037e0558bc701aa044c06f4139807e2efc17881d281bf00fc5df878b1786016400f802315222f0437a81710cde2c944b9890708de22143f280f700f602ec2918a330a7e277c0c180df030a05f40bd8a97119e216c17a4113978e02ac07fc515001238ac12d807917c239ac0f98235007e2efc3c58df11522377418a810d116a2f045e180d500b204e471f865f092609e435186bb02c6007c01186f502e21f943d680f7006228cc77a8f4501be08e40368fcf0442082c18d80fe81ab01e428a80091c56096c73586a317c207cc11a803f177e1e2c6f88a911bba0c5408686bb003e008c5e18bc10dea05c43378f09164a25cc483846f110a1f943d680f716d222942918a331dea3d140fa81830f4a21843e5805100720cec14b8031010a19dc54081cf00b606140bd8113119e05f442d8ae4810b14540048e2b04b601e45f081f3046a37c418a810d00a22f0c45a822101ae38fc32f849302b2082c18d80851f9e03fa018c907161625cc59288a50ef622145df878b007e2174018835501ca035409e8b51066104f65df884b077502165e18023003e006c042820d044503de5e08bbf164a25cc38687e50a4615345198763030603dc0fa41398492008c00d8361091606442cc40d78046006c12483610d1602a445540ab834a00fc5e380ab179622844f789ed04a21f92047c08f008e0e2c57840ab81ae04e40558bc3001200fc5e388d317822c944b9846f0fca1eb403d852313be14fc5178b07030a078412a804681af2f1c05580d6827300fc0558bc711a62f045df8b2512e611bc41e87ad00f6148c59b853f095e091a055cbc3178e018e2378bc10f92002401f88d3177e1e2c28a8e2b04b6377428b8be102222c944b988850fca1eb405d85231be228cc77a8727062a1ae410a817707c2047c26e816300c60d6c4838b0b12e602ec3f28885164a2efc3c5803f14d21c3411b80bf14ba094446b89d3150a29fc3b185b101ca02ac1de8a110789018e7a284ed004a0c4c1d083931f9e14ac7c080f314aa04e40318f0882730fec7ac87cb0096050a086c2150219035e5df803f05e20c140de80d6821b1ffc08640d7964a2e0457f8af912ee115406b81d8823f39ac0a2810d939627fa072cbc71202238c31240d78fda0d92052ca33088901ee5df8b2504f501564e78b79076100fe0d28bc7177e1e2c5e08bc5007e2f2c337807b17860d8459289731502054c533894f08de035c44280bb1466111402a880b039e091a01fcbc100f6278c5df816f178e00fc5e18bc513be028c1b0853f08d6027405484bf11fa063c05984cf0e462d2405284ca80f706940868009178601ec5e58bc101ca3e0448682211bba2f1421085151c56096c4918e4108de01e43cc89db06c209243a9868b0ede283c533820912aa3bd408f8f0912da06fc10e882880f706946ee8bc100122f1421085151c56096c4918e4100f21e644ed810d17862efc592897314ce08240af8ef5043a11143c2819d09ba2f1c09c8bbf12e62f1c44280bb006204f45e18b2514ce2f040af8445178a02741b0846b1cd601ec23f81470c92092c326407b9782377472080091c5608745e284210926082477a851504b6248c03c879913b61e1426e8df117861f24086807b050a09f209ccf81027224347a282fd044104360d2810d179600245e2846f0cde2f0c1b082490ea62f040dd8a0f0d16064c7c085151c56096c4918111084239046ee85170f32276c187809d1f9e0fec7ac8a670412255477a811f07c23c244b682730d3603fa086c1931f0214540048e2b04b6248c0888bc5084239046ee85170f32276c1878bc1178602747e78bbf164a25cc533820902be111477a821d07c21e1426e81630d3604340cecbc5015202741b082490d1611bc41a867308ca063c27c873f0279064e5e08bc3032603945e5419383262f0c0048bc517822f1c23585151c56096c4918111084239046ee85170f32276c187897314ce082444280bb02be111477a821d006206341f0878509ba058c18d822104723d145aa885f0815064e5e08bc308d602747e7897314ce057c222810d031b2f14124868b0c61058e7ac83fb04d615e41394139979608ec51c40e397962ddc09c8b2501762c0437b86f1070a038c54f837e828f1d4c14040e5978a0924345861b07ee254c072815480ab2f14124805481af2efc3c58bc504922f0c5928973173a11bc41e8b1f120e221405d8bc1146611142e0868b0c61025e5e281810596) (q (ReplayFast.packedGroup 6 0x245e081b115da00a4237866f00622f1c00680050d4a1ac462b85dd0b9e2c940258069009e18ec578805503f1013e2b6805900122f040d885ed01722f14237866f07ee011c2ca804f031e24244a88231088605c43d28820809700c45e18009178e00340148e6b0a2a38ac12d8ddd0a2e2f840f9800501722f141fd846f1e8a10e435e8f811eb23c240c58bb100ae247c5b482fd0f52243418d804b178600245768bc1005211bc3378819074213b2025cfcf00e61b440258f6111d62c7407e82f901de052c7f28fbf0f89015e01483fb1eb23d146ee85170a2a00240188bc717860034715825b1cd62f840c58bb11e1207cc00280b91c7e1e645e08bc508de10e435e8f8118ae2adc7e78073043a27fc5b482fd0f52243418d86d100963d844758b1d01fa0be4077814b1fca3efc3e2405580721d02025cddd178235640624029978e2e740148e3f001200c47358515178e2f0c0068e2b04b6377428b86a317c207cc5e087c9009606c43868df1062a043435d86bd177e0fa44ec8aed14d210e43c58f81000a3d642e780630d1a25cc5928251096635bc2b88a7f1606125427a8ef500ea2d145828b0b111e238c26e811b07f60e9c23d825f04ca1ea45b8890d063601545e087c91bba00246ac82df03921ff41188951134e0eb4566405584ba3d8447581271f7e046407e82f901de052c7f287c513a63f3a014c00917862f040d8824900622f0c0258009178e1c3435e8bbf07d227642378a690f16018c3468b2504a20d842b88a7f09ea2d14014404b801200c45e28005017100c60188bbf04922f14548804b08de2f0c0188c2b04b200245e08aed0bda06c402a845300721d043f0827504de113a02ac04b07f63d647a28031123e39ac1248d590a2a2f1c5e1800d1c56096c6ee851709d607cc35186bb1762002412a8259178209fc7e7828f065a06c43e485ed15da11bc71f8bc5185610e47df854b0bc63c2402885fb0c121ea403d83091be2087424986d102b23d841058a2d00e601540048bc10bda2bb4503853f048e0e2c137848880ab3e0447587c51fca052c1448303019e086c6b7824c809700c41248bc5177e2a440188bc704922f145ae80091856020c5e1825904962f0402a804b08a501560048bc1036217b41248bc504aa0964196824b0bc6012c14c839115e1012e5df8bc70f1603940f289df00d500c60188b9d178d00c65e0803108de19bc5e18009178e003402381b115da012c2c780550b8e0cb403c80890046048415040558012012c2e4803100ae2f0c5e0846f0cde00245e3800d008e012c2f68b250b0601540428ac5081202ac1d8868310b2254414780d50ada016411884430332122206acbc300122f045e3800d1c5635646ee803100ae11bc337804700962c942c18055010a2b1420480ab038e2efc2d984df1f9e10e47df858f0b1a05547c083fb1eb23d1428a8517133e2f843cb87c91be20c5410a8177061e39ac08686bb1762231c36880510442243451680fd060603bc0a58fe50f8a23ac7b080c582b235bc0ae40ab92922f04004858d0b1e05545df8bc70f1606c42f6846f0cde21741aa8641115e0aac3bf84f9056e0de44f78616810b2f045e18009009600c4237866f178e0034023828f031e0214004804b00622f042c78bc30b1a05542e486ab031e2efc0048bc1178e1e2c0d88aed08de19bc10b8973043e00943f080f3011229e2042c3b110b21a0c2e4804f801206c410b8a95009e1bd2025c009178e2efc3c5805700aa19bc4b987070c9621741aa8085031e10245698ad100960f5c457877f14aa212c1d3404b810a063c0048bc1178e015c018866f0c960d543838bbf0f162f0c0d885ed15da015423785e30096212c10080af024a07d419a802503f502165e1800917822f1c00681b100620a3c576846f0cde026c025832d00f20224011821f12ce0a8410b84f705c5012e01887071f9e10e41fd8f591e8a356428a8ddd0a2e1e5c4cf8bc300122f045e3800d1c562f843e48df1062a08540bb854b025a2ec47df8f090cde047c025822106121b4473581b10bda2c9402b805512862efc0e384df08de19943418b5b1c7e0a3c57685e30bf635bc0ae81591ec2082c516807b02ea1a7409587c51fca052c1448303019e086c7c089df02aa14fc1c8861f098e22ca03dc2eb05ce013e2a484be8063015c5e38b5d177e1e2c5e1870d14d200244b98b2508de0f442d9866f00aa192c0e3858d0b1e175c01881e3140e1a345398063029e29fc4fb89f104a213d458188e3168a19ec4214031801217242eb858f0b1a2e745e081b10bda2d745df846f10b20f443c5870d14d2013c46b80e500d6277c06281c10de6169c229853d16c2079c496809503b200c40ca406b964a25cc5df878b0e1a29a43468063029e2aa453f82510fda183a031c973150a03a202bcbc3178e01ec5ce846f00122f143458057178e003416480a906c20b3c0da8bcd17822bb403185ed051e0d6c33184650a920744328856f125a01ac4c1407b97862f1c03d8b9d00122f0457685ed036211bc5e08bc501520d8416780570d1612ac23282690cda0a0c2b7855d07f101ee5df89d700120fa4237818d173a2bb2031c009178206c42f68aed08de19bc25f81cb0dea0a344b8400b801600fe09882d8806305cc0c1400980122f2c01f803112fe2f1c45089ef13da) (ReplayFast.packedGroup 6 0x1ce5e589ef10ce1752036cb79122501ae5e5885d16f2275c2ea4069978217b42644067816a02c414e40658052001a00dc023003e006c19c81710362048414e40638046007c114871680b315441c984bf13360d7202bc5431111012e5e08339009501565e081b1001d013e264832c80972554152844e808b041c0828592806f03244cb400f97820ce402085ed0992225c00781f4806703242a181088063002c5c0894f177e1e2c4f2885b0eea03ac16b8a3c801b11dc5e18031178e00540068009177e056c5e0819715662f12018c0090cd200365e1800b177e003441e8bc6805b002c0d38992801b2f1c006802d0012001c33784770a7e0f5c0058bbf038a2e740dc8ad917822bb42f689df01f6023c01881e103522f12016cbc7001a11dc29f800907ae2efc0168bc515222f044ef80319782001c337808f001217b4576800b055e063c04d8185092a07bc2448292805b19bc23b8a75005a2e745e0400d8f162efa003c031001605945e18bc7000e2f1442280330016003433b4033977e2f1c47382b10c4900b600480a3014d001e5e38bc3005a002c00389e50065001e006802d17862f1c00481b100162efc01b89e106c219dc4b9825111a2001a01bc02d17862f1c019c00d001600245df8677119a056c0034031977e1e2c5e3402d97822f0c5e3800d00162efc33b82b101b500365e38031001200b435e800c805b2f0c02280090bda00c41e782fb0b1a163c01b800d801201145df800b05161f340168bc300b2182c2f6878b006607ac1e780c70096246c5e2882d06c2003408b404597822e72019c9e5055100b60168033177e00c40058009018e1e2c022881115ee1c640668a80808b00c40048bbf1786002c35e828b018e17b43c588e7079e16bc2be82b1109e246c4168553129e2c940224033801200c45e1802d0a96163c2c68bbf0016031c019881115ee1c6401b87b3150100ce0058009005a2f0c5df878b0062152c2c7858d079e17b44ce80070afa031c427891b006600dc4168553164a253c022404b977e002c422822e808b2a041e080dc8067002c5df8757086500b65df878b001200c401686bd1782031c06d8427109e2f0c1588bbf0f1600cc005402d97822efc3c5804517862efc3c58bc11012023401880090c161f8c1b6800b084e036c063884f0562246c016840f000201642d08037105a154c005891b01ce0e545e08809177e239c004888d161e249438e863903c617143e34045978a065a019c06713c200ca01bc47704c500c60b2800a805f29ac2a382b6805300bc5e1401387ba15443dc832d010e043c09b847113f9003e196810a801b154c583400b801a2f2c5df8bc70f16002c5bc885d06aa228445785d913de27b45a8800f177e1e2c592897300962a0a007c009177e2f1c0068bcb001622844f789ed11522f042f6885d17861cac5768b790bb22d4c2508ac312ae0d543c5853f014228fc0e182470c3a08b4244821f0e820cf419980450c4e18a40928095031e250410b84f709f60742005cbc7173a14545df800d1796081c715825b1246044473581f3061e2f142108e41178e1e2c7ac8bc11bba145c3cc8a0d0d762f0c0078f4507f62ec404e8fcf00263e04018886510ce0874249827905fa1ea4486831b001611cc2b58ef500da3d8447580288017003c1fd8f591cd6145400682071c56096c49181f3178a10847208ddd0a2e1e645068f4517820874249827905fa1ea4088830f0d762ec40098f81121a0c6c0048bc315da0d84018824b0ea602747e781b100aa00dc5e28e6b084239041038e2b1bba145c3cc8a0d00122f0c576800f013a3f3c00983610062092c3a98bc1043a124c7c083fb1eb2145412d892303e63d1413c82fd0f522434088830f0d762ec418d80550cfe1a3c6f881b10a9e1524027848d1ade0ebc0054037897e078427686af028219d4014848d11d60ebc0b04031978a02a45e18361001e2f0400481b10bda00345e58031091206040d4875306660cec059826f04e21a3c3218179006e02da018c0131f022f0c04e8fcf0a2a2efc00682071c56096c49181111cd607cc1878bc5084239046ee85170f32283435d8f59001e3d141fd8bb117822f1c3c5821d092609e417e87a9121a0c6c02b89c514de3bd4036803080af3e041b08f45178200240d88aed0bda00345e5843900aa18b42768313097e153c2a4848d03ea0ebc2088f0902b22a2c10d81d700ad01561ad8f8107f63d140068f59085605647b088eb0051004e5e28bc306c2003c0048aed178214fc4ef861d0026092c3a9830106b607840c387230101004e5e18bc113be003c00480a10a7e11ac5e2801303622bb42f6800d1796018c244821f06660152031c53f08d6091c1ad862d1655015e093812302060be4080814b1f7e098202acbc5030200241b082190ea617ec1228271041e22ca007c00917862bb45e28bbf001a2f2c5e3837313ae17a4228824b001d01460d481e0807f29a44eb82b6801f003c31888990521002e7df8f591ab2002c01f892303e604b41fd8bb1118e02747e781311e1200345e58bbf178237743e4831500ca0144110890d005223ac7b0850f02b21f2c15a89211dea05240ab8e2a809f283c45d813f0d5d012e4b9884b160a0d0a018cf6111d600a658e8fbf087205a2006c009177e00c40028bc70f1602e45e281971786))) (q (q (ReplayFast.packedGroup 6 0x2f1441c80910dfa1c8c01384bf0ad211c4278802a802700740058023173a00945e08b2512e6148c020855100262e745e08019003a002c01f89110e1a102c02a8bc28027004c0488473097e006c5e0833900820f542f0889700d2009a00dc937003500965e0833902da0fca00dc09117820ce401384891785004e0038bc10672010403a8bc5003600941ea85e100d2024c009402581222f0419c804105661ddc19483910d5e043c01380c3010d008e011808f00ea01cc03084b280471fa45e0801d0412006403d800b1786024419c8bc5015207bc040880f1022020c03380950c8e14cc11f88990b3e00d40198471093100764b9805b003a2f0400c80e2803b25cc02d852f0089003e592805f0cde25cc57c870f03de2f0446280190546007459289730e1e2f0402f81ef15f219bc0488551002211bc01182f3008e0964007401d80162f0c237894f105a2bb42a9801d12e62c9457c870f17820064151800b105a2bb423788c50cde12542448024803b2f1412481bb003a072c03e832d15be03ec56c8050801f1d44007404797820ce40488891008e07845768bc2801b0034005408980820ce400880910aa20ddc525400d801a2efc534890a80ff19bc12c807d01121c2c00584cf02f100ee12c807f0186022433780050075021e5e081b7001d006e048801b1795008e0118a48802f19bc0c440118022005c04340958d16128c5e5402180422f02027cc45009d00a6047838e801b003400440078052001a047cb791795016602c8bca8007000c05c4085859a2f2a041c11d179502065508bca80fb000c3e7407b92ba2f2a03cc62d179501de4538bca80df17945e540678a4a2f2a031c00304cd01864f68bca80b70a6c5e5405793de2f2a029c867179500fe4eb8bca805b21945e5401d8b1e169200ac00916022be451980608007007400a8bc1005a275c02f80030012024433781730fb22f1c03c8a3b178a25f44bd8b2d09c60e5c3b2401d800600545e08b0f005a2d544eb869f09a22f1c51d83b712fa2ac44934015978e017c001802d0012275c03c8bc5054615441248339002a19bc048855b007e00745f4403f8012154403b809108ea032401f4015805a275c02f8003001202443378891178e092400a402d800600245e3852f12e62f0c5e0802d02e2012c4f4402d8006002402f866f01222f1c2978bc103ba0ce4237802d000a2a4c0208026805b000c2a88008804f024c356401580f22f12002c0850971000e001802d1786009c00280910e1611bc3378bc7002a014c016802708de2992029c2570aa2156c4b3845303b60b7416284bf178202bc0294003978e009c002802d00062f1442e8bc30e561e2c048870b08de19bc12b855100ae259c22981db05ba0b1425f80af00d2014e332807d0652179426184cd009a04a2016c00b001a016a013c9d7178e000c03c8bc4800701145e180d904922f1c00a836100062d0c59d885d10ce2194054802d1332026434580528007000c3858bc3000a095c4b8400380c6002c4f180a9178e005415b80d9005a12844a78b77177e0dcc0408bc306c2092434580d708de00940018aed004e16b403d8067022a0aea029c61b0ae2280c026805306462122033c86708b9018e002858304921c1a02fc029000d016e0b78bbe80af1214434404980b60122022cbc700322e745e0401980322f1a00dc33902e20a9c389829e80332f0c00c8bcb0d7a11ac032805f0a860ddc38586e70e99006600c846b0036017c19c8091178a150c0648565146202a452b80330bce135c24c4033978a02a41b0806506720244220845b03c205c404b84a10539006e02f801b10ba2de423580c902ce068403283390122150c0648a57014206c402b84b901f213ec27b835b02e202f40338063053a07440904021867206c424480ec8037275c03c401980322f2c301805e8033017c06480190f16010421f401980be019400c8bc513c60084127809101920ce42a180a108ee19bc52b81b90e6e00cc49d813b065205c414e82e3003500862f683d700be151c0208417149a00645e2885d067206c406489970dea00840fe8171008a1e2c21340198032092412589c28033006435e894f00be2f2c4e189e3034e2194433839716be1de4183401992e6006402f88ef004205440f784b3101e256c40881e7095203d403780d308a501be0a884b316b612a2010c339036200840b8823c80432934115401980be019419c8019003e008403784a10cde020c5e5405f801a2f2c0058b7713c62f1c29684a10426001c4e1824b049e2f140dd853f177e2f0c2f683d7034e06e41cb80010ef2017c20a803908d603ec0f0818106c202a4265400d8d7a003202ac1330f2625dc528857114a6154c0a68251012a0534099879312ee2944529855304a2125404d81330f2625dc5298553029a09442598b9d11421c2c0478054813715344d2824300861e840488532812b2f1404a8361157a1e840bf40958f260534099825112ee2f141b08abd00b62e74592824302a62f042f781cd00860ce40d8860d0a6607fc13a8286811f1e8c27a407996aa2de403c405597820154020898a811b25cc592816a80972c3c025408786422992042c0f9096d020e4f1891881032efc3fd800a80f72a044788a2b0dca15d43ba8095144613fc4b3407990ba2d3a03acbcb16f21062036c06d1795) (ReplayFast.packedGroup 5 0xde00085510122222401a839100ba004a014c001003e00a201ac3910935004e00081db08e21f52000cbc70482000400940338002004a018c00100d900be000806a805b0004047402980020162013c0010ba9009600088a0804700044e140218002093a00fc0010bd1007600081d48037000403c4019800202645e54017800201da00ac00100dd00460008028801f0004030400d8002015a005c00106e900260008052800700b4000cbc7173a2f1c002800d17862bb40048001003e005a000cbc100222f1c00285ed001a0a8c5e18aed03620024001866f0dea07840fa80af090600e400a832103b600c40008251092900260068009001611bc33783931451002600c8009178e2efc00688cd13c2003a00cc00d012219bc4e34011801a2f1c0028bc304ae0042001cbc7000a000c5e24015801a11f45e3807f000900360048bc7000a005400c83d5001a2f0c14a8305092e07a45c84019978e00645ce8bc0803300340048015178e26b402080050bda0ce45e181b11216009c2a98b9d0ecd0056004800b12e600545e3870b000a2f0c00c8bc103620ce43588c570d4a01042f6801d004a013c12b81f5066e2e44191822500020e3401083290116027c1dc85030046006c06080bf078a276417680e100e2067c3bb4019978e2e7200acbc7173a2f1c0028bc3178206c40058339002a0cfc576801d004a01042f6804f04ae2e440fa845306460e34056806303c2081410180f100310056385800a8023017c0088551002900865e086f5004100ae5e081b100160244020874115da1f82004cbc7008a0016002852f05462f02002c035007600245e18bc1008200dc4b98033000a1c2c3d68b25017622140158523046e07845ac802f0ad220bc539855a807725cc1b34037978614bc48387e5014a2f0201ac0050026021451c403380662f045ce40338012010419c80330a8e00da019c005006627544ec82510fc900ce00483390772022c020800500460ada015cbc300122f0419c801d02e206cc0258afa804f0ce41dc81350026017c04482948047154c5348532803b2f040b88b748037294c52d80cb025d003e00781ad04a100160028bc10a5e2f1a00cc67906b100561bb83210076076a003c571165100160028019178d001600a800906722f0c0028171043e21840ef40058012001c048833900220ddc02085510cde11bc0028026802b00545e140198546004a00acbc7035e06ac00482a300260c8416e800700120ce40488bc70546004c33788910aa200140088041004d004e0118973003a002c2a88b25173a2f0402083390a46004c38d80150dee02ec5e18a3302e205b432381f500ea)) (q (ReplayFast.packedGroup 3 0x2c0168027001e00340328473005e001401081a100561364338801704a600440488551002a00d451580010aa20b140488043007a012412140038002007c2a88091000a095c1b0801b0016092c0548753008a001c00d8003002e00ca003c00706b6208c39181e100260e4c0c3801c800f0004048801b0006002402680d1000e006200fc01b000600cc3868496803700040148005006e007c250801b00622e742f78aed04ee08ca00fc0050046007c0128473001a003c046802a806b14cc2df40258002007c2a8809111120e4400280250e6a095c44c8035002500de00f800100ca00141b08257015200dc2508031012d) (ReplayFast.packedGroup 0 0x178e2f0c0008003178a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800800000004000400000000000001000a020000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800800000004000400000000000001000a020000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800800000004000400000000000001000a020000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 77, 85, 87, 100, 158, 174, 207, 219, 226, 229, 231, 235, 250] 0x40008a40800800000004000400000000000001000a020000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
