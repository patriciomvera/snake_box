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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102617f8d64861f0c3c6af4407861e3572202c30f1ab5100e1878d5887cf0c3c6ab4311862235021f1c3111a7d0f761888d3c87b70c4469d43d7862234e21e1c00b1a610f061918cd8877f0c8c66b43bd864633521dbc32319a50ec60f78cb6863b0c7465343a5863a329218fc31f19310d0e18f8c96862732241a1831318f50e7e1a18c76872f2d2c4654309969a0c220c1cb4d0305058e5a4816280972d2402542f785ee2d7a1cac9e31856279a1c8ca03142a279a1c6cb611632238453e437d864e135a1bdca1513c10dbe3d58bf30f510dae34a885486c31eb4389877286b70b7431a862a86b3043c5a943499c9e000472843359a861c6c6a24321811a021a18dc1df0ee9019e1a6806706a90c666578cb1062b18fc5ab43119a6a0b7c69b430f9aa635540c0c7310e662d640c08b60860f350c5d28d4485ff35841728d62820f348468f8cf3173e33d207ecd0901fa342a005c00b1a36342468581f100160c5c1918d1b020e332466c8ceb00160c8c0f78d1b020e34746808d0319e633d46738cd70692331a0f8ccdd173a337a083cd0b1a1232fc5c98cc080170d64083832319b60c5c6668321197a0c7465681f1060e0c3c188831505fe002c806900b1879002e0058c4a85ff0bfc62c43158632318a188c31518e10c3e1888c80860f0c1c64841f18636327a083c323062e07bc18e831f19de33c466e8cdf19b233246658cbf198232e46538c99020e0c4c1878c7918f631d463481f118cd041e6448c83190a041c19a435986460c5c0f78d051a0e33cc67a834719d633646658349996e32bc5c78cb0868f33d46798cdd1732337a1a1c34318ca0b6c6334343861e31a219ac6cb16a50c8e66782e319a10c5e0f78321197507be1918335062e0c4c1878c8b191a321463c8c7b18ea31a40f78c66866b0c7c64d4323863a32a2190c321063e0c6c64e4321863a32aa18fcc930006325218ecca105ba328a18dc307062e323a183c311060e31fa188c315062231ba18ac319062a318218cc3190636402c8048c3a8637002c624431985fe315a18bc307062631f2183c311060e31b2188c3150622317a18ac315062e40248038c38862f002c623431585fe3152189c307061e31aa183c311060e3172188c3110626401c8028c368627002c622431185fe314a187c30718b60c3c1889003200230ca188c00b18810c3e17f8c4e860f0c1c1879005200630d2187c00b18850c1e62882ff969a3132005cb49187d00260048be700150bf60048be500150bee0048be300150be60048be100150bd60048bd50015001e0048bc1001500160028b7f000d0b960028b7d000d0b8e0028b7b000d000e0028b79000d00060008b7700050b7e0008b7500050b760008b7300050b6e0008b7100050b665a78b4b16d50b5e5a68b4916d10b565a58b4f16cd0b4e5a48b4d16c90b4659d800a859f2cc400542cd95a6002a165ca2b00150b26514800a858f23dc00342c591ea001a161c8f3000d0b064788006857f23bc00342bb91da001a15ac8e9000d0ace47380068557239400342a7915a000a14bc8ab00050a3645480028517229c0014289914a000a143c747000d0a163a2800685071d0c003427f8e82001a13cc73f000d09de39e800684eb1ce400342738e6e001a137c735000d09b637e800284d719cc00342698ce2001a12fc66b000d096e33380068473198c00342358c52000a112c621000d088e30f80068443186c00341ff8c2a001a0fbc613000d07d6308800683e7183c00341f18baa000a0f7c5d3000507b600385d10009077600385cf0009076600385cd0009075e00385cb0009074e00385c90009073600385c70009071600185c5000106ce00185c3000106be00185c1000106a600185bf0001069600185bd0001065e00185bb0001065600485b90015064e00485b7001506462d18008831f1684004418d8b3600220c5c583001106262bf8008830f15f400441618a5200220afc5230011055e2908008829b103c004414b881a00220a4c4090011051e2038008828b10140044143880600220a0c321000904fe18f8004826b0c6c002412d86320012095c3170009049e18a8004824b0c4c002411786220012084c30f0009041616f800082070b74000410185ae0002075c2d3000103a6166800881cf0b2400440e5858a0022071c2c30011037e160800881bb065c00240d5832a0012068c1930009033e0c88004819b063c00240cb831a0012063c18b000903060c380048163052c00040af82920002056c147000102ae0a08000815304fc00040a781620012052c0af0009028e0568004814302ac002409f81520012045c0a70009021605280048107028c00240818142001203fc09f000901f6042800080f7020c000407980fe000203bc07d000101ce03d800080e301e4000406f80ee0002036c073000901ae038800480d301bc002406780da0012032c06b0009018e034800480c3019c002405f80ca001202ec063000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2dba1d8cb5f05de121422943478c7a1904191cb5101ee2e0c079431796be0bcc2ab844e862314440cf84d8861f08cc11882d2860f1cbc3d042ff87be26fc5ae41ef96be106c270844e81fb11e45b040fb85b61792064cb6108fa11d409388e30611002e18386bd05fe0c3c18e8d5106220efc1d8800b03de0c5c1918d311a3e34cc66e834701f6337c66e8d211a3e32bc65880c90d422d4207dccb7199603f466f8cdd1a42347c65f8cc101f61b145a940fd99b2331c66b8ced1a0203f468b43b18762339c1e1810719f90efe1e18107077e340468c800b1a651af60d68d7a860f363c6c686bd1afa0c1c6bf46bd863a3534203840f07c706b46bc431d87c61af41de8d19063a0efc68146bd9a5e0ef46898d091a1634b46908ba11a3d0ef618e8cff19fa0d1c18fc31319c50c7618983b119d10c4e1de86bd0d7e0c7418f86bb06251afe18c8cb48d7b19fc66246bb9906183464240079c82001c72146b39cf6001473e46af9d12242474546ad9e86286c7a046ab96be3e942728fa68b6b16d45af46a99fde0bf47f843c19fee00247fc43bf876233b41e0867f062e33221d8c3bf0d520c641d846a98cfe331a18cccaf16ae32c418c853b16a106b66b781ad1ade1d5c6b841ad96aa35c40d68b628d4b39b44718e6e8d4708ec5ac469785aa24144f0469396be104c297467f997e027466046799d723b347678ebf1d823acc5e88eaa8cef0b6417182d68ce717c43ba46719032205c259466f92c62dba247c7e916ad09de5ab8afd0fc909d67c4848f1f1509be5ab827504de1f92112cb57044a0b6413b82830fc909ce3d28273044a0b62336c66b1052160a139c7a104e61e92335c82d106212ca334c399071e0b5a333c88f0e521e82332cdf71bf220d45ab4245848a2d621becb630a0e0df2331cb55034e13ac0f146618ede2d5232fc35500ce2d7c22b844f027e034416b44e789ba139c5b6465d90be21744318b5116aa196e02280f08cb323844d9464d96c613ac0d184ce8c972d7c271841d089d191e242848705ad02fe05e80bf05a510ce21a843305a508e65a986d704721b4a322c441069d190e1478bbf10a918fe4c98b5c8c73155c20d854c8aeb26cc2ba89a88c6727444ea82d889cb13945b1462982b615da313cb5f090e056c229462596c613545e784ce8c472d7c243815b08a918865a88003007e0b6407b80f1171a112a30fc47f175211e230eca13143a2dba22dc45b099d186e34d89e084ab37dc12a8df88c331d4c425461792020b5230ac90113c5181e43286068c271a0c4f145b59f9a3f3c2da8aff16b91846432884a8c1f273c4e482d88c0f1d3433d888910a518166d48dbe8c0322dc4cc411382262d4a2ffcb63084e141c2f045fd93362d722fdcb63084e14242f045f993662ffc4d845cb93fe172a2f7ca8118462a122f4cb53056e04522f3c72b14f9178e5b184cd17b213422f0c4cd16c50be67dc82f91f7517364ff85cc8aeb096c2ba45df91fa27a22eecf891f162a6c54e82d88bb72d4c2ecc2bd0229175e08a8b528bab0b6445f899a8b0316045ac410f96a62e44087458196c21cbc2c0409d813a19645a945d39dc23bd217acf4d05ea3d3a2e4cfd90b9117465a982b7021d173e4088b588b9b19f447e89e88b971a2447e89e485f70bec7f145c985f63f821e8c3d116b9171e3a585c58e5614822e1ca8316c117065aa876f04ee1db22dfcb6114fe30c454145b1963216c22dec6770c55169e59385a68b771a244f343d1879e2f1c1e845b98f5e1ecc5b7452d85f214b22dbcf8909123e2a296c4db090213f429645b59f9a157c7e745b392962fcc4a445b191c226a22d7c9cb16dd0bee7ee82fb1fbd16b648088b1115d16ae3978a7c8b4f1cbc40445a596b2148c58e8525101a09d416c45a384d60b622d0c8d905a9167634186b88b3723f42b34585942a26c22c1c95112a62dba2c0cb5916c22c6c404426984d20b622bfcb550eda30543b5457d96222c5c5b7457b91b225022bbc453178e11522bac2c705b115ce6fb824b1bf115b60bf8509040115565a888650aa912b62568b5c8ad32d8425a838c8acf28544f545619112213204ec09d0cb62d622acc421071915565a889ff0d121ae22a4c41309a50ca6194832505a514f616c84b311a6252229dc0930c822d72297cb5f089e115c068848505ad126e196849a8a57142428587a08a5302340478afd16b9149e5aa85f30f621dd2292c9a9056a26ba291cb59163a2022290c2df0e1a1c1228ec17f08e9146e57e8ae28a332d640b982448a2f1cac3d0451391ba26a227dc9b1184a26ba274cb191351132657b8ab9167d131e5ab895112a61f8c3f58af715e22dbc41484bf904e12ca25ecafd16020f2a25aca3f14820b52259c955129e0b62258c56d16562d62251c9b9094512b62258997094726f416c449d8d822d42224c4470892126e19582d2811f023c3f1449996b215ac24bc09b047511ce3958a410e0911be320863d16a203dc236c11902360b5a22ecb59048a2eac120445b88422d7a22cc09b163a2d62225cb5d13260afc4cb444996a2111c1f682d305ce0d32223cb5107da0234077444587460e84169444187060e2416b44399ffe403a1a4c3491cb510de1a48e5888630d2472b442d86923952208c3491ca50bfe17f8d6c881f0bfc6b5440d85fe35a2205c2ff1acd) (ReplayFast.packedGroup 6 0x1efe2068ea68693387c1a447bd9c420d223d5cdf51c111e966fa8e0a8f47371c6ee47a19b92377a005c00b1b6d1e6e0058db48f2b343c1eb43138f2a0c4c672479599c233ea1e0cfe70781103e7f283c0880f3f9c7f543e39fca3faa0f8c1f11b3d0e7e0f88d9c801707c40058da0863b0e7c6c341f18f2a0f8c207840703e20c746a74795873e362a3c9c39f1b110f067f483c085f73f6c17d45b59f9616d23c8cfc90b691bee7e386fa8f1f3f1437d42f99f460be23c6cfa105f11aee7cf86ba8d5b3e7435d467f9f3619fa21bcf3f086d10c679e843085eb3cec17a86ad1e8d0bd617a8f528dbf3ab4359c6a51d311036735840c881739a420544059cce1012357ce6308051a9600386af0d6639843528e708d671acc73f46af8d5e3a321a4ce3106910f6e71783da876f38b41db44119c520e92003c7870822001c71386df1c6d001e0038e448f0f38443c2cdfb0f0737943bfcdcf0efb36f4365cda70813364c1f3c1ad1b010f5e6928342835b1aac0d6840907ce351c69183d6835b06b46b946ab9a1a1aa66708cf6863331d418c443998e60c621e0c43907821aa47fa43c187823ff221cc4390d561aa47f946ab87823fea17cc2f91f6e1aac7d642f985f23f0235dc6bb1f6a1aac7d546bb85f23efa33fc67f1f661aac7d4467f85f23ef221bc4370d5a3d2a21bc2f51ead10c621886ad1e9110c617a8f54885b10b43568f44885b0bd47a8440d881a10b43528e78885b1acc743440d8d5e3a52205c40b081a1a9473b440d8d663a12205c6af1d251016202840b0d4a39d2205c6b31d0510163578e908807100c20286a51ce510163598e8088071abc74743498692100c36f8e3e8807001c72643db886e0f6c36f8e3c87b7001c72543b788620edc36f8e3a876f001c72443a5885a0e9436f8e38874b001c723439f873e10340f88d4b08090e7e0d68d7686870d0c205840307b635221a1c1ad1ae90c661db867f06320e941a1839f0d7517de2fb804716a110862108b5e8d7f3ebc2858fb08ce73cdc79a86731e6a0fbc79b467393f62d720a7c2df036205e40a746298002241446d88ae8b5b2224365445796be2c0457e86bf08ad106616f841902aa053a2accb550f6219ca043c2dd016a026c043441796be121c31442e180020ba420b82e088e700042d6447196322d8458e8b1f0a3a2d62235c4130ab100260048b4286c30d845aa423b96b211ac238823a865f0cbc1bd43c385be11ca1adc3c316c5045634d835a80bf2d4c034805f02291dee4f18c0913d51de65ab87eb17f21fa2087c10f022515de2bb8b5e8b8f29042e340b385c602ca23ac47516c11dd64078b588ee7202c5ac47718fce2d5a3b7c7e516ad1db63f58b568ed720345ac47698eea2d521e5c3cb16b91d9e00088ae8ecb29fc5b04761950e2d823afca8116c11d4600288f88e9329f45b04747950a2d822cfc2fd0b3d03ce0798b508d731ae45a846b78d6e2d4233ac2e30ce91d164cc8b5c8e8726545ae41838302060a3a0c00105c11cfe4cb8b5c889f113c5af473d85be053a1e4c3c916b90f361e68b5c879f0f3c5ae43d387a62d7239dc2e50e911ce616e808681db03b45a840f781ee2d42077c0ef16a103c60788b5081eb03d45a8473785b600d239ac45716bd11362268b5e88a7114c5af445188a22d7a22ac45516bd11de23b8b6088ff11fc5b0447d88fa2d8223dc47b16c107a60f48b5483c7078c5aa4733800601d20f2c1e516a9079e0f38b5489ab13545b144cf899e2d8a269c4d316c513462688b628e0b0b7c382423f847e2d62120c24116b108f611e8b588487090c5ac44d789ae2d8a398c77116a91bd63b98b548db31db45aa46d785fa2cfa369c009168518ae3f18b56821b04345a9410b82162d4a248c6d916a5122e16e862a87bb1b4c5a943bd8dae2d4a18fc48b09222db20f8c3dd03e234a46958d211a3e041c1de81f11a52041c68f8d211a561b946858d0f19f20c7c66e868b19bd0ef65a8812116a634246878cf9063e337434c8cde83e31bd41de8d0b1a1207c41de8d090e621bd438e831f19f633841db867f06320e941a186bb073e31cc5c28c748e630ef468486f516a233d467c871d063d07c66798cf903e20c7a38eccdd0176337a38cc2b1051d1c5e786860f1e1d1c564258c19109d1c46432861883c307845aa470f93f21a241ca470b86620ccc16944e991c213a2381c9e11852279a363cb630d8e134a380cda30f6a369237fc41f05a516a6004858f0b5115b603680610ad904460888b528dfb01ac16b46bb8d76321a1dec3bd1a2516d62da8fd28df716d47e846f5877a345218cc319196519fe33f8cc28de7010c036834e8ddf2d5c31d8b5710321f9a1c5cebf07163b02376cdf7103a37e2374cb6309c6142c20984d48dcf3c344df8f0e8c2b27fc30a89e312060b52095c34d02560d3a371c7c3043e0b64370c00505ad1b7e71a888d1c651b767028e071bee37e46f58bbd1bc51b6e75f89571d811b564048b588d9f2d440778b9501d91b3644488488d971a5442446c990ba212a363c90913c1142e562850b16c11b160bf847c8d870d545c183508d830bcc1e546bf85e62d7235ecb5904861a8c23e80830c8d1a8628483c28c830fcc1ca45e582fa220c5ac44cd95ee2bc45b7447996be2bf45808b5d05e6113a1e1c4d5179a13321dfc9bb136e))) (q (q (ReplayFast.packedGroup 6 0x1afe5b18f5908423d6a19acb5f1a86351435f833516ad1afe0ae8b5488731afc5b1431994920c642fb843894932d5421c80490631291e7f683c0948b0c740f84a438d1e19442454a3d8a0e136251dc7011afd28e62838474946f34840908d1e946b015c51942bf857e0aac4d94a3380721cda248c49103ea0f72518c63d0c7d0b0e5fb85fc85770b0c15d8742945f142426c4a2d91c22a2213cc62b04f21dc2478cb5710e223c2515c3050e8128a601e8736944305041f282d68bab2d5c5ac826f0ba9286e2a7854c94172d8c0d38a0989c6133a503c7ad0e460dba501c50b1289204e32b881293bf15ac2a649d996aa1eb4389836117da1da24ebc4db16d924de3d682d884b726a449b89b304b60b624e9cf7d1f19208e6fb88231bf1272e0ba847c938f2d5c40c863b06250d0e2ae859e86272d5c3b78c0b0ee1041e18981070685270621c8047063126d674f8eb28f97368c3e58da480c703cc03180ee8417368c1058da481fb2d8407e8bc908f926ae7b58f7c84ef2d5c5ae825f0c7609da4d3c3e3081d07de183872f03ed26966d187c31b49268e6e68dd493432d6439187a90506173a4cecb590e461dd414187a8904b046c5a946339bee20946fc426b9e1a18cc787425f84d6097c39f499b85520ae447c4999844e08a416940b3813202ca4cbc9451842251a4cacee51dd9264e6d187bb1b49245e5b08f790b6e1fb47c08f91122d264658c857116c123e624188f8930b26cc12d89a8930337dc4178df8903711b407847078e0e1c120fbc1f70f51205640a881a92ff182c5a948bb96b2205c45d49738a7618f407741399a42347c099813905ad25c638282d492df09fc247496992d22d4a281c50316d925b616c84a311a626d24b5c75716a925a615b810a9037206c5b749659e0a3c6a4b0c0890e71257e78d8f2c929f195416a493f83ae07340ff8272927b397417b8e5e9273141c26b493791a626cc161894a9263249425189ae82af055c5b6492d89660b64495c8d3129524965ff864f11dd24866058660923f3dbc7c08f9085ff0bfc16b49178ffa1ab417d878f07c6172420748f989022db247bc81905b1140e2818b6091eb37546f5487f90fe2d8a46acb630a122352479c9150b6509a65a98657135e1494134849091e31c4c31545038902140c23e48ed96a6289447648ef89460b6446989b291db2d4c32b860b07b923ae5ac87230bab205c3ba44ad96ba12b4251863b0ba923a65b181a711cf2d8c27186248623138c18848cd919a2d8a472c653091523565b181b50bc123360da85110bc1232e43288b48abf2c342af8b5c919318ac12f848e918f25944b08b6e918b142c28889409187028c04f80f4918313ac022834c917b08fc5d3824091771c9c3ba48b990ba22d63a688549103155c44041e996aa078c5d181e8827b1084454413b827a04ec5b648b18eba069c42448af9092305c42748ad8bda03ea455c75b0eb20b52454c75d099d229e0d182d28bdf17bc5b048a592822514159827291471d543a982d4914305ec39e489f869e2f141a9489d96ba18ec3b8826b0e7d226e2af855715cd2266113814e912f06d40cf8b550eae184244ac41316bd024e0498315862a2d42449c88d055e213a440c55f15c521fe2678bb109ad1bfe20e86fe90ef2d8458d8b5890e70b9c3a0486f845e08b41694859807a20ea426c2eb0e81210e149829d109d20fe0bc873c8407080c10382d690770bcc27b834c906b1094418c5570a9920b6157829303360a3a30fc61f16c1157e2af8b5e88b7116c2708b5e905700ec0db873690531a3424543f387e628245ae43ef93f60fbc5ae482793f627d44fc8b5109d601141a7428d851a0a9c3a4482196ba27d431f481f8e9a217442844c98eb61a74424437d89c22d8c209837c85fb27f417e8873099120465a880f7171a03c2407c4e1101b0c9c269480b82fa11d2404c09101e5201e7b48f7a885b3d7479c842c900b3c4c79247959dd23c0a3c3cee91df91e167628ed8800f001c75747839d363aba357ce9b1d69104620886ae8eff37f4709477d9bfa3862371c5bd1bcd1b7e6e88de68d9737446f64409881236fa0d6c1ad1b351b266c18d9a8d6706b46ca46a59b063652201c3a50dbe3b1a1d2c0070d663ac2003c6a5074a100c0038e648d4b1a9474e43a58d560e943c38e2a8d571aa43c28e148d5319dc3c18dfe8cef16f43bf8de88b7b16f43be8dd28b7b10243658dc088130f9c2048daa80eb006c00e800316a611b4029811306ba01d21f3c1ad07ce365a190c2dd0026111419041ad87ae06b46c245b5836a067c0dc86c916a900d6007800d05b6015c194803487f7289c1fd4599873225744b3838f0ced16563dd82170dc515e63ad88890d22212228fc63105ba194c2de4401959623321ffc40107fd0136200804c873b147c1ce416b8a3e05aa0b4c57902d112ae2cc84aa861b166418642598b3209620c2c59903090a862ca82a082cb16540b2431386261e521a1c3131a1e0d0c3558d2687af0c4c1eb86a91a210be617c85b48f1b1e342da479185f21e423fec78d0f211fd67c38f968fe73e147cb47f19f0e3e523f6cf851f291fae7b18f748fd33d8c7b947e79e6210da3f2cf0b1e411f867848f208fb73c2c78f47d79e123c7a3e7cee11ded1f3675d8ed08f933af476847c79d763b4a3e2cebd1da5) (ReplayFast.packedGroup 6 0x2d4c3448b510d3e2d744df806b16be054c434873c80d70b5c236804101ea2d5c1f7869d0d360b545ae8afd0bfa0a242b340638b22161c29b85430a7e151c0498ab3119e130c260806b0d122d4455b869d05be1a6c16a806301522404227845505ee118c5b084b515ad018e39e8aab0d3a0b7c34d82d512021a545a9869f0d12209403182df0d3a1a6c16a890101c6006c00180f702aa2d7a07bcb5515d203dc14f818b16ae0a8c5538259103e095c446882f0d46272404e88d1135a2b7c23940f78e9a2ba4576406381ee29d4031805d16aa1e4c3a68ae906b222344284aab95562d545698b57019e2aea569c2d7025a050439a4ab787da2c02035cab30a6e150c57d88cf0982130c55980930b2201ac021804116aa2d4443286b280d72b4c1f68af907da01ac1f6801d003611b455b871480d72d4c50c8703069e01ac55b8aac95f32d5c57c8a150e052b4e5a88ad30d652bee57d82d7025a050439a4b0196be0bcc32f4ad791ba1d9a434c0cb08a9038e34a8b530d122d4434f88690f26038c56b829916022d5a56bcb5714ea2c02434c68916a21a7c56b806316aa21a4073874d15d92c0655d8b5481c7209434a869f01ce038c07b805d06b12bfe20c8b55103e2d5a57dcb5f02a60c5a57ccb550de62a8c38a4af386f6285446fc9070d2d233e55980930b2214dc2a1854711be132c4674ae990ba2d5a56cc6890d3e209456748cf95b22d5c5aa88cf16aa21743a68abf0d66158434f8b5116a62ba416b846d159d2bb648b8850847f2d641218b91047d2ba609681410e692aee48b881e919f2d5c4678abb0e792b6618b8aaa95af1a7c4128a5e95ab1a244ff89e295a7217c5ab4ad187da230246fc4d301560c5a405c8dd11be202c5b04acf96a201041f680f4959b04b40a0873495970fb45474ac58eae134a55fc85d0e292aee0a98b5e956f21a443280ed00822d4255ac88d115d2ace2708b5e95632b0c1c64659942a1962556c74d0ac12a7e16a84b511ba2a5e4808766919f05bc5538b5881ef1a2434f882501ed21de054814f02f621da049c09309c22d7a1ddc85f0d3e209454c43b98d2a2d4a049c3bb0a6e150c5568591152e0ee429b85430a7e151c049879b16aa068c5ab885f16a200fc5518069153202ec50a870281270eec0498a9f089d024e1dd809316be113c0ac862b15ba0eec4678b54955b2d7c227873502a62a1a2aacb510bea1552264c88309912aae0aa8b5e95532c6457548258d121a544128b50919f024c2278b5f02b21db40548b5700060b7c38a881f0d3a1a6c48b82d5105e233c2394aa79106207a550ca7316b12a7e0aa8b5e95332d4442e886316aa00fc0784a9787720eec04985370a8614fc54b84c109962a64344832e95332d445538add16ae2a6455082d700820d2c0368aa30c562a7c5524aa7952e0ee41dd82df16a22d5c54c8aa700820d2c1cc832712120cbc34e869b05aa285446c85b2954f0b5c092814108fe115c5494aa596aa05740f24aa390ba218c0f14aa182821cd254fc71b03dd2a665af815303dd2a5e1dc83bb0cbd2a5638a885f16ad1a660b881a30e7902061ac8081021505760ae8b5e817702ec34c8b5295272c645754a919d563b2476586db1d2e1e0a472c68f11c9087e4c88ae6811703bc04580f0842f368c6d28217043e0b5a25ec4bd05e62d7a547c2f309c20d32546c1e1019a078a4f2c8fd13fe27921dec60b07792a2e08e811f16d92a1e0a082d6950b222445c4a8396be1214177844c9383041c1eb8a371a11245e446888304850d4e1a58bcd06a51f9e50f869513c11e4e1f78a2713d5158634a85608f1b0b9416c42c396ba0b0c3a146b38d121c52204c67b10a50cd619a8d9116a2270467a86b30c0a28ec20444398872245a35fc4390f1919ce33987e6885b1afc339842c8cff10e433f42f58ce60bd2354c3350f25104649e8410880b24f42024319866a0c643548e18881724f420547bf927a1efa1cfc335073d0c7619a831c835b0c6419a81ac83e30cd40f843a5866a24f418c83a4800f0c6419a893d000d1b8e19a83190dc519de19a83190ced100e18c8335127a100c76c4a8186320cd435946ab866a0c643554a7f86320cd43548e1294fb0cd418c840887cf0cd418c83e687af0cd418c83d6820f0cd418c81068b7b0cd418c85bd1bd91e8e00587a28f43002c3d047fd88721ff217cc43905f11e4621c87908d7710e435d46ad88721ab23f5c6bf0fd51fa635f87e8886319cc21844378ce63ccc21b4a7b8d7e3d7a53cc6bf1ec11a06340868505a929de5af8b6d11f2136c22a4a7596a2046c01f80f694e705f439e4a718d1e2782537cb5f05ae191c178845083cf078403281e694db2d7c16b864705de1142535c17f048529a62098b6094cf06ec0de82d294cb134c5d984d694c71b746e58dd4905f20cc41782d894c32d5414981a703c1297e07a8b8101e529763a18c1b0e7d296e75f85991d8129665b18511036e1782518c9f91461295e3058ac3128114ee29d8b5694ab193c4d646e59a421b9468f4a5390e21b62528c319066a0f9c380860489a313ac0d384cf17ba1342527c34f149b0e141c38b6c949728544f64a4793ea278a522cb6309d6067c26948ff85f61e3c2e48a4691f723ec47f82d48f3721745ab400b866a1e6c5258d91149229140054a4b873e002a524c20b1af9)) (q (ReplayFast.packedGroup 6 0x1dac60787729553157c5ab4a9996c2121c0bb80fc94bf1a0c3188a74826f297c5a8413191f204c409b8646952b3c345108f0e95272d646f086ed150737ac7004a5396aa17d452949c196a233d44e0491f8d5a29e448f4a7786f630142b34a3193d630144f0457395fa28c212ac2550ae62db2059c46d016511d623a812708f912c67eb84b11fa9169e2d38b5894eb195424549d787420b9c1928a2a8c8306f4006832d0076190246fc4e105de0cb4434c03b06990c7e08e811f063e11b238dc6950e35208e26f89d68e9f036406d812b08d91b7670386dd1bc237aa38dca190e051b0651387028d3f0b9c1ab464185a602fc39b40fb8c121d3c2f580fa8c67208c31982d8892b12545b6434f9bee20bc6fc428996aa0a4c0f1421d91be278210cc35117860d3a0aec4b515510566270814682a70fbc4fc86c116b9038e10c821d16d901d60ae871b16a901ae05a80b705a5018e2c885370a861514031807510d201ac5af84e101c61a7c34a828916a619040a9815502b22d5c5aa875f10ba02b4464848f062a0a1c539873505e60bbc16b846d0006010416c80f5058e0fbc2fe46418a8a150c29b859100c601d443480e305121a6c16f869d05aa2d7c270845509122d8425a864094e712242528b6105ae2a6c04940e394e6038c5af4a738e2a218c5ab475f95fa1d7a379c12b0de60b5a4edc3ef13cd262653c8f6e90c7217443188d196aa068c151406b8b221a24035871490d3164443448cf97860f3a450c511101d21a65a8868900d61c523b0cb610a1211d2300cb610a1211f203ac59100ea2d44344806b0e2917562718b548b7f1a7434d82d48a472d74178816e887b0c54410410d82162e540864399813a26a20d4c1b1114105c61f789f5079d054634e81a8815b2d5c0aa815916aa2174315407582a22b7c2c8853f0a8e01d405680e316bd01d616f8075032e1a7457940e382aa1802056c0a901560b7c34e869b05aa12d414b8b6116be2bfc44688830d46027450a89a880eb054416f85910b0e163429b85430a7e038c05681a30972132c2618b550eba01d434d8abf16ad01d62d68b5315be0b5425a8297054e2d8423e847516be0c5c541848708da2bcc5ae8b5f0c8e120c2d68075013a1bba03ac69f00822d7c0b88b5300a601d408985d701ca0fdc53b41718ace28541f789f50b660e6444f40e382a22b7c56e82df0b2214dc2a185470e7a0604071873d03021a6c21e832f16c22d7c27084d30a1623842df40e385aa12d414b82a716c22d7c0f78a7302e2179421e84e105e62d6453685230d121a7c41285d50986038a2eac0030082193c2ea8421101e2d7a2eac4d3066e285407a85b3062a0aec2ea82d88ddf28544d4443d8e7a179421e884f119e0a8a0a8c54500c60b7c0a8869d0d360b5429b82890c811a6658e8aea8c83241446c876685131a7416f869b05aa1a245a882f7051205bc5af818904b226242b3415182a22d442c88a9488e70c541e64151942a05420f3c9050fcd05be5ae83d3171a0f320a8c59103ce150c2a3869916ae05443228b5902de190439e81a308e51a6638189e707de278448486990b222afc5ab469996aa068c02284eb02560b5c37981e502aa2d7a320c15316bd05465b0864102a21bbc5aa46418d322afc5aa41e78a8e14dc2a285430b22018c0f38afd16ad079e5ae864116ba0f4c5ab8b5f05e22afc5af8b550346138c0aa85770e7a032c16b81e7119e1c523afcb5d0ebe0bcc5af4611914618423afcb5d07da0f4a0d4c1a9032e21a229dcb610ec230443af418b80a6043a035c85f16ad018e0c5806b00c62d742c8853b16be09640aa8b570c6a21a45aa453b8a762afc5ab453b96aa068c29d88cf0e2914ee5ae8b570a762d5427582a303c22d4402488b2919f218c5ab48b390be18f435c453b93f20a8c5a843158a760c52151cb5509d60a8a434c85d1146212a405cafd15d51bbe55f8b568c8b2c6c575460196ae11ce55f8b54887b1cf42f288ae854701140f0418b80d606cc16f8af2828f0c9c322406b80c62d7434e869b00d612d40a38b5683130bdc0f7414795fa2a4a035c06b0b22018c2c3858d0a6e150c29f854716c2051c25c81890bca2d5c40f84eb16a9062623e873d087a2d7a0a3cb610d2a2d4c3448b510d3e2d745af818b0a762d5c57e82a3015202b40b885e508aa05040c486470902207c2368b5503ce297c14c814685472d5c5af8b6116ba11f43238003054605640aa8b5515d21de434e82df0d360b545ae881f154e2aec4468b59137e20bc351880b116611ca151c69d05be1a6c16a8b5d089e1cf417b81a316aa207c553888d16b226fc351880b08e5062e5af8b6116ba096422a844f0c8e0bdc001818b015a068c5aa8b5d16ae2bf455d874306262744417418b8006050434a8b530d122d445ae873d14e605c45ac846d16ae2bf40c587430dde09e41514147828e2db2239c5fd013a276c4d842a393a20b620c5c69f0d122d7457e8a9901ef0fbc31f406b8d122d440318b5d0a6e150c2a384c3098212bc035853b16be0a8c3448b510a761a7416f869b05aa12d407b89bf16b903de07b818b07de277432f82f711ba1d9a151cb6104b2038a035c06b159909660ac815516aa2d5c42e825795fa18aa0c5cb5d0e7e2bf45ab40f796ba27d430040e38e7a118c22a409380060b62035c2df0d2a) (ReplayFast.packedGroup 6 0x1e865b1874d16d622a238ec8ed111e2d4a258c9070c1225020e3c9f511fa27aa0e1c60312ce250a0e0cf7708ca3de20b4cb6312722ebc2ff41058ed22fb437a407580ea2d5a081cb691df20e840808103020a00040e384b1020a040c08083a11df22da40e38a1516c614e45ae81690386279c1f78b7b16ae21740e084e116bd070632f82e3038112c65ab8b5d16a22bf431e887109621a0c34382d50e1a1f8a258cb51142a2c3a139c7b106dd07065b48545020a040c5b18b5f09c222a4080853903de0e8477c81c7142a2d741f789f713de0d340e0886d0f5a1ec43d9857d11dd08d65ab86350c55070e4fa85de82d32d8c0b484e116bd05a650a8b630a8a0e840808103020a000426b850b02d22d842748235038623842858a150c12241c48183691281070e16a872b0ad10706082810302020e8477c8b69038e2d8c29c8b5f03de01d43b486f506362fb459141698a8a04140818b6316d2133c4548017002202ec000810107423be40e3853916ba2d7c0f78b750e6a12140e581c107ea1514082810309ae14e4080873516c62dd40f7850516d2133c45480bb00020e8477c81c716ba16fc34a8b53063e2d5c0e58afd10ba1c340b441c18e1e16fc34a8b5308da070c13281bf038205945ab870d02c5070e079831516ae2bf442e870d0c5505a600b80110c56058c1a3816904ca070c0df41c7927a28546c88f9916c6152c6dc85390a8a3b542588b5d0dce3b8c7918b551afe13ac18e84cf09ae07c46cc88a9034e142c6e28e0d0f421c3c5a88cf5008a2de42d68b531a161c7451b8107066a2ad46e18ddb1bae1e946f886dd0692386c1ed840b160e02ec34d8b7b0b3627ac74b86c310ea0da45af8f6703de2dd439a8eab0392071c5ab8dcb027e3adc6d18afd08de01d436587c50cee0574225862b04ee174c7018b611ef220e43eb8e170b6e2c2c1db87ed1d3e3acc33c8edf1de23c1478d8b3713123e047c886ad05f20bec4d385c90df619fc7c68f7d1ed62bec78b8f011dda3b747648ec1125e09ca5bdc3ef13ea2302583cae9160d2de60d281970d3a2bca5bbc00505b1036e5ac82b10482031c35140d981b2036c1a64b7596be07bc2708b7381a21cd21eec65307b9240e5ae86c313ea240c4f54b7196c613ac0d38624947328e45b04b6b89d62d525b4c545020a040c43f8b6309c22d7a5a7cb1d142a0e545798655169e29d25b3cb6102fe1d822efca150bbd2d960c0876090db01d443687af06352d6e04c8b02969f25e44d74b4d90ae21f44284b4b90fa215239dc713102e1eb439d472d8e5a1c1249ece25053a388a0f8c93d03e222b46cc41f183e236c2456cda31b4a2edc6c846858d0a22b2378cb5715fa18f403a885f0c551bae37586f105b12d26441875d10912cae180874096471384174834c8a3b2d842b5851c9273109c49c49d78356275a348cb5107da0114367468d80d60c82104c68d0d220b52102c209040a2db2564cb5715fa0c4a55acdad0e02082e6bf86c916aa36b46d7820b1b221a9253dcb5d13f61cfa53cc8b70ecd293e3058a4e93871b9c78b45af938616ba539c4a305b2235c4d94a6985ee0d52527c88f060d1eae50c89e08f4b1eac3d28df71bf237bc6f18bbd1bc11fae05d884a89cf139c52747e996462d7a2afcafd0abe11e422b8b5f01a2110c1e480a5150d1af635e8b608c87190c42546738ce61faa21bc4370fd5101621b87e8876f0edc202439f873e36c249ec1f11b651fae53c87ea881b29e47b842f585ea3c4c795440b881624f42068ea890f3102c752487588163a8a17ac2f514f510c67978430863717dc18d4571965615c45ac429d90ea2d5c43c829d16a121d65aa887516ad02ce01080b2946b2d4408d806b01e9227644e8b5691cb18d447248a191422d8a3afcaa90ebd087e2b5821e90ef0adc55a40af815e21da204c8890811275e05b8a3490572d8c5648ac314d2135a268c4d116c520a631a8828901f203c5b1478d865a20aa362cb610ad61b12190c00d064110a61988428833b01540ce442f885e275a24ac95d0cd2259c3c642759f123e2c13a84948857129c53941a9885606a252eca5d16b929965328b6286fb0df45b1439785ee0e5a364c6a90d912d1e4fc867d13cd20264048b50968b2d4c04c811096872bf45734b41963a2b9a59fc4330e812cf6386862a96771a2444188ca96732d8c24d8a2b89c2133a214c42914552cde796843080b3016439b44f989f2167a277cb5f09de120439a4b35909a0b4a599cb1d135d2cc62fa85f706992cbe3d887a6965b1c7c3834b2388a21cd403a84e50db12c7e07a8b9701d9108e211842505a520d6418883508460b4a58ac63514e92c3e4fc89e68d17030c06282d2817702ec3458b50961b2d4c0888b8902252c2e33987e894673a5c74f419d816e06745194b0987ce29f4302820b1b212bb657686e716b92c1e4ed834c960b05a40e14b0396a604445c585d695ff3c5c57dca7b1e520bd257cc09916b117465a9805b0ba122f645e8b58926f1ec449b4aed9e1a0f9478741238042007c6908d1f0272048c5a886e516a52ba650a870292bf3c144af843095af3b041c98ebe900b3afc5e88ec0885b20142164ad38e9a220c4284acd96c613ac56646179206185a566c75d09a524ae50a892a956f2d4c50f83dc9567212460188508def048437b8b509557)))) (q (q (ReplayFast.packedGroup 6 0x23c659088f098e7220c4244c719c021df262ecc5d05810ede77c8f0086330c641db48b391662d42637c6830d0e0b524a6c9550c062532636c6050d9531ae613860498d3372c53f4c6782aa1112632c72f0da9082e1058bee97eb3b2c5fa4c6196a2011432e8c6098c722344284c6181e20a4c4284439931210e262bc8f918ad317e08f8b5f082a2f642974c5d8efe380262dc44106ad31660af834a98af2f645d14a838c0a00145418216825334840948d1e97472d7c39a8ba308a127be4f78a1313d5315615b828e82af2d7c08e811f02ae11b2629c58312891dfe3768de28cd71dfc2084199833219aa628c2bd02152a466f18e01111e2a441a742539bee37e41a78253049e1b82627cdf71bf2094c1278440989b10347c046b980921ae2625c95d071e1044613877f8df61dfa5edc45317b611324c9c99314b52fee75f8ec111da2fea548c9a50c09055e0ad815688572a74215480597ea20145484c4981760a044244c479c360f6a622c85f109d310e6d68bee8343068420c4c418b2a369261fc635148530f67648bf498770114144437386d20dcc3614c398d4a181261bca8b16a530d651389ea8ef727d43bd4c338c0a375a37dc6050dbd172637d85c8985f1e0c24a8784985b3a847594c299d922fd47764c279b46369410b82e30f75309670b83b6984718146eb8dea983f1ab447f46ab8d561042252c4a5094e0b5a503c883140d052e0a588f8983b2574495420596aa153c5ec82050532078a3c6c055016e1e3241fc2ad06b119ae116883e897f19ac25f4c1b96c21c9c54e8764806b00ec01a40d981761a540878b5308da03645464c1785aa20a63298828982b1e0c3c2425f96ae18ec12f8312982726f452e4c1196a21b0c191813f08d904360868b52981f2bf45714c0d9bee20746fc48f191161b4a44ecb5710e223c444e82d8981701d42dc831a918f3afc4638ec0830f1cd42298aa9030d30265aa87ad0e261da252ac9bd14a915ce5b08725153a15ca54dcb550f6217c4330475195361d423e1cd911502181451d8b088c3b18744f647bb8f761f0c16c4c059bee3802601c2e305b1300657e8b569437158c50d4737806e1cda003c0070f0917b634385ed0d712ff654d82d897f7257416c4bf7942a27a24adc819102e20544ad82d88f1f1e3c2e44bd98a9e154c5b64b4794322d1a5d0c8d90b6501b60368646961336ec5d08b08866b2e846dd833494a336ec5d08a5088732f6421c47859daa1e1218ccba11b760c623e7ced50f9d174e76a85d2835b2e840d64007974236ec00346e3974236ec3714677974236ec33b4a8197422a02355cba11b761aaa53fcba11b7629fa53ecba11b7629f21f3cba107cd041e5d081068c0b36ec30245bd9b762e842de47a39b761e8a005cdbb0016371c6ef42fb97b20bea2e4cbd90b912fd676a8edc97e336ec6e24bef9b76370a5f5ced51dbd19b617082d2897f19b425f85828e6f013c39b48f7902e23da5f4c1550e79100e227818780ea18aa0abc45302ae113c0c38452874b36ec76a8ba1074a1e145ee840291ff2f643c888fe8efb1df41db4be796aa01140f0cb5502aa13dc0f043bd96a6287c1de4be58282037416b4be38ca22efa452cb4316ad08e611c88a497c313dc1a54bdd900a3aaa5eccbd916c23f545948fd697b33f542b88fd697ab37c436e4bd19156222442a496f8aae2aa44408c3115cd0a1e143896e903b20741298b58907f055441f473f96ba27e439f4bcf96c613ac43f4a6396b2378c6f78a62979310844544bc780d20b5a48fcf1b123d2f064c48f80977f241448382d497632a6c5af84e1176121a61f68868858b0fb41624bbd96be0bcc0f748a78356229a5ddc77f08212ee616b804102b12ede5af82f3176d01262fb804916a92ede2ab873497670bcc1aa42c580820d5a07dc687120e03ea159c2b3058a14ea5d8c55705e6106c39a4bad85e611325d4cdf7049e37e2541c2531b9637e46ea8a82974f2d4404883ed026d0b1e15881a7052602e42c8828e856b0ad4163853a974b2e845a98d0b146e0f9a4e0c76705a90f5e5d083d713812e8666e8cdf01750b066eb8deb111d0aae15582c10a752e7e43a8eb6923f2cdc48f46e59516043a1ebc3d7020e1b94685474796c6138420d8a648b8716642d945738b8630943a343519046135a030c2f705e615ca02ec06100ba0d425cecb5f05ae0bc42974b9b96a2046c4084b9990be1c525cbcebf0cd23b025c9cecd0cf23afc76088ed1d3e25741a78b91876e380470b44959d7e12547604b8f81760fbc1ca45738ae62d7249ec155089d0f4e1e580a107a510660be8418876f24f41db4411927a10421edc93d07b51ef649e87bc869324f41a443a5927a0e92003c93d000d100e49e8402971b2d7c2ab84150e69206e5a88a8d10352e2e5ae8afd0c7d2e264cc8b58970f13845b14a038a0e280a452ca1f114920465a8803f10212e163ac85ac97072d8c21384d297032d8c20984e309a5173650f85cc8bc714442f14b7f96aa01145304b7d8cf6217c42a49a39c0a1b7437689a296d3000c32344e589ca113c210c42116c52cbe1f789e2960f180c5974ab5905e2d5a4d0cb6309d6069c267499d96b226845ff899c934f2d6444182d50e52173a4c0cda30fa23692481c8d3137217e2477c98116ad23b675f89671d81223e7018dcb0dbd) (q (ReplayFast.packedGroup 6 0x2d5c03681a718f2021c5b088e116be2d542718b5715fa055c03684c50a1623041b989fb142a12c4512408796aa01b40d38b5718f22d5406c8b5f0836138c0ab806d034e131445480871df23a5c7068d7f063a07c46e58dd91b2236645ab839d0d4a2a146ea8df10dba311c43a800b0f4a101c2838eab1d6e1f142db850509fa2bf43738f991ece23045688f2313f60fac1fa8ee3142a27ac62b82550ba6241c0c98c1f05321f5c09d860516161b2c62e8b93184a2cb474f8f051d663c6c59b89890fe20c1c4828b570a0a13f457e850b100e14ac104870917d62e3c1a343079bc61edc7768a550f7228947808cf51a163de478b83a51f022bec3c3842d0225021e0ab8b5500da069c5af841b09c62d5c5ac80d9098a22a444184f1010e2acc5a84087834e131427188a90a1623044fd8a1513d614ac1838b6080db055c5aa8b5f0836138c28580d9099e18944848a1500da021c4b38b51008a114c4f583ef06ce0d2c3928b51008a2d7c20d850508322ce403d807701de04dc14c829b029a315a043cb5516be106c27180d9099e242450a860916a227e44f5406d82ae2d545af841b09c6036426789090c4a2854285896716a2011422989eb07de0d2c3928b5502ae03645af84e30836133c484892512ce2d440228a1513d60fbc1a5836718ee2d5c282841916720dec3f380bb16a62fac043865d062a0224294818700da2a92392cb6111c212c42e187250c3615a24b3c9f90d122fda492c0d916aa2d7c271841b099e242450a860916a227e44f5460981b22d7c20d815716aa138c31284cf142a2d64481890916ae142c022845309e227ac1f7834b12ce170c2cc88f7124a23644cb81150c12269a63cca5516a1114e5af8b5502b6114c06a81e498ef08bc1168b38860f2d2434d8c010c8a28fc52083068e132d5c40b87090edd28960ae869b13cd1066116841889e32d6444184f084132d4c3058a2507ba1c74333820898eb23845128a568eff1df43bf831898d70f6c20543dd91121d64455820907b91a16304868498b3229c2674c138c76304a62acf1708610e6e05c839a84732d4c4448a1f0471312e43c8eb6980b3c642184bff845e021a278cb590e46205c2784be3896624b4301899692e322ac4b845cf97fe173a548c6cb18b90c1e455830705a9259e3018967132d0c1e3048883060d103e54682d687c70f8c2074a5590be1aca498c7250ec9223e44188528a57220c61588070e5214ac3018935124a128c2c24807920a2a445df47b98d2a28645a389e716f62d423dbce97187a2fd475f8ec118961e0a375cb5317c62ada32ac88f180913c62e78bff11d5132669086eb1a3d12ee3db87b916dd10266108a54873b041c1eb8d0b19ea217c204415f987a057c4ae8ec087370a4c0cd8c5486cf13c462c4363820e1a92146ceb7050b3b34596418f9df21e1a0afceab1d2e30f40748ebf1d821b7c1c78c6a8277348409d8d1e81d330f45fa88ed0f060d3c5dd40d982ae2d545b184bb095e03642c384c30982063c1428b7b11821b0c02283eb02be14fc29b854718022e8c1ca86950d3a1a6c5a9828d16aa315c2318299047e03a40f1428d82ba2d82142c70f16a1044e7b68f7d1f261ab417c82fb0782172433f8f8d1f1e16dc7b2880681b3036450a81c681b32d8c5aa84bb095e1c3c06c8b5109822dec28883950d2a2d4c0c785870a02044c05d8b5f18ee142c26188c10d8601141f5820517462dd409f8b61164e28544708c1b135224c42cc809d00060e6c586839d07fa0fea06ccb630b222d545ab870f09822d445bd8c7716c2142c39784c9050a2d8c25d84af0e1e31dc2608b510b0e130c0c780d9142a071a142cc7313c61d641464157942a071a089c65516bd036634d8b5516f62d8428586c3050a2d5402286c30d2a2d4c05d836306ce0e0c0ab80d918f2044a142cb610e5e2c9c50a88e113d6070c3b28c75050a15d263cc09d16410a365b08b27162a0a3416a4c7796c612ec28584af098613040c7850909fa31dc50a81c698ef1c3c5aa8b5116f60e5434d8587118201141f58c570532078c10d8c75142a27aa63ac883120a2efc45587290f51315e62b8b5e98bf3c1c78d4c418f3a222c25f8996983f368c10d8da497e30b7c2df4a83845e2a0a5f5c119023a046c62f4a918b7e2c52541cb59057a1262378c5370de2113a447cde316b22a44541888e94f331046d147bb9b461eec6d24901881a2d7c7c085b71f221fd460f40bf8d1602fc5a98b4716a11a3600980150d191ef64808a788c830044007864088171ef420543498692102a3dfc7bd0f7d101e1a487be85f70bec20343e385f60f8a3e7cbeb0f9d2fbe5f58ef2965b2fac778439f873e2fc20f8c1f117e10f6e70e83da950b36bc5f742058aa6081244ec44b11391fa65d187e884bf097c5ae45ed8bda2d42163c22b058d24e649c8b628e971a5454240b3803e02ca14fc29d053d06662128198806b02dc01a431b8e962cb2058c075063502be05880ae8613238c184416380ea058a5f2c0a717c931a601f811b040e0144399441198d2104248fcf05123d128624f84a108d92f6e5ed8b5e907f2d4c545883f16d9195608e811f1516055c5ec849f1745169e5ac86551106169a0c5cb530236062a632c29d0526212a53fca7f08212c865ac8b271106319242ac88310a9090e35180830485) (ReplayFast.packedGroup 6 0x2b9a549c3d70d5236646218dd70b7a31745ab48ff9f221ab447f4a7f96aa272e3a689d8936319dc295477f8cee1dfa4c8c7eb07b525a66f18a7e92032d4c04d8c5091432d4c6858a37150121de5b184130a121352368c6490915085e10b870116a917be04e86d1021507a60f48a8d178d176e5a9805b10ee1b041ac44f596322b82109c2130cc10d0e27a834288a7114c5b145d195b62b742f74535872a27ac24fc9050b7d11467bc890116c10e1e5a880bb0d2a30dc191420d95fa04ea069c327041a2d5c0698421181d034e1068b570dae2d5c5af851101a616d440743618c8e0c0c23f40d381a61a245a840d381762d841068b5710ba2d7c069851108a202ec5b08b5710ba08345af8511070e2d640bf8b43132211c407e84750c02238c182871b16a6016c15e846d124a043c2ed8647162a289c04e809b000626c444884a315661d341b0445189c22b1436183830d2a2d4c5a1857101fa11b42e8835d08e10e1e1068b5715fa2d02106cb5f08360e1c5af841b16ae083405d85b5114108361068b5f08361444407438796a2225c450420d8a222d7c270841b041a0e1c29a84d6870f272c5a9815701a62d7c27086c307061d5c5ab885d08362dd423683650ba10e1624f8a8a841b2d5c42e8b5f083614442708ac5041a1edc26b420d82ae034c5af84e10d860e241c1851108362b141c38b5710ba272c106815701a62d7c27086c3070a0e0c288841b158a0e1c5ab885d13962d4c02d8173111a11440da838507120e0c5a9841b07f20d743a08891178a2dd42a785531526026c5538b5888a30d6408e846d16ea2f642c684d6841b13642c6859110a22234228838516a6016c5ec8bf7088225a41068ba517b52fde4928aa716b111465a9805b0a22114416b8925154e2d625e2cb5308da0b5c04a8b0288a325a422880cd174b03041004b7396e6113a4b4c0d501960802396c4b50e59256e4b4895a93972d7c20d869516ae16d445045d196a6016c2e88c6306b11bc643286f0912f1a2444b483f82fe2d62134ca1904d10196032820089bb174c3eb438789ba0e1c361449196c220fc4e54269892209a258ac19f04060802433c9d705a511de4338476940b24dc330460792ce181c1eb47318f621cc2256cafd0959034e19380d28c0f181c67a46d795fa1f1a09ac8650269034e3a680d28d032d840bf860081a7034c3878b50826b1a044254109826a042224bc2bd092d034e06986d716322d0c5ab46d781a61b5c2108c0f16ad1b5e58a86d716a6034c5b0851115ea2d5c57e8b43043e11c40758b5f01fa11b45028b5300b6144405d85db013622444074a058b6a228236bcb610a222d7c2098bc516ae29944034477940a1b5a084c10908ed2e4e471847096b7067c5c04af5826a04245ad46d795ea1b5a5adcb6102fe11ea58ac0d316b22c745a18b56956f2234581495b98c6042a429c8650cf6214a069c32701a514663da810489cf287c5df89e082e706d442840d381a6106c5af40d38e9a2adc5af8bc505d20bbc4ad859116ae21743db88510f72212c446869b162a139c0b985190ef21c340694b158b222d5c5538b5892b72d443448a15161d14c634a8c17054e2782117c69b162905ce44888a081a72d4c02d89250b0e163404d822f1606043408e811f08da256c06981730a622ffa28ccb53013608bc581846d049e1462273caa716ad034e5ac80d701a6139c0a3824d0a312c9650c86950e052ade2888b5f178a135a298c6a30a3214c406e80cf08a9274e5b08f790b6e274a448c1b711212ace27684d295272d4c5458b6d055a2c0a41fc48d092620fa548cb59057a296243dc87b10a129ae7cc86ac82eb05d43004a618ca626a252ccb590ad605fc35149ad96b215ac535497f90ba212a4b3c6c90e02310a4adc9f50c2e30d24acc8e3135124965a9811916b523b614e832281fb2d840ba848701f91c1e3908706918b144452c85e1112306c4169488f8836135a403c85d0f711fae6e58dd515222d5a3e3cae718622b8a3e0cb5302322d123dcc84b180e21423dbc2810fd51c9642f86f18d12212a319ceab0f9a1f1c75f8ec111da3adc4ae88750c66182670083da8a87150c378428d90ea0a32285c50b16c501b603686090a122d8a375cb5119ea2e92369c07514c118265b180970c11199e76687ce8c132d645b08b1b16ae2bf4573452b97761bb45ab44d196ae1b8c268450f8db63a5a268c6ed1775133e61d8b54898b106c473445388362ce220ccc57053203c21e0c95912b508e64418b530d2a182c33386eb04710e3e441829d10a109ae0e6826a86e72d8c24d89a086cf3754549430789461f041df42fb942e2c9444886d280db0bec0368b6285f72d6458e8c0115cd082648484d0840b25fc55b419385f60f0206cc9af184226b204bcb5f01b22d5420d84e300da21fc484820901b22d54036819f02ae2d7c284841b0326066459c84e310fe2424288832b16c2142c022845311c228544a588c513d618341f7834b071e19a404b8c7516a60af4102420992ce2d42102c06b08da175a0c9cb5500da2d7c06c84e3083621fc484819316b22d7c036850902ae03645aa84e3083621fc4848b610a22143c280819f0a16011422988e1142a2c9c4a589eb07de0d2c2cc8393183608145d1419396a227e43448bf6827712d4322408790be1a24447406d96aa))) (q (q (ReplayFast.packedGroup 6 0x27c054813710c61eda063c029018e2d741798b5e81c711b40af806305ae01ac40840c797be1644014816116a62954072815f0a8a14dc29f85470b0e16340638b610a0e051c0718591028e151c29f815f005203945ef8161018e2d842838b5305ee151429b8109030202ec57e808f02b205dc5ff8315011a18fc19381d482b32d6458e888316be1b54271809d0c461a3439c83150c7e20841f7804502b10426453880f16bd038e084847d0176141c10d808f00262bf402280e316be0d1417b864705e610f451a40e3808a13ac0478b5f0c46191c5dc848308da110402983eb01c61cca10dc8a709d620320eac441104d051e2c885470a7e057c01480e517be05840638b610a0e2d4c2a28715157e0c9c14e815709d60114566884918e622345ac81d5016a023c5ff8499013605dc58180d7028d07565ac815f0a7e151c453814b0546018c05481c981321a8a063cb1910162d7c5208a3f0b7e138c5a982f7008a0bcc17780f7114e22c45a480b5111a2d6404d8b030d460904063846c81ef1c5414e8abf15fa29545f381c900d611b41a380f71035058634a8a19170a16b42bc87ab12122b342838b6116322d7c1798b5d0a62202a0a5c70b10cd03962c88a5516a103462888327148902563ae84d2811f02544b0406f96be138c018c93d16bd00a603785910052132c25b815f0a8a14dc2a385870b1a2f7c0168a5516a224243f38b53093601ac01883ef0acd00c652a8b51008a2d7457e8031062a02242018b51008a2d7c5d181ef02c2073c0ea80f1070a07a2018cb5117fe1ce409b8b59013a047c44184190b0100b65af815503dd00a603789090b2229545a8815f0a6e2f7c072806f096e24242c88a5516a2057c2a285370b0e16345ef8429005200c4199802d02ae295450a837b0c36052c1bd8a1516a205bc46c85b312ae03442278825011d052e2df88ab16a205bc5af8ba301a2113c412881100ea073c14c83c30e66052c5b040e5808a0fb41a987e716a62d441f68b5f174607bc5ba813f02aa11b403580e50935067622c868c81cb023409b408f9022073c399406f8b2229545a8806f0c962b42037c59114aa2d440af85450a6e14fc2a385870b1a2f7c5ae8b7b072a1a6c0728b5f03de0554169821b16ba2bf40f7807504ee2dd45d18b5f0d2a2d4c05d8a5516a21d641e18b6109de120c18f8283062a01bc044808f08961dbc3ee829d0006188441788f704de22f40ce42838d2a2d4c5a88bff070e0e3c5ac421b977e159a0cec315011e112c3b7883905b20a0c1b7414988b21ce2072c59116ba29545a88b7b072a1a545a9869b017614dc2a385870b1a2f7c0d5819d0e6e1fd4072859114aa2d445ae8b7b120a159a072c5bf11562d4446084eb0d86052457e804516be2e8c0f78b750fba04fc03a846d07862d8447c829918220d1c04f807f080618ac10d80e510720dbc394845c8feb055c5ae47dd96be150c2718b61089e01d41e1464b8b2229545a8815f0a8a14dc5ef842902ae06ac47e87e716a62d4405b873702de0342214c5450a6e055c1f683cb07a610a2068cb5f1746138c0a0844f01a20b5c1e983ef0acd150e5af84e30a5d131e50a8a25186e2d8220ccb5109de2fac20c44039546100a237c3d30cbd10a6046806305a5057e2378b5702be151429b859114aa1fd45ef85910a6e15140af8b5708de150c5b0832b142a1d044718b2b08522d7452a8b5115a20fb447e859b0e060f4c2d989fd13e2254c4aa84c710ae0eec2be82d70fba26ca263c59100022f7c29b854502be2d5c237854316c20cac50a8b5d14aa2d4456888fd0c3622ac1f683cb062a10a43a088e30b662144325888b098d1fd60b78b508fbb0b9430744c780ea131a2a1c32b17be14dc2a2815f08de2d7450a8b790a860f4c1f783ed0b762d422a1cb5f09c6150c1ca870307de197a384c2d5096a05743ee8c208a8700042df869b148230d2237c15f05ce2d721dfc0b3049209445b6415f82be0ba45af41cb90fa222c1df41c98e2a2afc14e8a8c82bf0cac0af800109d62c642a18b5716a2202c5bd8a410b7e0e520afc017002a151429b8bdf16c213ac24d874102be118439a415f8a8a2d8421485910e1e2d4400b801502ae126c5bd8bdf186e33d41ca86951a162d4c51b87c31b223e642758ef90a6e383479185870b1a134c0af8545085228542c8870f16a2005c00a815709362dec29a8bdf186e1d641ca869516a61d04471804509d60d345c78b2b0d86300429b85f90d321ca448188830c96188c136836f10a207245ab885710c211bc3b7870911ee0c1c56381c282bf2d5c6f18b5919ea2d4434a88a116a628dc6858017002a126c02284eb069a0fac3618ad10dce3b8c74b83d70d5207c40d68a851bb6375c6f886dd188e21d41608c251d3e19e45968f051e36002c3d284071d563adc3e285d30fae2cdc21b8eb31ef22d846e5815f1dda3c0478b8afb081a3e043fa8113085a1e1c5af864b174613bc47c81cb04aa307c6bf83a4986f14245224c35984201d43254c218e5625c2143c8c9050e0b6260dc9e712f626ca603c29d10ba217c3488b5497ef2074059434387e20d0a5edcb630b222682467cb5107da022a1e6cb5d119e0f325d2cb5d014e233c5d249a39baa298c6f889a2978f060439786a2978b01fc04283cc974b029c04f83cc87ab0bcc1ea4ab38b22) (ReplayFast.packedGroup 6 0x1c5440f87b70d3616fc3cf84b50c2e00046208b6101fa0b4c3858a6f006e0162075cb510d1227fc1ca4055838e16440048b550e9a1bc45a885450a6e14fc2a385870b1a2f7c47e87e703f603ac56f8a1516f20dec30d80bb096a2d845af826f05a601540848b59057a2d9c36289ad11c603740fe40eb8b2200245aa874d0de207ec0e385450a6e14fc2a38bdf02122d6415e88fd16a2166c1bd83ed02e20f2c17b80eb142a23f456188e11632038c4a686590636183a075cb6116ce1b144d68a5901d60374041827683fb0c7c0ea41fb80122d5429f85470b2214240fd81fd16c20424351809d050728542d841c7942a071a0bacb6105ae191c0ba426f96ba0bac1f683ca83ab0e642eb41cb91fa28542cd88d911e61d9a0b0ca150af5057e78c8afa824b030429b8075177903de5af84b901ee2242084caa716ad037e18a879b0c55030600a8537177900562c8801516a200245aa86f10d1207545ef8161065e2b1200ac59100122d545ab885d0d6609bc0608bdf0a7e14dc2a2800916aa04245ab859102be075409282d7000611b400a806300d6058c0b582a5039621742c383ed00822b3c0b080f1062a14a414f862b0eda0b4c24d80df15b62c044e58282824b0bb40b7812507be050423f8b190cb10d0650a89ae85070b5c236804f06b2175c513809d135e14942d1427797fe0f3c1e582d3025a0b5c01b8a3484eb0d74399426f8a6e1514084815f04de029c04f83cc84df00245aa859116ae14fc2a3821a84af0fbc1ca421b90ba2b4c57c821c83ab04245ab81d50d12092c2c881d50d122d4405d84af0982130c0af80c116ae00245aa8109002a151429b854717be018c10d82d70e6e0b4c346809b154e2d62125cb51012216440048b550a8a14dc29f854707da0f3c04280a7043b2174569881f111a090210dc2ed02de050439a41d58b222d5c0048b5510ba1c520e5c74b16ad05862708b5e82bf00245aa8b570e962d4a060c53f018216440048b5516ae151c0678aba82b32d7c1798b7482272c745bc8a1505be018c1f285f9135e23644a74109822604220a3c25716ad044e46c89050ece262c2b3410980122d542c88109115e044c425885d16ad044e41b8395131e26343154109802a00245aa853f0a8e16442c386890d2a1a6c2df8b5116a6228c16f870503022d5c42e8afd101621440ce87ff05a62d6411f80cf0fc6123c0b18315049605ac152829f16a20fb401d86ce802b1644084811302120052089c6b316a100562c8800916aa1d34173801700020054428884b0d3a1a6c4b887770ed21bd405884ed17da0fb424d834c821300245aa879a81ef0bac227400980122d5a04ac0950b590396306894081c71a7434d80cb896a18a416a40c7813e2e92014c091026d002650a859101ca031c50a859101c614d452a8b510012011427580cb103e2de401482f702be151429b854717be03dc50a859101c614d41f78a5516a20114065881f02be14fc2a380bb172a01ac421821d01da018c4688315013e02a453a823e81ef03dc1f78b51008a13ac08483ef16a213ac50a82f70b7e277446c87670b662d7c0a3862315ba0b2c17981370cba31845ae831504f218ac3b8875d13ee1d0c251859900ea000c3018963104e29b44a0832d011e2b1c169881515410426421832f116204ac40d40f796c22d7c17782f316ba2bf40ae82dd0d36229c07b40e596a616b40f3860b07b9038e27580cb0b2229545a88b7900520bdc29b8bdf035e07145c2875916a63124428829d0e122d8407183ef17862d745c58347028d038e5b0875918922d442758c61028d0026065859114aa031c5bc8a15005214dc5ef8b2502ae166c47e870313fa2d4c5ae83ef0c3602ec00481c50eb2214414e870916c2038a004c0bb11fa2d4450a82f70b7e2a7c46c8a9716c216cc56e8adf16be138c178862308da04dc18a8091173a0eec00440e396a214dc5ef8b5f09c60bc4311846d1012038a004c771097e2b1c00440cb8052032c0ab8b5d05e62d7a065c59114aa223460c888311122d4c0728b51018e2de4014815f0a8a161c2c68bdf1d2e032c0d7810902b22d8458c88e1158612d42f34109835e29545a8804509d622245a9806b19ea0f5c3548d0b146e06b44418de316b207c40058b791d560bdc7068f2302120fbc5e183eb06820cdc5ae8ee317163afc7cc8afd0dce0c541a3815d098e17f45ff829916c23de46c883351372229c6e5827511421b7c5c18dd9150a13f43d28a63058209542038c47184a2eec3e688751d3e1abc3c185d30cf203a43c28b2d1dda1e543ed8f071e3a3c5c59b8afb086e10343f68f81022610b477c87868213306452a82f70cba03d4425831516be0bcc5ae8b8b15fa27dc4ee874304f2072c2518abd0c060582065c59114aa2d440af888916a6223460c888301ca01ac5ac888b10fa031c5bc8a1500520bdc2a2853717be14d41f78109062a07545ef85910a6e00a452a888916a613ac5a8853f0a8e2d7c177846d02b6115406580dd122d075632e884b0b7e277446c85b30ece0b2c5af8add05e61d0c13c8b5d1376128c4fb866e82c3258c4cb415989d600a429b8bdf028f2d7c31182ef08d904261f78b51008a13ac0358bff026e03bc51a849b0abe1d3c632869b02ba188c5b040e596b22d4450a853f0a8e0b7c0318535023202641f782410d46)) (q (ReplayFast.packedGroup 6 0x2d740048b550e1e2d442a285370f1a015418a8017006e2d640498bff014a0b4a075ca150bf100de00a8b5d00122d542c88017169e1d4c4bf8b56802f00545ae8bdf0e1e2d443c685450a7e151c05d80eb011e00dc4718016806f005c4708b610ec205ec01b401780aa0c542c8801516ba00245aa870f01762d44075811906460a7400b8a15163a17e44d4898312f21a6429a826d0ea621443f7848e81d7164400b869b01761a7402a8315002a2d745ef800916aa1c3c5a8878d0a8a14fc2a385870b1a018c07b888d01d6238c50a8b1d0bf226a45af898312f2027409d85350e722d843a982d3060221440ba829d01fd03ae5ef85910b1a161c2a3853f0a8a00245aa801516ba015400b806301ee0ab4446869b01761a7418a870f16a21e345af80eb16a200245aa853f0b22161c2c68bdf11c223645b0861f114604c4476885081ff046c19140f7862a1c3c07b88e311c22d8430f8b5f090612041c3829d15a503de34d80bb0d3a1c3c5a8878d01d61a6c34a80bb0d3a0c543c68a15163a26cc4d48b5f1306027409d873916c20b4c1808175023601442eb40eb96be2c7450a8315136626a44c18979013a04ec2b3873916c22424336403785a6126c01b40178b22015418a8017002a2d745ef80090e1e2d443c685450a6e161c2c68b5917fe024c169800100b21c3c2df82df16a22d645ff849b0f1a0b4c03a869501762d540698b5f09c20ba439a874116ea049c2368323053a2d5c0b1877902da05ac5fb83ff054a0b5c14f8051032a0fec087409396b20af429f854700c605e40e440558b2200545ae800916aa14dc02a801516ba00245aa853701ee00545ae800916aa1c3c5a8878d0a8a151c04980ff002a2d743878b51002e1514075875f16ad03ae2c8801516ba00245aa809305ee14fc2a38b57062621740a8881d0c561c3406580e3022a22bc04e80ea81ff2d845ab885d15fa18ac03a81a905a601ac04740f783de01d4050cb5710ba051a049c2f70b2200545ae8bdf00122d543878b510f1a005c2a2853f00c60b4c16e809301421c3c5a8875f16ad02865ab885d02a218ac38680ca81272d743878b5105ee024c5ae870f16a22d7c177817500820bdc050875f16ad02865a8811b000601ac5ae863f07de03c414e82790945024e3a1875f16ad005e2c8801516ba2f7c0048b550e1e2d443c685370a7e005c18a80a100c6024c00b83150b2200545ae800916aa14dc02a409385a60b745ab885d0a52054457e8b5f04f201d438681ef05ee04b43a180cb13aa2744049817480ab00045ab80a510ba16fc3868146802f164400a8b5d00122d543878b510a8a14dc2a3801700aa029400b801516ba1c3c5a8878d0a7e151c16982df00c6029c0428b4f117903ae3f788bc814b00045ab885d02a22bf430c82d5046a01d402ccb5f05d207ba02ac0b500a9005e00a8b5d002e2bf45ab40178a8e151400a8b5d17be00245aa85910176015434d869d0e1e2d443c6853f002e02ec5a88119014e021419188bd053a2b4a00bc06302ba2d8450a82d300b2005c5484059813a13a44df8b61135e16142848b92806f00dc3a040558e72052404e89bf0681005e00b803785d22d7a00bc2d309361d0447189bf0bf100560048b550a8a14dc29f85470b1a2f7c0928add002a1a7434480bb0d2a1a6c25a8b5116c20fb40578b5f177a056456c82f309c20f541e58b9d014e02941ec808501a622f458683fb0226030200ac12515ba00245aa8537015e0164031805507da1e340928adf0a8a14dc5ef801505ba0b4c24d82e70e820f2c4718a151835005602c8063002a01541f681250a6e2f7c00b803700122d542c8815116ad00de25a8b6116be05642708037173a0cac0208a3481830ff40b58162815f037c03a8bbc80b301541f685450a6e030402a80910f1a049456f85450a7e151c5ef839512f601640538085117a1a34089832f142a0b4c4d980af16bd03061e982f316bd02be471884c80b30fb42a2853707aa2d7a02acb510b2200245aa88650d6500de2708b00802f164429b854500122d540928bdf0e1e005c3788755112e12d43088b6116be0a9c28482f309c2278c26983ef09360f4c031401790ca2b7416e861116be2ef4153807513c6054c18a862a802b005450a8702802b2d5c00b85450d122d440468bff16b2151c05d8321013a0674047869d05ba00245aa85370a7e161c2c68bdf006e151c00b868916a206742a2808d17fe0b7405d8321013a023c0048b550a7e2f7c03a801515ba01d45ac885d00aa123a01bc0590d3a2d645af809d096a02bc51389a9006e238c5b28772815f1a7425a8b610a122d645af809d0d122d4434a80bb015e2d8408f80ff0236124453740af80aa1dac3b9888d03020d6423a805102e9016606086990e1a1f6416a87730302285428989a911c61d8202ac69d096a2d7c50a803796c226a429288e311ee2da430f401780122d5401b80550d3a1a2434d805916ae0b7c2df80eb002e003c29f8bdf015e01d400a80a9147e18045af8443085102be34d869d0a8e2f7c0a781a916b22d8425a813b0fbe030202ccb5710ba016403a801515ba18aa02cc0630362151c5ef81a90e7a2d8405784b51016092a02aca150e0500de0048b550a6e14fc2c88bdf00aa0c543cd81250aaa2b74048831301be2d5c03a870d02a20bf407b8b5f0e9a) (ReplayFast.packedGroup 6 0x2d4c5a8811f0222050c32d424987fe09441248502848f164412383ff16862d5a261cb5d07da00a2260c20305ae056c02281ea897f081c028811b007e15b439944bd81761644416868916a112de34a8b5f096e12f411982310b22069c22944bd896e16445a9839b0d122d4225bc69b0d3a12d427a44af921223f424cc4eb008a04aa161c74305860c54077441596c215ac20a8a98892309bc52d44838d3a06940cb8af287032c6457040e9987a03a44ae8ebe82170e04085437f87da12f2085c37f0215120657d818f831e3c6223dc42111d22d7a204c64f137a2c742048b3288f32d7c20a81a888ef278451889eb01760fbc01441a996be0b5c32381a888b306040bf86d4822b126c08a444b96c6142421384d48887034c5aa443f8c162b0c28b443d857a016c100443996be138c20b402996a211b401482d6885b00845b0817f15ea11d410f8aa90a8510a619688588833067c51741fd87ae07f2206ca5116122d52201c50511f10ffe2b88b2916c10ff653d82f706990fae5aa803d15190f765ae81cd03b2128c3a143d583ba076451b84c916a50f3e20d8b5e8507027414143cd80d61a2c3928b50873f0e7c6d181f1063a35fc6be8bb51b4906fe5aa8757037d0ee65ae8b5107da2832025cb550bee012a053c79f014d0e6648588bf121a28121c3c77f16ad0e160d28c2086330c641b0ca7d15250d760d2872c802f29f400b434b918a2d8a1a3c3dd16a50d1661b8b62868714245ad43418eb61a12192cc1316b90c6e56088f0862722145be430595562d6207fc3a301fd033e19280ce86031d641e1408f816a023a17fc29b068503460688b6285cf2d642e7877485c322342f742ad957211da153c33313ad06760ce8f0c854b259c1054277803a006410b426f8046007c10b426d95522bf423c8b5d17ae2eb2127cb5f1ece10e2126c2bd0772224a125ca3f16c108fe56186e916c102265a88119011204da11ac62d0da108765b185e1175e135a033c4e100cd086e2708a6484270b9438b41fd8f86024a0fdcb19136507be4848b8710fd0726451897e838f2d8423f8bab08f5029e43e879d18a5027e3e8866080ff027c03f823c810b029c042823c83530bc45d1419d9e1e2bb417f4195833e2d520c4cb5f062a0244323818682df110c0ad843f02de0f4c543417b83a2073c077417196be104c47c857682d704644044149840e084a0a3c0a7010a091a09dc041069504c6236824d151504b634a8a1f13c1049e5aa84eb099d04965b181b1086a0d6a08acb6309c2106c43f4109967e0b4a07fc08d17fd03de50a8b1911c2261206ec4e11765033e18282e0815f3c1c3f28b0b0fda1ff40c9878f0d5a3e447c08989166e0edc78e40a598861c0410540939b222d546be87011871020e27e85051515018e4e289cd16dd01762e382d480232c6c572400980122d542c8801116a61a5455f8b5680b31b9c772401596c20d8416b40118b2200245aa8011157e2d5a008c69b00122d543a68011002a0f0c5df80e300b21a740ae89870acd005602c801500222b0c34e869b096a00245aa874d0a6e01d402e87070e562c1c50a88e11632128c4d9405d8312038a02cc69d0d36004425a812516b900460088b5d0d122d440048b550a6e0fb45ab8059024a2b7405740598b2200245aa8aa716b201640318b5d16c21a245a885450a6e14fc2a38bdf0796017413b8177047e037423e84af019d01761758b5e80b32d742c8868916a200245aa85450a6e14fc2a38091079e029c042821d16ad00465b085910d122d4405d800916aa151429b853f0a8e00440478b5710ba2a9c40f821b103a2d6444680830d461de40be80750e26016408482d28023164470680091afa00546c88b550e021a2467a86951a162d4451b8a51002e055c74b8e9f17be14dc2a2831d03e236646218ddb1bae37c436e8c4710f219e400587a508163ae43e287cf16c2029403185470a7e024c07b8b591bc610443578a150dce3de405d8f2316be3d9c27085b7019e044c08d805d0b221a245a88bdf0a6e2d845af84e10a8e14fc0048b55002a1a5403180f7019e044c08d8b59142a02ec008803b0212013c0878115146a2d5c18a87130141017602082d315962c8c1748ee300ba2cb408787db1f32045458587ed01fd04563d6869501761d341f787930a6a1c7c18d836f15be22340ea8933126a1e9a089cb5f05ae0bbc29741099ef22d845af85b71ece3c8c37385911c1a00246be831d03e22d5400a87011b2236646218ddb0d122d4451b8cf50d2a342c5288dd71be21b74623801710f2055c74b8e9f0cf2002c3d2840b1d721f143e780a500762b2c7718b2d0fb62c2c3f68bdf0a8e14fc29b84e1019e378c20886af1f3203fa067cb5f16b2121c0bb8455019e08fa07fcb6116be16dc7b38f7914b630f47768f071e362cdc4c48f811f221ab417c81930b9219fc4e98f6b15f63c5c77c8f0081ef2a9c5ab40938d122d440498b59154e2d5a049c09b17fe2d5c346821d062a217457e80a104f20c4c03a824f012502962c8868916a202ec0048b550a8a14dc29f854717be2d5c42e8afd154e207c5ac888d014a22345ac808f0132126c2f286a2814b018c24d809b09322ffc3468177062a14a413c8075012707bc53682f70006128c3a1405596a2010408d80f0806f31745ab40179526309200ac591002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e415889248c5b24244f4440f96aa24dc3a6885d13b20b642f985270cc201d4276844e85db2d5417684eb081d18a602380450db1063e7728795031d054e0a989408c4f23f45f146218c7620644de86748c3f201461e46198012109c2a64611987a2fd45ee87828c1f0fd414d84f88c17119422b4601845629545ab45fd8a422d522fcc75916f908165a9868f0ca208122efc90f123a251201dc32d0c8200ec597860d069a177c1ab45f78dfe239a2f7cb510d1222ca2f3c51b18622d0a24acd211a3e048c37b84948bcb2d7c17984e108262dcc29784410589178e05d80bd109117860f68ab48b530ac428383f90ade16a2051cb53168a0264051416996c60c9c0b444b7931212da2e7c5cf1afe21c45ab45df92ae25122e7c2a507ae33cc35a86a71432279a2e6cd910e020b422e5c9a3188d16c66e589a2812b2dac04a4585813a16122d6c4fd0a0a2db22d1cb5f0826189a2cfca1f14e107f60fe86de8b2b216c4358b6e8427084c0ce43359a162d4c5a88a37066912c64708ac30961163647086ee86072d841818485038d161e3e287c917ba3ada2c0c60b15861d644558a1f11b62efc4a0457b9586293a2bcc3d70d4915c63448c448abf2d8c27584d28aab195461242d19b32310a167c2d105920b3c5b7454996a201141f688cf0de5151e19587408a07142c2814543910622d223cc32d10d10b0e5ae85fd13f60b0a178c021004600745af855708f104ae078812b05e114fe58c8aea8a77041c1eb8d0b0b9a33d229bc74d0eba2e045aa41e981e2022c0f44531908a2782296c5bf06f5132650a88d9135110fe6f78e04883f1c8c39d42ff93020bfa20ec63114850d1e484832714ad09f61f789e684d32d4c50c888918ea08143058907120a194c1a3843f05a907fe4ff85de82a707fc4a5413396a6221432b8268818b28542e540c38dce265205fc885102502f60128b5e80f7108427a84c880e3372c1c3402584fa108405d8025017a01ec03880c316a22d4c50c8b4713ce2d740998152804b09f405f827d017628643d58b2513ce24241f7802516c502fe5a980c50dfe2d8a012c41d083e1bfc05f8025151e2d721a7cba90dc20d3a294cb6106421cd213ec27d121202ec1bd45258a161352099caa90aae2b8a076c133012203b2290c3ed008a20ea26cc4e10a2213621f0cb5d0ab60f841e44281896a0e0213ec28104fa123218cc40d1b961b7c1eb82a50fd62d5c3be8319181a0d3c002821689272cf45ab448d94562d8a228cef90dce3c0478d8f17166e2bec21b8450863f0c7c24684931515145e5a988890d2a08121a0c2d511f60d02289cda51b4637dc6fc8c0d10661652281c21d12d61782101c2d7040600fc14444ef8012112a274c3331775133e27a8b60899322545b040e99d6630f40748ec089870c9c2f14333981a0cca260c9090fcd12f63d085ac896f3e043f888fe87d713842a4403d96aa00f41f586f303c5129623e83ff15c1128620b8251004200a21f4c0bb13c10f0e4828160875306ac1968a2886cf2d8c270888e86671bb41a78b5900062ea416b4321953a24c2187cb630e162332051c0a304790bfe3e58c03042d0bc604586fd113d0bae2508a8a85732d5c6e58366852b0a542cf42a985aa23644e0423796b21ca444188f705cd05ee5a88119174d045e38b80030339023e25188d301d500e65af82f1090a061a016c02d011e2d6458e803916c212dc34a868915c22d4c5a88b4108420a4c554843903520244348408f807212dc42080bb0d2a1a245a98b5107da2d445b081a716be138c209841700520084178848504a206242bb855d0ab604dc0bd808309aa071c2c781170a5a2a2a016c689005a2d44163869516a500b601c8b61084e164425b80bb034e2d7c21c84e30aae0944010868916a20a4c17f802d147a1a54198833316a60c3c014828f07d20ae4154899b02e22e340aa83a9011e052a016cb5f0b2204444228847034e08fc4ce803916c2109c5af8557096e138c12882e3034e164411f829301761a2450a820917c600b201cc0390b221a6c34e84c6807312f414980bb09861a24016803907e6166a01ccb5f0982130c20d84e3034e00e41188be902aa06042bb8469156100e605d84bd0526130c344802d16be130427184b71082211c0d384a505ee0bac5ab823705b600e41e1869b153d08de22282d3061e0c841478639013a08dc59044a596be106c2ab84e31632113c5d18b5700ea0c042528039088a202c0b744a596be106c05d80ef01160624252853b11ba16fa263c4b509e900b65af855709c60fb402282f3005a10a422444c389ea130651f8a410b7d12f63448b5087871cac1e185210da512de34480bb16a20a4c4128810885b1bfc50542af896616ca088c1a7096e2d845af84e3022221da128c417035109265548557168104460888b590b22092458e88a484932d7425b8b6116be104c271841704ce02ec344869516a62e6c2c8811116b20d0c4848b41155206a40108a1508ed091e1ff889a822312dc0d3811104f62d7c5b084e310ed050e2718876822312dc5b081a716be138c43b84b716c22d7c20982af0a12069c34a868916a62d4425f842d0d122d441338b5f09c6069c260868916a21a545a980bb003e130c344869501762d4c04c84b7097a2d7c1338b570b1e162c5b0841302fe0abc5a182470492) (q (ReplayFast.packedGroup 6 0x37621cdc39f1bb5002e1cf800a83e307c46ec439983e2376a1c3c1f100150dce20686ca86c3103436f4359881a375a1a5c3d70d910d261eb86a8820f041c36440a79116029a101c3270bc9066e0cd820280e30d84038434387322d520b9c1b902e5082e1058b62868317dc5b1433f864e136208ac11516c50aa65df82a884db09b45af433d86c20e1a07bca4101ed0cee2628b62866b13bc5b1432189862d8a0b5c16b16a1023e0f6808e863f0c845b0431395622d82188cb1f16a10bb632786208593286453042c186862d8a152c1d30bc1029649489270db1024e70683d70d5207c45a98d0b059228dc052831101260d246238401081a2a9c6bf424b96a6342c51b85bc845323f452540938622024a105c1b508b502ce04280b2806f00dc52a803704161d341ce86a903e2383467a8807154e0b241ac80a50125082e01b8e0d1afe0c740f8800b1b9637643d28349188e268c10583d714aa33d2077c7a508a901a6045806905da316a049c349083a311a01bc03716a60c4c74b871a80770cac4cc403796c600dc01d840701720c4c74b858f0b1621741338229179a0cec19e833f012603c40778315065e108434e869b096a2d8418f8186845308a401d8421080e0c4c74b82a508420d14125834516c2171c47e852c854b0a9434e869b096a2d845af850909c22992152c3131d2e101c29d86a903e235f415283110e96217438085431bc6107420583db0582181404986ea845336441cf840706263a5c3a58d0b020e1aa42e6831101260cd42008c6b0e96342c08386a90b9a1faa049c9ff0d120e5201bc3131d2e101c01d8037012635f418e81f10e96342c08382a51bb60c4421088fd0e022d8c0da85b106b6102c284899116c218142e38a3f0dd627fc3098340812710841cd885d16c62f3c3c681110656150c5c44037880e00dc5b18d91073e00ec210840701720a4c0d3874d10ba1d2c68581070d5217341888ddb0b62102c4c883350d122cec3218b59044e08a41b940379b220e7c3808a371afa0c742e683110e96342c08380930802375c20583db058200dc6f1834b0b790ae662383488077101c6e5843f06263a5c5b187a316be1d2c68581070d5207c46ec87a5093e00ec35485cd07361e342078b59044e08a424d86ff179d00ee4d18c6b16c6069c149804510ba13846e580b91baa0ae416387190a36089c1148b5d09360fb4179802d06ae150c6f18deb1c02313c50a88fd105600ec216449f9b961e8c3a58d0b020e1aa40f88dd90f4a21743a682fd0e0235f41528dd51346102c1ed87eb0c0a024c37585f516761a244ff8de3117237ac3c08e010cc219944888aaf0d1227b450e8a130b2a2d2c30e44558b960d2221fc26706263a5c5b185910a362d745af888105e60fb427080b909ea01ec5b08b7311fa2b540b58055173910766ed8a62880f0c4c74b871b1a1628dc1898e97018a35fc18e81f1020e082c1888b5519ea2c243f5840118d50c4e21f8b551afe0c740f8840716ae11543df843f1afe0c740f88dcb1bb2268c10581071a160f5c67a867b11060c4c2fc875b0839101e5ac8de306b2101c3df8e0d16ae127c6bf831d03e2372c6ec449f94c637bc1058e05020e0f5c5d48c0d0a26342c67a8c431112173c33d8d991b22066c5b184eb04060dac3ad8759093e19f450f827c893f287c257859f0d2d115621f8d7f063a07c400587a51b96376220eca1f083a1a5a21fc43f16ae115220ec3d719ea041c20e8d0a88ab07c435481070e96342a21fc00b1b9637643d287bf13462d5c21f8b570e96342a21fc1070d520a940528d7d0e960b2467a8a150e1e2d7434489e508aa10fc5b144558d12278221fc04512122b2c5af4419820e1aa2207c85d054a35f43a6811110a910066ed8dd717a90ee65ac8de10dda10fa1cbc119012203e21a7cc0d04ee26041a7438d90ba150c2e38b1b0b7e003451f8ae0870b0bbc361435980161e946e58dd886972cec67a43118016376c3d242c996a6342c51b81ac857f2d84209830283f723840fd419581a6065213fc7590d99093e33b852a82973d9c3ed8b0b12be093a082c10516a90036006868916a103de3958ab081c71d343ae88e716a900365b18b1916be106c13f800d16f21a6c34480f7142a19640718535057e25d45ae855712ea0b2417b8b5702ba2bdc207839707721004507400d96be2d8c271827f08362384004800d16321a5434d869d142a19642df849f01c62d4c25a800105ee229c292865502ba25f40378b5d05a6052c1f68429129624542cd427f96c62d7c20d88e1001a2c6405d81af038a290434a8a150caa09fc20d800903de159c16f8a150cb2163404e841b001207bc0d281af02ba25dc24d831084ff2b0c45583850e562ac403a8a2d091209fc2ba8455160e1752188c1a5035e057420d88e100120d64561825b06222d543a9834b16a6016c5ae8103109a0ddc3cd895a84b7054c12d43599482106c004872106b206e428185fb07190d663908a4108360024383870516aa09fc27184190ba107561ac8a2703a91956554853e8a5714ac4b4465185e621a2322cb5d0a421e6c5aa437f96a6016c480400d801a2d7434e8b1905ba12d44058b56801b0b7434e84b50d2a2d4c07f8b590c8a02340068013088a0dfc5ab464b8f2a270a027cb5305ae11b4027810e8c7f002436b463b96a6) (ReplayFast.packedGroup 6 0x3b941424561987a10b2114c6890451133e05d80bd10950a362ad873481fb03f400a404d925e0a32025c04d0095132624883591bd510966f18deb084a0f5a1e9c2f30aae0f4a25bcb5d07da023412f418f9896063a248cb91069e0e7a1b2cde306ca2d62228ce9708a110c674f843088a3114407487cb0df5114674b8eb301d230f424886fa815f30cc057443f986631b20fac3df042d07ce0fa81f28863101c21f43659b9623d41b244299bc637ac5ac860907ae0d3c212cdcb0df50d961cf834f17210d065b184270d410be6195886e85c32d8c20d8a0885b714245c1406f96be0bcc214806e851b24ec7608eab05190ab6212803083e707cc24e42a98b923e6433f425f96ba0bcc2ab83ca848702f470641ab9a16041c6e58dd51bd62d5c5a9831918e204a412940db8456036a04ccb53013204642eb402b86c22eec74b8c1509220e92013c1bd0056009c5ab81ab16aa21742c341c5982a2ea46068b96836f298c4d18aa71b99063e1c5828482ef1c0461981358e0238345ab8aa71bc602be6f5839e809f01d4082403388c6090a013c1bd03562d543ae80270d121c4409a8bbf14ed009e0d58d7d063a2d540db85cd07321c046c88cf50af230cc5ea800b0f4a06f47068c4708162d44015802700661d74027880716ad013e5a98d0b146e2d8467a800916be2d543808e0d1afa005c206804f1112184c75084070bb20df46be8b551112184c5af8a15015e055c381859b16ba20e42ab80a500ea2ef2057c70119ea383400b8ea11d563acc4418de311122d4c7918b5100122d7c5b085b71ef23d9c74b8acb09c2187c5ae8ee3105610b477686e71e0e1f6c78d8b0b166e1fb44c48f811f222d5c6e5885d0e2a2bf405783ef13ba237c44f8c1d06660e940c78afb1ed6274c35d82f9032617247cc867e815f372c7718eab1e463d9c5af825f1f321ab417c81930b9219fc4e98f6b15f6063c60a849511de2fea027c81f16ad00ae79181bd0eba133c70681ab16aa06dc6be831d0b9a0e645698a63188e0ae46c885611a161c043788cf516a62d4451b8017081a184c75084070bb23f0c013803305b62d7c02781bd0eba133c425802b0b7e06ac3ae8b550b3602943868b56809f3a5c56586af0c2210b41a08f9908a100be47185b2805706f470681ab16aa06dc6be831d0b9a0e642678ad314c6311c15c8d910eba158468587010de233d45a98b51146e005c2068b590c263a8420385d910a23f0c017802b004e00cc0bb8421147e0a5c5b08f7916be3d9c7cc85b7038a241443e888b015e0afc02783650f26055c30e8b5c809f22344928b5305c2013c2be84c8815f1b6c5b085b71f863aac7598c3d085a28542d982ad1dca3bb479180ae838b3a5c56586af0c222d74771842d1dda3c1c3f28ef90dce10c20bbc1c5037a38340d58b55036e35f418e85cd0732133c5698a63188e0ae46c8875d0ac2342c38086f119ea2d4c5a88a37002e10343098ea1080e1764425869b1f8600bc01982db02ee3aac75984b70db63e6461e840f06820aa45af8b610b6e3d9c45b8ee51dda3c8c05744b780662b8c01384b715fa2d5a218cf011e363c5c218457d87fe2a62156c95312a20ab42c1857d15de2b9a30ec4e106af0bcc1ab417795c62aa40e285610de22d44425869b10a222345698b59124a0d0446c82a905ee05dc5b087bd04062d720bbcb5f16c2141c0bb84e107121b0a25bcb5f16ba2b2c5478b5107de1a241ca44318862101425b42bf96c2141c15f44cf83562d5442e8b56892f108420984ce8683131c34d884a83471a543664013892e2d62007cb630026003c0d18340895b12b45ae4241911a220c12040b7801a1f1a027cb53016e013a1edce9f07b5184e5a88b53146e33d46858e0d16aa1c046be8b5708222a9c6f1433f88360cfa303cb510dee18dc35b45fb8bf62d52302c74d140d17ee42e8a7e89db13b443b44958af21bec5dd8eab182a12541d2422993fe08a22fccea10d5d06ce00681b3038a2bca2d5cb1b0b55063e325818e8bef0fbc4f445e586c21bec0918a788bc32d7404683c88bb3199c2e7841c8bab0d2c2e68d7e893f364424f40af9ef202ba2e8c2ff0df510fe142843f0b9f2f7475945cb96a6026c02d846d016a17622dec6950f5516c627080dd04320fbc35c406f85a61bfc037438587060e122cfc50b14c9086e2098507064e086a252c76b0f2e1dca20ac07516be155c5de417796c2104c15f864705ae05dc20a84a4826b06bc0d981348b2b2d843b2831f17f90d2e1a58c43150a22b42bc44519dc62d747768f070fca1142089c62302250e7e6e58b5717220e7c3768de30df5163650a825a8b0f003438a409f8be6027a2bacc431492041a151c6fb14920d82093cb610a0e071a066c127019a0a8a29dc1070c0e342a25dcb5910de2a42221cb630a120492068cb6301a2110a217c55f085e229a183c9bb09760c1a295c39914c5140e3ad86cc89df15e437d43c1878223da26cca1513c1131650a862689872d8c2758c58895f00344244107820e310c54288ad06c5127e20c8d99150a17346bf836288ab0d6461987011afd03be3d180ee85730e1c1cc87a514c60ae20d6c419035910fe7678b2c885b3b3c5f7441d9d9e1f3a207cecd17dd103643c8586880f21e475c440190ea161a1edc8751d710f5e70183da873f380c612439d873e))) (q (q (ReplayFast.packedGroup 6 0x144402d8b610e9a09342678925060605fc58a815110a21c5434d80011122172c040848709721e040278576813f24941818b6116a6016c07e864705ae0ffc2b281c7041e238c311400180020b5438687810209020642e8b5316c214443a684cf16be0fc4181824d06fe172c04d83f907ee2a642438b030aca071c08e836d06a101965b08b5300a2016c5b1851110ba2d7c5ac8b1d00ca06d401282b7094a029c08c80810bd2176c513809d108e044442284590ed616941008527013e1ad400484ec814f01445ac8b6316be2d74124820316c101965538b5880a3285447e805109060522028cb63014e06d442e8125049a28545a988fd07d208a45ae83ed16be2d840288019003e008417180910232202404c80290622099c306837b008e13b442386d90b821c34259852d11b22522028c051024a2d840bf8b630a122d7c5ae80a706ba06d442e824d142a2d4c47e83e904520fb41f889e1108e0f442c7826700ca2d842848b5f0c8e071c34088e307fe15944c2889b05ca136c54580f101e6011c1d687e887a32d8c0538b5f07e22d8428481b506b5052626c89e1028f00341404051824a2d840bf8b6316be2d74053835d10ba093450a8b5311fa0fa411483ed07e20144048811910120f44131829107b2051c2b7821f11f2148a028c8fd142a2d7c5b183f116ba0fb41148b5307d2049442e824d014e27845b0817f0a1206d4028858f04ce01945b0850916a62d745af8647038e1a0447183ff0aca261444d83e5023e047441182e480a32d8c05388fd142a2d7c1f88b5d07da2d4c1f4812510ba09344f08111108e166c5b0817f0a120d740da84ed09be014410087b50292041448d847489bf2d8428488fd16a62d7432381c70d02238c1ff85650ade226c26f8a8b07c90196412805100ca03c2172cb9d05ca0aba23ac70d0b66236429640a791fa28540a880a70a96186c14040a785fa11d458880a688eb2d8c0928b5f10ba0fc4126851508ea2b9c57886ae8a970034574452389c2115a23acb6102fe142450a8b5311fa2d741f6853901fe040c2a0854b0a3a22442cd88e308ea0bcc29144758e9a11d228ac2fd0a2a2c4405345158a2a2b9c57886ae814f23f450a885d0e9a029c42846af90ba285447e82fd0e9a029c4284515824a2d4c50a88fd16ba2d7c5b183f10012155c07f89e1001a2d844ef822d022904965a98229142a23f41f48b5d07da2d7c5b183f116b22c74124812515c21abc0da8b7909b212d45b086c904ce05ac27082f30a291b265b0850906b51abe5538b588a2b0154297412596a62d745b1885d0d92166c09286af108e1452092cb630d9200345b08b5f0012142409246c991fa0dea092c1250c5d04d61ac81348adb29241684041808215b41a9452396ba02440a383c888eb2d84284817f08ea0af40ba80510b66080448c891b029114565af8557082a2ef43c68c67014902ce0838a4901650f965ae89b3130a075428a852316ba02441f283d08a4718344a484b305ca0b5c1ef85228d4f259435346bb923e16aa35cc1b50eae1ee235bceab0f9a143c20046b58fb22d0234bc6991e022c2c34b86a78fda2cdc3478bc103263e4435346af954e2d62354cb0b166e1fb45e0868f1f220f8c353c6ad0b550bd678b82f48d4b26243f846a19e0e3c7234ccf050fc11a5e7828f1c870f0e1c3d2468f9f861ff2325cfc30f2116ae7e1878e892f1f1c32540e5924a0392051c0a316b10c1e4db83068337066c5aa407d80fa2d620a1c19f02850f4e1e98b5c86cb0d945ab40db81b62d6216dc2db16c50fc620d8496813f027c5aa43738b562d821aec58b07e1086e10d8b6283af0d641b940f781ee2d82047c1d7011d06be0d7835c831f063c32c435986960d62346c68d08f903963e08099144e0392264cd0b1afa041c5aa8cf50dd613222e7c5cf002d14565a9811b00a2075207ecb610a2a03f20d6c0510f82191a059c1ad188501fe03f88c301650d5e2e987da869b13dc1ab41b9839a30f206cc1b9097218a41a6406380c6036203ec09b00fa1172346c3ff12b2071a25fc19f057a12fa345cb1d168517262e48b588d0b1a5405d892487c31104526809107c119fe5ac817f15050d1648483448c873aac6e5845083931a5447281c880571f2c01542ad855a2d7a24aceab1a162d4c32184948bdf2d444fc85ee8cf30bcc23c41ab8cc206aa280c9431856251a26fc4db0a0213521f8c4df0aba0fc414a400b80161e946e5839c8cef33d445045d18ba22eea33ac6eb0d122e62337c49b0a4119b609486658cc2094a321cc1503a62ea452d45cf8f962604321440f881e173c21646619a421be468f465b871231a20bdcb5f09ee05ec12846599d56312c32446558c4e2d7a30fcea11d66187a003c50f000d0a9642b887a83db073460a41d39bf20a946fb4023804600845cb41cd839a074c5fd41dd83ba07b45fd401b8032006c5cb464b96c22b9c44a83ff08e91926142850f0861190e5bb82168c5f12dc08a448b8c9218bc24540ed81da2d42313c04507da0bcc2908bcb17c112965ac864f103212922a6c5630a99188e54581d489b31a6c26c462198da0e7a30ec6111dd915d66cc85748baf2d6459388ba8b932054173455b955e1982226c55b089902be6f180ae832b065419f457d884a1bb43044425986610920a5cb431dca174c7e18b430296) (ReplayFast.packedGroup 6 0x400980d318ea2d7c5b184e108360104009c00100261b5c0008b63009e18fc009404f96c62d7c20d8013142a07bc00689e080272d4c5b1800116be2d84284841309c2018c15e817f00ca2bf43878051043e1a0403e800116c62d4c5b0815716be104c068806300ca013c387850909c2014457e821f02fe125c5a184710d02121c23680131df2342c20c8a3719ea02cc2958de3057a3aac3c680371d2e3c8c2db8f791f321b9c7b3805b00022d8c5a98b6102ae2d7c20980d100c60194027870f1df2342c20c8a3719ea02cc2958de31d5600dc74b8f230b6e3de47cc86e71ece06d40cf8e0d1afa311c26486eb0d6e2e7c74f85d90fae2c2c3f6868f032616ac3568f9117822cdc02f896480b7134c484832b0ace27ec6e5805b1332099c02a86bc80b7383462386b7173e01cc6be84bf008a016a039ccf51a161bac74b8e0d026a01ca03ecb55097e01141a286470ace27ec03f40739d3e176422887d7081e2c2c353401382fe0af45af84e1082614240a1835b03de135c0da81b10ace0cac24d89fb0612026c009830b047a01cc0b282a1064603d40b180e70672113c0c6829e809f01940318b6116a62d8c5af867f010221740008b63142a2d845af841302ae13845a9806500c6142428e88e30f1a01440278b5f16c22d4c33f807d16c6104c284851d11c61b1424382bd09c200040688173099622440fc879d0f3e0ba404c85010cd21b0a027c2db12120cac02789ea81032d540cc849b058101f6221811480cb018c5af8b63000213845b084130a1228545a9868b0d8a1474471870f00a2019403e800116be1a2c5b184e110ba05cc225859115a501f65aa8199058212fc1a2849b0c8e27ac4fd808880cb200440189a880c72d8c5af8b61000213845ac868b00c6000442e8b590d162d8c032859115a50196000885d16b21a2c5b18b61068206d4569406396aa067c19a4051942a2d8c05d85b500a1017e74b8e9f1d562e7c321840e80b701fc323404f8cfe21bc25d82d30b0a053c4bb8979015900765888b4280072d7c27b811280032d7c5ae800116aa00740018a150906052200ec90911fa1482001cb5f16c2000c2098b628007000c50c869516c200045aa8b5f16c614240cf84e30d8d000e5b08b5f0006104c5b1400380022d4c5aa80030cb600045aa8b5f16c22d8c0cf84e3066a016a001c00116a62d7c5b08b5516ba28541f6804f16c614240cf84e30872014402d80030032007425f803f040e046c0cd8b59154a079455186b3163a055409b84a509a60c5404689090eda19bc40b853d17e624b202dcb53142a14240008b55033e2d7c271805116ba0fb402d86890d8d016e21c8b5f09c6142425080291552092441f849680a302ec3634021803e008423b404f96c200045aa8b5f16c6067c271833480030144000871b009d01465b08b5f00a2104c5b1405180022d8c0208b8716bd01065b0850910ba1ae450c86950d8d00060008041009f2d745af896f05e60fb450a8b6309060fc4270804f0e6a2dcc1978067160202441e48a2103f501060008b5d07da2d7c1798b6116a6014415b8b63036a016c020817f0a120fc4270805f1552092410f86bd04f6135202fc05100022d845b1850916be0fc42708a1516ba0bcc42e83ed16a60adc0da805b00820624012873516e6121423686c709aa1a24133832280b72d4c5af8b6116ba0bcc5b183f109c22d641248735090a2dcc2368051036a142401283ed142a1b1c26a868904ce202402a869280a32d845af8b5d00020bcc1f6885d16c60fc4284805f049a014419383030e2a019c3428203048e05d2028cb6100be05fc42e824d16c614245af84e107e22d4c5ae8a1500fa3aac5b1800116a61e345af8e0d16ba00dc74b8d0b083228dc7728f67033e06c444b8d7d00a233d4083867506b20e645ea8c470802174c03182491b960d946f182a308623a7c0748eed00b5018e42e8b630eba133c2da81b1033e017c1268b610a122d7c00084e107e22d7417983ed16a6113c39a8b7300ca2d7c5ae800105e62d8c1f884e1089e01d474b8eab1c1a342c20c819f1afa041c1cc8b53146e225c67a835917aa311c5cf8037080221743ae878d036201440b985b500be2d841f68b1d10020a944438b4115ee2bc44638081099603645658067016206241668063079102065af82f307e213845b987351f3221fc791849b1df2052c0468ad915290196032849b01ba2c0426b87c10322051406083fa80fb1b1c26a833509a602ec19580811552157410f84970d02121c23680c9061a165c2c9819100f90206484885d049a2d7c27083f116ba0bcc5a98735103e2a9c3ce879f00ca05845f8849a80fb06b4087406596ba0fb404685e115b20f2c5f2807c80bf2a9c5ac405b9f322d842db8f791df23c8c34b405196ba0024222862e800321745ae8b5f16c60144000806500b6009402f8b5305ba03fc1bf82810d3a1b0202fc05f0b2213d45208a3f0b7e2854381405f836a14441f88b530e9a23a402f830e80b721741268b5300b6054402786c105060432032c001071a2d6202fc89902f201d428c843c809f1a6c0a3400196a601445b1851116be0fc442e8b5d16c20194126817f0e9a133c00081b506ba16a421e809f0316084402f8a2707ee027447c868c80032d8c5af83f100a214440328b5d101e2d7c42e8b5307e2)) (q (ReplayFast.packedGroup 6 0x3c3c57681f5015d077e2fc861c83b31b9c0ef40e984d60764074410f9d56043a135cee316ba2bfc13580e99d5603a20f2c00703ca3052136c3270abd096e01181dd09d102ce1a480b30732298c6f183e7033a10942898608849b1584287814884973b9461442139df2084a11ec34901660e641c381d10f7e311c20084dd04223c347878aed0862273c2e74065869201940684239893e10642ba42339f2629aa118cf910c9508a67c88a6a844f3a8420342239f321a3a10bcf990d7d084e20e86988423174c34c420f8cce1f5a102c41d0fad077e20e87da83a30d645ea41b998662f520a4c611085903be3088eee80e703bc039414382862d52010c14916c1006600c802083432974102414f829e2ee205fcb27017d04461258b531a1628dc1ac4109844e0682077c0b308a9031620586b68067311c07786b68017002c0198b6316c2109c0848b590ad603145a88b5f16ae180452a86390746040c5338689065e1232084c0c516c204241be8b5e82130314019800b16c22d445b1842716ae295408880fb163a285452f8b5f09c22edc244841f02120e8c0818a6706b6123459c850b12120b7c2d0825a821300cc0058b6116c6109c5af84e1176e0bcc5a88b5714aa03140dc82330462126c2298367004e118408441b996ae2d7c5b0803300162d8c21384e1176e2d4452a80c51062117c532890914ed04465b08b5116ae29545aa80c5041229da062c00b00122d8a044c8a70abd020650a8bbf13c101860dc8b3680a316440c4403396a21c3c5ae400b80162d5a015ceab0055002e5a8800b16ba18f457e8b430d122c3c4cf873e801701445a8885f16c201845b186890d6601ec197827b04e20e541c880c513e628045af82f309c22a3c0338a6502222d445b0885f00a20184359827b011229dc482819716a62d7c7b380c51d2e2d8c03d8689065e138453285091b22002c67980d101821efc1c882f300ce2a3c2db8d0b0e1e3b941388f231f32378c5ac8f790b46372c01981df03a235fc6d181ab01fa0202088cb550e9a0444445820f15662c442dc80b10aee121c019420f95e2302c136403396b209b41d88577043e00cc16b408996a2217c3598b6104362d7a030cb5110be1a2452f88550eb22bca028cb5114aa2d8c5a88689065e01ec7cc820f1ef22d8467988d5134236440688b551afa2cec00580c10af21d2c3808c330852342c2058b5f1ece16dc1be84e100c23aac35b8229142a3a5c4ed8b310bde06ac772818f00a23c8c044420f96a2217c5b08b5311122d8c5af841309c20714454836a838b24242de41a5834a1042003ceab08220714003402b8056001a103cafd019108161fe874281031adc0404201977e29da0fcc665177502ce05980d083db22542af41e584de264a028ceab00a105fe5a888710bea27fc0bf4173890615a2061cba9172102260b986a91df2022406141c98dce25920dcc21312c906c60d886d716c106c62838536835b0c644d2807081fb33cc1a58dd51bd62d4430483d70cda0d82061cef90d3233cc5a880c30d5203f403841ab9a16378c67985791b961bec5ac8b5103560cf20d2c02303ba0bfa0a4c4b50291052e0a58280821b342c5a982770219067e14284310046077461380ae82370d241a5839906b22f546238431050a046c00b419d86b237aa061cb9f1dca3a7c21880c280b32bfc02c817881873acc06140bf902e1c9c05f419b910623aa0cccbbb0a261042039c6210e02144c6bf8072832f217c33d851f17a106565ac864f10320c120c8c175166d06362a8854c8313220c2b8417f96a218c42ce41798f2a12020bac3b70d4105ce77c8698802731540098c0482cb048c0eb40e796b20b5439482e68187030c0dc80e682bf2d8c004833a82ab07c41c3414f89c20c9c177838306a9010e1c4804281fb03f44b2414b834a065c34386148293052416a4135856a0aac09a40d38d0e052a061c40f0d321aa406980c312c9052e34184b4829323741b9414792462a7a085c2830215050e2dc855b16dd04d65b088d705661d42089cd910225010e021834c82532d4c11c82050b0104960fe8c708237008c0ee8c2682333aac6238b9f0c920a145c881d314b50456511831a82272d546be870109dd044634488ca821f187c776410d8252093a07ec1290cc2084a07ac2230939001e75580070749004e009821281e7296c61440e995fe057c5768c2f0f0d039e34c8ee501a61aa47768965187a006c10940d9963a2b0c470872f096a2a22069cef90d323c0435086a881a30d242ea40c9963a2b9a060c39b14c502b657e8b1b15d502062e9808080a3312c02840a787120b1204fc5ab032502067558ef90101026619985d080ff3c347878aed07be272410b807e8113259413b826f0339020674f86591d661a6434b8b0b1dda1fb461e868f003607340c982130d7501fe199866a80fb154c14a407383ae2e42032c56d0695018e1e0892a80bf06d41a0405b97f630a2028c6670bb21b6c519404f888a0422020cb5d05e60fb41f0401383da1e1a000c00100261a545b18b5f009e0004009882914321a545b1804113c2164413f8bbe80832d7c5b1841b03de01045aa84e3033e004c000819518ea112c5b0404f8a36108436b85b516c21384260850909a501060098a190d2a2d8c000804113c2164448281c880832d7c5b1841b03de) (ReplayFast.packedGroup 6 0x144428488e1057a28540ff820107222aa422b823501ba2dcc025404d82f208ca025c529038616642ca87990a0100860058b63002216441c08b5101a607fc5b18011001616441c08b5f16a2034c1978021084213845328a4100962d445b180110b22002c5ab838116be13840698021056a10841978a6501b2217a010ccf30692372c0f880d113462d8c008859100162d5c1c0842116a2034c1978b5f09c2299428582b505e63d9c5208b191e460b0477281551d56238415e8a1503fe08041bd83911552115c74b80dd14be147c11a865f16e611940e0831f0f7e070c2cc8de31a162fec2ee8123181a1f3428088f503fa18246388b9f009a0312008c00b00422d445ab8a5f0022120c25a40118042002c397801116be086c189402180222d8c5af81f300162d4406580d303fe0ad40088b63064e031c5a9800b0042032c7918f6716be13841598b5101a633cc1a48dcb03e203444d181551bc623d402f811307ae102c6be8d9116aa1c040d5840d16b20ac45ab887104363ddc1c582c11dca3a5c21883db01ea017c5aa82b500222d8c193800b01962d7c2708bc916ae2d4443882f31536156403a896f09c903d607a805d0bf20434121810a81eb002c7c48f8b0bba129c0ee40d996c60c9c5a8863106d216c2065c00b00420e02063cb5716a2002c28f80c7090612d2063c0210702002a062c9b500b9017e0088021001611ec1c0405d842603ea025cb63064e002c5a88a1509062efc065836903fe17dc534401180962d8c5af84e100422d5c0058b510e5e2b0c2358a5f090605cc25a80d90022122422b404b96a2012c4848a768097012c010800b04160e02025cb510096242453b404b8042002c02584210701012e7918b5900963d9c67983491b9607c406889a3004203dc0058ac31b220174685848300be3ddc6f182b516be0bcc5b184e111c23aac58c82c11dca05545ab8b5114162d546be88710e0203f40d580c50cb2312c06380d3096a03d40ff86311d2e08d40c389b50bba0c7c1098bfb01f72c2c6148191013d031e0058021070101760258b5716a2147c02e405f80962d5c5a88b530a3e017600580f7177e31d2025cb59056a2d7c1798b6309c22d5c0058b51082609340258b5305620a0c02e8b5510e2031c25a82dd0c62061c232835b00be0aca063c0210702002a02fc32b14cd01765b1841316b2138400581a714161354196832b0475012e50a800b049a2d8c27088e116a20d1c28f8c75141622a425a8bbf0b8a2d52024cb5905620a0c3514021856a2d5c5b1800b16a22d7c270841b1632012402583270b3e2dc449c88a914be2d445ab8b6316aa1054438855900161cbc0d780210bd61da402e88d711ee0a0449b405d96c6002c3a4876515ba2ec4143404b80922d445ab8a5f16be0ad4025805d16a9012e0058ac311c22d8c20d855716320bcc27081a714161354484804b16c6106c270800b08ca2eda025c5290b1901265b18b5f0836002c15a855716320bcc2708049036a0cfc29281ef00be002c47085290b19012615a8b5716c62d640a98b55082a2d44438822b16be106c005855716320bcc27082c103660ac407d83270b3e22a42ac89390c4a135c0de81bb09fe11140c685c702b22ef439a816302da059c0c284ab0306031c220813516a22d54438800b0c6e01244ff8a5302fe17b40a3404996c60c9c5a88b5510e20bcc270800b08de08640ee83ef0092012c33e80bb18de181c02981d4826b04d42158add095218ac0a0847283ab23740ea41dd96c60c9c5a882e30c6e11042d840fb96c60ad45ab815316aa2d444388b5f0836002c2ab8b1905e613844708ac301f62424195805d0b1a0b74318852914ce0aac13c40fb856a2d7c0a98b5716c62d5420d855705e60b0424681bd0376111407d41b396a6054c5aa800b16322d5c47082c900b9054e5b182b5034e2d7c2ab800b177a01d4170890903660c0429640999d5612444da809880471f34200802303ba0bfc21240f5942a002c4708b5102a603d43188bbe85832d4438742b596ba0ad45ab8afd057b002c58c8ae6856b2d5c15a8b5d057a2bf45ae8b5113f22d5c15a8b550c7a227215ecb5116aa17c42f742b78836123215aca1516ba2d444fc8b63034e1644344862d05c22d7a159c42114c9027e5e086a5013d08c67558c4b041d07ce0da8320821b2d5c0f9810c8133043c614802303ba026204fc2290462027a015ce970055095e12b819285572d8c00584130c16135214fcb37053d04366858dcb16ae33cc0868b5085472bfc21b8233989a1fcc111823303250a8659b87ed1782088c14a81928187311c061423b933208ea14fc25707c50a5611485aa846716ac1198f671355095e13d85aa81d33b8c0878f0101d103ee00585c716c62d7c270841b16a206cc02e8c6f02fe095c237405d96a203ec02e42818c6e1db213dcbc10451030e32c80c30231017600581b300b909c661f85810af504a64418ac3025109be032839a847308e41cd424b887e0e7a122c96502ea1b9c12540e99dc603a2110ca170635031e5e280c7048907ce1a78bba81eb07cc4a1822101e909ae2118329088a2cd2126ca150961083e7558205041e143c4da41f99d5630b412641358ae604d416c410d849e04340fc41c99dca072459b41a59bc615840d2824c8057001c1a7802a83eb084426e84311e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x285404f8d0b016606b435b865906ae018459b8ef912c9027e34a84c104fa04aa042c085011b1c3c5b184eb008a2d4c28b86950306287c05e812d0982027413e820901f21bca02ecb5d00220a4c0228b63034e13ac00e8a8d0cc602145a981e700b902165b1802d07da011414980b9072e01c62758a15065e1c0c379405d802200b402281a709d62d4c05e871b032e0cbc0b6402596c62d74016804505260094084808d0a4223f41bd405b8e360cbc290401d96be2d8c0088b5900021d2c5a982c716c2069c038805b052602e4387889502f63b8c01b8d911a16127c060870119ea228421286b7146e378c0858afd043e2d0c28d8eab1e4600743738157162e3a5c5cf809f1212082402e858f0b1613f477c84dd00c22cdc4b28659050a2b5c12a8084813f28545b0801105260114000874b16a602e4387817b15fa21743a6853113de159c1f789f712e6015404585b9092609e4323836f0a5a060414b828b08fa16cc1ee850b057624fc16c40859b960492038cb630a0e0c9c0f6405b96be1d2c5a980b9002201145ae829316c600b45ac8b610212023429088fd06f500465b0801104362d7a008cb6116be16dc7bc8f671e46021401b80011b2235f418e8b550e020b441cd874b1a160d8c0dc870f19ea04442be86b71d5600445ac86ed1bc2054c6388c4b0c0a2c740ca8bfb02ae3a5c4da856103b22c2c3f68b53146e372c3558ef901dd0046042801116aa217400085430c0a220c57e874d142a2c744e3805b0ff61fe40bf405b891e2b2438685bf0a6a23644bc80ea80232d840008b550e962d4c00880850e1e372c04f8ee31b2235f418e870105a20e6c6858363037233d4088857d146e378c038865916be16dc7b380370d6e2bf4755885d1ef23c8c0ab86e71d2e0d5c4da8b0b0fda016c3898ef912ca2cdc5e08229042e064c1548f8d135603a457f86ab1e022ea4079405b9d561c046f18071136a3b8c5b085b71ef2372c4648ef912ca2cdc5e08229042e064c1548f8d135603a457f86ab1e02074c02d40859d562d845b18011084e00046c88d7d063a2d5438082d107361d2c685836303722d4c51b885d0e9a3de401b8f2316ba3b9420a809f16b237843768b3b0c0a031c67a857d02a61adc6388c4b0cb22d7c7b385b70aae0bcc5ba8a5b1b961aac616810f042605d45858b370fda2f04114821703260aa47c689ab02f230540428e96813f0fb45b184270b222d543a58b53017208ac2b582b101fe2d7c03e84e10aae20c4179810314ce2854147848d06b62ce41488909065e142c16f8069033216fc46c85b301ca0e4c09d852e810b02942cd401196c2004410d8b5e80232d845aa8011040e00043a58b5316b22d7c2db8f671d56055c74b87011bc636446be870f19ea28dc6858071136a0c74168839b06c606e4088857d173e1b9c01b86b71ef23c8c77c80c5041e006c0e68b0b04a6027c6e586ab03f100465b0801104362d7a008c19d1dca00046c88d7d063a2d5438082d107361d2c685836303723de45b080371e463aac47e8e97002202145af401196b237843768b3b018e33d45af8f670afa18cc0a985b718e23be4008408596aa1d2c5a982b1033a23f474b8c2b12122d741f68b63017221745b0835d09c2104c1798acb00ce037453284fd0a0a064459d85bb0d6203840c384630c8e117c0518085028a0efa0cecb61033a086c5af419d94ee066474b81908333159c50a8b5510ba1d34052891d08e906460008b550e962d4c01b8d911afa0c7438082d10736342c1b181b919ea04442be86b716be2d842db8f671d563b9451b8f791e4601c477c801082f71a445cd83c702f50636123801481ab138432086790c1a0352097c4ff0a1a0de41ba86e4818b3be42b082450426031207cc08b1186098412e845c813f027c0e4801081ab28542ef859a80d32d7c201828d0b59018e03188f680430084493857e80c301845b0404183c60c9c03480f0803f01141f68b5f01aa0d3400f8091008204bc07c40d596be0bcc1a6844102b607ac10a80d5089a2932046c909093629dc223403196be0bcc275808d078e00c424d418589c20c9c174818506be1b0a0c2c10305d2151a0c1c8fd0ef505fe139896c80c33de4030416d96aa0a4c54685490511015e02b864080fb0fd4279858900f9059e3ea81a082cb2d7c2ab8b010ca2108a086cb9102ca04345c841559bc62d646c88b551afa031c1b18490821b092c08681d682a72d4c6858a370dc5052e16e849a82931834501414796ba2bf419283f113ea164416380e316aa17ec42e84ad0686149c5c5870d0c6a185a06ccb550be61ec449080d882830d8c12540f5849210e40d440159532005206cc0d916a903be1228c15166e03bc5e08f010452016407a40fd81a2364454080fc826b285447e89f513d5048e6c880fb033104361ea8a788217342c24f8d91114203f2030cb5f1ece16dc03040fd833a28ec61140fb9b220d8c0fe83d50bc903de11480f59356085c7c682a9032503662f9873081a7158412d8148819730a412d81de818f127c6c88b551afa1c041b18c22818b2cdc030cb0b013d017e24184b480bb0fac5b1404b94be052a010c929122627aa008cb9f031e26d4108805d1616006c0e68061013d002e5b1800b16a22d5c15a80110b222c641c0842101a629045af832f09c20bcc532850b0042) (ReplayFast.packedGroup 6 0x38346238701015e0f6c4da80391dc619640ec861303be378c7bc8dcb092a1e5435084050fda2d845af85b71ece3de4373803a807b2d845af85b71ece3de43738c5f080a1fb411181930b5608a45e08c551df23c0201dcc55178208a410b819305523e344d582f51df21e1a01ccb63007200ec3138b5e807700ec015800516aa2174025403b807200ec3138b5e807700e45aa8047008100e65b1804909d600e402283ed0056001452a8afd0dae02dc025863f157e0a7401d802b180e0f141978ad080772d4c444803b098201341de88b105ba10cc076803c80732d8c01c8b6080ab02ec34481368073012427583ed0056001452a889516be10e42908909006213045a98c0700aa02ec56c80290072263c2b34055800a1c540158c07078a0cbc568404d898212f2024c049000a2d5442e802b0097161c36b404996c600ac74b8005006e38340008b55154e36446be831d0b9a030462384011d562e7c3a681a31a1605544da8b53146e295467a81a503b22d8457e821f16be16dc7b38f790dce012477c8964809310143f680490012088c0c985ab04522f047918b3680932d7c270867916c216dc7b38f79000a000402482231e460a7a024cb5f082613842ab83170c7205641168c7702c62c140df402b96c62d74015832707da01245ae8b5f05e613841f8896f08dd01260158b5d0092011c5aa862716bd01260158040808f00145b088950a0e0c9c1f6874d10ba207c3a587b7111a24945af820305e6019c0c6404196c20df45af402b80562d8a01dc581034500ae0158b5d16be00ec020802b16be00ec0028abf02a21a6c263404196aa1484484802c807700142c384b7053a21743228b550656126c4538be6805b13d426c805e803f2a8c546801e804b1d2c01287e680572d8c5af8b5d00561d2c34a805b16a900ae5a98a37000a00046c88a5519ea22846858b6116be104c50a8ef91d563a5c706826f01a2372c4d18c47173e00cc2db8f231ef23b945ae8f67005a00ac290843900e624244da86590032084c5cb8b0b048a0a82015cd0b1df2383467a826f1346311c7728e9716aa35f43098aa702ee08f40878de30cb22c2c0ba802b166e0132016cb5d09c219e41f6856b001212dc1e9883505f20592012c9090bf9007e04886f280272d543a688071df229543098013086e1fb41118f6704ad00765a986950265004615b8b62800b00445b1801d064e00141c68b55003e2d8c0088005071a2d5427581a705260334022801d017a0fb40208b5f02be012c313401f96ba1b5c056842117b500165b1801d064e004400286d7003e0f3c5ed401f96aa2d7c5b1801d0e962d4c02b800515fa004405b88b9111a2d6436b822b0c7e0c9c05e84e1083601f43a3862509fe14340dd801f08362d4c07f826b088a286c097401f803e001457e8011016e1b5c5ac801d16c6051c523401f870a0614533809b160611b4545856301b500165ac8b5f16ba2d8c00e8327017a13841ae83f114ca14340028293034e007a002cb6309c2004400e8b5d05e60fc44b7844f00ea0c9c532850d09fe2dcc39a8221014e0d741f680bd16aa1d2c3a6885d16a618ec15882eb029e0b5c58185fb05fa149c0828005013a0b643d987af119216bc2668a1109f500760088ac316c62c6412688e1142a2d7c1f884e1003a0e345aa8b7f02b600845ae803b002200741c68b6316aa2d7c2708b7f02b6220c50a88e116ba00942eb802c80770bcc124852900590086117820c803b0004008801d16c62d7c27083f1142a23841268b1915862d640108afd0dae055c31f815d016e0b1c16e848b04fa0cbc5aa848d0f4221745338b2305d2011c1aa8c09038629ca010c001002200745b18b5f09c20fc450a88e1163204545618b5d07da0bcc44d80d50e6a113c5b98075060214d401d831f005a2d543a6885d0042015431480b110da0b34024805d059e07ea02ecb5d07da1f1c06f854104bd01260008b630022238450a8b5f09c20bcc1f88b1911362dcc5618735003a035401d831f005a113c5ac805d16b20a0c1588ac316c6098c133826500922f1c24680a9029605ca02ec00100222b0c5af83f105e6138458c889b0e6a238418f8a15089e01d4180853516e60fb400e82830562093408a80bd16aa1d3442e802100aa18a4058886d059a1ec402e84cd059627cc2d9816b1212197a016c3ed008a00b4381805480bb2c640ae87c7016e122c1158bc70b2901561798a8f06a624242e1403b96b22d8c232846708d2299401d8048803b2d4c34a826880232d7c02a807116a602e45b18b6100ba22543878011034e13ac0228293003a2f6c2c8835b012e0bbc19b81e8803b017457e8b41003901565af8b6316c2017444a801d002201541f782070ace24245ed4055800200445b1801d00ba1d340388b5301722d8444a870f15fa220c0d38045052625cc04580f100aa2b2400180a10ec60dbc3fb8b43156601f42a7808306b501c65b1805d0e1e00440d384eb008a0a4c34a874b0306287c05e84c10cc62a3413e806181161bca02ec011052601145b184eb034e00745ae802d00ba02e444188b90cc62a341f6839700e101765b18011005a1c7400ecb61003a086c5af401d96be2d84008829316c6069c00e805d16b20004022866309d62a3404680b9058e02147718a370e1e33d46bf8de3006e3c8c6c886e702ae)) (q (ReplayFast.packedGroup 6 0x1bc270841b16aa35f45db81590e020c741688dcb0736030447a803302320844585800710ba161a003c00500021d346c88b611ef216dc24287ed0272001c4038d0a800f0c7438082d111ea38341b1809902ea3c0459b8bc10452085c0c982a914aa3e3467a89ab000e0162001c005001e2d645538b550006007c01285e70caa2d72018cb63086a1932012c005001e2d644418aa716aa2d8c0018327003e00940068009015a22c422d4025800a003c5ac800316ba2a9c5aa862716bd007e00f800f16b200940028003001e2d645538b550c4e2d7a012c68b16b9007e5b1800316c200140078b59154e2d54004816880072d8c5af84e1000600140078b5900022a9c0948b55008a007c2f3802500621d642d38bbf007100c65ac8ac3110607dc428886116b21cbc44180311212175c17384a30fa6059a018cac316b21cbc44182e70442018a012cb5f16c6106c0028b59154e2d5402284e111060fb441d82f30aae00c45db832b06a601b40ac806f180e04fc23680b510a204dc3ae805109a9007e002800f16b22a9c5aa804500062d7c5b18b5d07da20ec484832b00ae00b2001c00f16b20184012800f003e242401c801f1212000c1f780488007003c5ac801f16c600140438b6116be00d44848025154e2d5401d8883109202ec1c78851082601141dd865d011625cc3238003023a047c2a9854f0b5a017a030cb530cae145a01cc75906f600e42df405f9552048400088830a6611f423f818111c60dbc50a82ed0b660aec1124035804a2d845b18b5f082600140078b59003e2a9c5aa8909110600c460388510eb21c5401c85be804b2d7c5ae8025003e2d8c00280010656003c5ac8aa716aa015c52a8cf51d563a5c7068d9116be372c1ce83b9188e2e7c01b84011dca2d842db8f671afe3c8c4848f790dda378451b87e71a16042c07d811b17222eec4da861d042605d401a4025804a2d4a01acb0b0069015e5ae83ed16be12dc2ab806e809328544f5403993de2d644418a15007227ac5638abd0f1627dc2e4403996b2220c50a83c305f627ac301878913ee018c173401f803e00e201dc20716b9007e0078b590d2a00ec00f871c8077003c5ae8b59187e001434a827f09cd00e6007803916b22d4c00f8b5d16c600145538b5509d6011444181891086213c5a48a8d154601240308b5f16460784035401f96c600145538b5509d60fb40028aa716aa011444181891086213c5a4801f0d2100e60078039000a2d645538b5516c6023c50a803b134a309c11b8057093100ee5ac8b610072001400084f11e463a5c75586ed1c1a2d4c51b8de11a161a2467a80fd172226d46c882390772311c5cf803708021b9c77c8205154e35fc5aa8f790dc613440698965166e10dc5af85210b6e3b8c3f680cb1e0210245fd8f67182a00ea01cc00516b22a9c5aa8b5d07da011441d8b5e806b1fb459b822317820a540c9400f801e2d8a015c0270069003e002802b0072003c02f8b52801f00140158039001e017e414869515fa140c0ae400f807200ac31f8b5f00be019c00782a709c200ac1938039000a2bf402580b70dae14fc1f8829d06ce004409e84ff0a1a061445388b1079a21bc04d8bff111a2c0c50d811f023a035c5458bd909f1019e0158039000a2d5442e804a80bf00e4015800515fa012c05b885d00922d540228b5f00831b5c20d8afd016e18fc126853f065e057422d864d16460b7401382d280732d8c01586e716c2010428383271ef200e47718005006e3a5c0008d911c1a295457e821f112a33d4068806716a6342c4508a3716be0afc0678a9906fa203c77c846d001203246f180c101fa311c20084dd00e6229c2aa809b0862017c6e589651afe048c2fc861d1e0201c2039ce97000a00dc706800114aa33d40688d910182311c20084dd1a16055430984310bf218744b28f0100e3315479182a280cf1d2c04a405f8e9a2174403881f099e2ada020c04116c5016e34a81a30a06079c3ac8c16808300140008a5519ea364401580390082016c0118d7f0af22bf47b38b5f01a23b8c37380c91df23a5c00280371c1a00046c880c1188e10047558b9f033e0d5c5b085b71ef2259420287ed0446064c2d5822917823c8c59b4023800a2954373800500022a9c67a80d11b2209bc0db8e97006e3aac42e8aad1142008c7068c47173e3b8c3808de31846030c0bb89b503b22d845af85b71ece3de477c8965080a1fb411181930b5608a45e08f23166d016e5af802b00123c8c6e580411ece00e402d86e71ef22d845af85b71ece00140008a5519ea03446c8826f1b9638344d180331d563a5c6238b9f1dc62254004804d1142342c5a98a3700e619644da81d916161fb43808aa7087e378c04c8c5f166e2f04114821703260aa47c689ab15fe3be4780405b9afe00140008b61112a01345a98a150dce3de42db8a5519ea03446c8826f1c1a268c0198eab1d2e311c5cf8ee31142342c51b80730cb226d40ec8b0b0fda016c6f1805d9d2e3be4481840912ca1eec59b824f178203a407b405b800a38340008d9104de03444d18c470cb23a5c75589b503fa048c0658c5f166e2f04114821703260aa47c689ab15fe07943ca405793f614d2024c9fb072901065b08b5f0b6e3d9c015800500022d545538a5519ea03446c8826f036e3a5c01b8eab10ba2ab46be86eb0046) (ReplayFast.packedGroup 6 0x582004c69d0d36285447e84f116b2131417d81950c9e206458989a70b062e82003cb63000a001c5a985170ca61a545c28080800f001c5ae81570005001e50a8003000e1d64004801d054e1c0c34d861713d627d400a4009800623f450a89eb0012238448e85b28013000c00383ed003a2d842138b5f05e210e4236875911fa1d74004837b0a5a08fc41e80550396236418a8adf15ba09e42c64007800a007c003800d1091007e003801d000a21245b08427142a000c47e885107da00641dd8b5f0aae138c128401d800e00145aa874d10ba214200dc965002f063c5ee8284802b2d7c271855708360fb419382f3062e2edc02182ad088a05ba009cb551e1a3c3c38b89c5139a03642f98ab9028500462838327085d001e001800711fa00341bd40078006001c0ab8b5c800f03fc0038b5f16c2141c21380090026057c008821c80270014444800916be2d8428384270ad630644468b5510ba2afc2678685002a062c1bb8371024e28e42ff893902fa009c21d804e80230cc445340078006055c5ae8003000e285447e89eb01fe2d8457483e9002223f40cc400796be2d745b084270006004c178843916c215ac2ab8619084e03fc00188fd142a00241f68477007e138c1168c770936001c453401391fa0662008c3a111fa2854213891d0b6623642df82df0936111404481490751001e34f887312ae00ba001c01116c62d7c2708327070a004c0038005003618fc1038b59181e10845a183ff153204e45b085b71bc63de400081b10dce3be401b8e971b22383452a81a319ea3c8c45080d1021603046238401003a001c009800300222d7c00d820716b22d8c31f8327002e011c5aa401d9dc6137403985550862259459b86730fda088c0c985ab04522f047b3401b86fa179c5b0401380222d745af862716aa00140098aa716b2001c5b1800f008d004e002801116ba2d7c3138b55000e0df45b0800f82a2003c2634011800e2d7c008801316ba1a2c7b38b5916be00440098b5d0dce3b8c7558ef9000e001401b8e97000236447068a550bce33d45b08f79004603442db8d7f018215e46238401173e13740cf8965080a1fb411181930b5608a45e08f23166d004e0228b6309c2000c003800507da0bcc33c852117c224240e28b5314aa01ec50a801907d20cbc01684d916c2168c33485b311c6236429688ab05be126c224807705360a641c7813715b22d640a6864700d2071a008c00700221a2c00886e7000a00046c88d7d063a2d5438082d11df200dc74b8e0d16b20304623840100263b8c26e8ee3000a00046c88d7d063a2d5438082d110ba001c74b8e0d14aa012c3a5861319ea1bac08881770186043c01e401380222d545af8003000e2d8c1d983b5074e21743a58b5305e62bf42708005009601ec38a8b610e6a113c56c864700ea2fdc2474011800a2d545538b550e963a5c00280371c1a00046c88d7d063a2d5438082d10182311c2008b5f16ba3b947b38ef9000e342c0aa8363086207d474b8eab136a3b945aa885d1df2295430981510e2a043c34d81751e02131c2028b611ef216dc00987ed00363c8c077400f8d362afa003c0030a8a001c0088b5f0c4e2d745b1841b000a00040078003154e0114441832702d200c4071836716c221441c780870a16025c3978221003a215c43087a905ee0404035830709860b0c03b8bf90d9e0fbc3a2401d964e2d4c05f801c802300140078aa716a9003e0088005000e003c5af862700b62d7200bc3af15a1004600185450006001c5a98b63001e0a9c2758b59064e05a40188b61088a2d745af841b070a0cec071836709fe1434008800716c60c9c0078b53054e000c018844516ba00140b48b6110ba012a008c0970202229c437806b00f201dc00180050a8214e452a800d11623194307832302620902007c00f16aa1d2a007c0030a8a000c0038b53000a2d8c0158b5f083613845aa885d064e0df40088b61001e012c5ae400f862e02ac2224007800e15140014007802e0014000800f000e2d8c1388b61084e013200bc007001e005c1268020802f001c50a8005001e2d8c5b08f79084e3c8c00f8b5f0b6e3d9c7558e97000a3834000800f154e35fc6858b53146e364411c8cf503a2311c5cf803708022d8c003808f1df21b9c50a8b55000610243dd801704622c2c3f680250a72040c1d583a300dd0096771811b1b96017200fc68913f2021c31687a0801f28545af800f003e01140038b63001a09f4020400f800e001402d80070dce007c0078ee31d5600943878cf4804b2d845af85b71ef23d9c7918e97000a00dc70680011b22342c24f80c1188e100477c84dd16161fb45cf8b53146e378c45080fd033e15544b289b5166e2f04114821703260aa47c689ab15fe3c040658dcb03f9007e003800516aa217402580070dce2d847bc8eab1d2e001470680011b2235f418e8b550e020b440608c47173e00dc200800f1dc6016c6858155136a19640ec8eab136a2d7c2db8f671dc62954309861d18be10143f68f23166e2f04114821703260aa47c689ab1df203a2007c003000e0ebc5b18b5f09c20e841d1847905a60ecc5de82df142a14d44c78258800f001c002800316ba0e8c5e98b6307da0e845538b5500dd001e0018b5d1df23c8c5e983a107da0e8c7728b631d2e00140008d911c1a2d646f18b5f1ece))) (q (q (ReplayFast.packedGroup 5 0x268c6238ef9001e138c34d869d003a2d8420b80bb00061c6c5a9800716b20afc00980390051004e0058b5309c62d8420b82bf08da00fc5cd805303160a6414d83f907ee05c447c81cf04ea049a008c00b16ba2d8c5ab83f11dca372c01180051c1a00840008d91003e33d403289a3188e3be400784e30d361a7400e8b61082e02ec001871b16a6001c012802b16b2223415f868505ae2e6c0c5829903b60a6c1fc802c801f3c8c000801f000a2d546be874d0e96006442e8011001e00bc0138013081a089c26e801712ca0022000c00116ad0076263801d16ad00ce33b8b50805b0fdc0b840118e020042013cd910c250066445802a80132cdc004401596b22c740cd4007800e2d740ab8002801319cc01340078012001400188fd000200543f38d0b1b22007c67a80251afe15e437680d11c1a001c6e5800c800f00147068001003e33d40048007000623f40208015163a00cc5b187e716a628dc0128d7f1b2209bc68581d1188e1b6c75580350f9a3c8c7728f6716be196401e8b0b005a00dc50a8b61004e006459b80f502ea09dc0878dcb1361005600181351ece3c8c0018001003e33d4068800711fa1f9c5af802d16c23de42db8ef9002900e600180390011005600186db1d5600147068d0b08320ae43e680011b2203046238de300122d4c51b8ee5008233d445080fd0aaa196401e8b0b0fda00541148bc1166e25941228c2d1b9601fa016c00311fa00b2020c00311fa0662013cf6716be2d847bc85b7004d00f67728ef9042100ee47e837a80730fcc2cd40278fda09ec00a40138006009c009400f800a00740074037803a01ea003c007001100d60028093001100ce00e8b42803f001452a4015803e0054111403181f6044a017c005169900ae002881e804f27640014025800a2a9a011c0370011007e00f8192800b001400440219b962d5c0008d910739000e0018008803f16ac00ac00b000e2d5a008c53b1b22383400a824b1a162224008401d800e0022000c001001100560838d910e020502008c57906c633d44298d0a801b35fc0868b5480172d5c004cb5100162952003c005000e2d645538b55001200345af875d02bd00360028007001a2d6444184ae801b2d8c002800716b22a9c5aa8009001a2d8428384270eba09b2006c00716b200144418aa7010e00242f18b55071e2d84001815716ba109c0228447002100260028007000623f400484d9001900260048c7316b1002650a88fd16b2220c34d869d001a0a94428886100122b1c55e801513e227aa00ac4f116b2220c40a8b6f01ce2c4c46c8195055d003650a88fd16b2220c45588d90b6619c4173878b0f12) (ReplayFast.packedGroup 2 0x1bb4006840d00122d5c01180051c1a372c01080011b22007c67a80651346311c0018b631dca3be4007871b16ba0fc4271869b0d3a00745b0841701762d4c00382bf002600e401440099bc20054018811717761374113801b0011005e5ae8b6316ae0fc47728dcb0046001470680210002364400f8cf500ca)) (q (ReplayFast.packedGroup 1 0x2d5c00f8d9100063c8c5b18ee51b96008c0028e0d004233d403289a3188e3be4007871b0066342c27183f116ba1a7434d801d16c2105c0088d7f002e) (ReplayFast.packedGroup 0 0x5af8b570002055c001400196ae000c01d800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408041008848000080480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408041008848000080480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408041008848000080480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 187, 207, 210, 215, 219, 228, 234, 243, 250] 0x408041008848000080480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
