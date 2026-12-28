import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1288a0)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a473867)) (.fork (leaf 0x1a228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12a824)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcf597242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcd593242)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43a839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd4da2246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd159b244)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb155b2b4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x112a23)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe9dcc252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x120890)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444680d) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101163) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6b056)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x106605408))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239434865)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629c51883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1298a2)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10e1b1) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x124898)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10a13d) (leaf 0x20238460881)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xce595242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe75c738c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0x102a03) (leaf 0x132834))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b736c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb255d2b8)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xca58d240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xde19c2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbcd722e2)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239452865)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x129822)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394568a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124818)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023f470881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d88a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcdd94242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc51833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c7250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd55a3246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x16625c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119c33048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xea5cd252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x107163) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x79072)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a859) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12681c)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe95cb252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120810)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xd7da8248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x15229c52889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x13224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4581b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xced96242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a83d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2b452825) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc31833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6604c)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x108177) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12c828)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c36c814485c3203417042e78ec614dc2ba42e58c6a2532171c1a503cd0b86405814482f305e450c42df8aea2ab42b940e581ca052216ec13102910b6e512885b15aa215209ac135029109de13b8a22855f0abc51042d984da099c0a142d7943203d41fb81b0823b214c08e885885ab289c36482cd934e2632160c6a30d52099215fc14f0bc218c42ec42bd944a1f2442942a990b62b2c42c42a5944a271c3fa8852853f05cc50c429b88a610b214cc8a7115628ca149c45513ae2872132c86304c90a46196831505070b3c168814284ef096c41b826590ce0522131c35d136a097a130c9b9134e10d212fc7b7120e234212ec7f30fee05120deca1d0382299c0de425b944620cc098883684a70b1c1618142848709cc0e14241859a0b2c0a1423b85660ae40a342399d823b420d9c1b319f508de0d98cf8846b06cc67b4233836633d2118c1b319e5058e0b18c0a845f058c604422d82c6301a115c163180908a60b18c0282db05b45fe422782da2fea10fc16d17f1085e0b68bf6842305b45fa417182e22f7a103c17117b908160b88bda83ff05c45ec41fd82e22f5a0fdc00b179d07e60c28b7c83eb06145bd41f1830a2de20eec18516ed07560b58b5a82fb05f45a541d382fa2d220bfc17f1679063e0bf8b3a82cf2cb40c78167163d07460c78b1a839b285426541c9942212f206dca0f01b501f6509807c80e3283c038403f941e00fa0e3c9a70a0a1bf20e1c325062900f601e81428377343468781b58f9628920d9ccef000233c20d8c16f143103e650980f701f1067650c804f1441066e0368066832f285c32e8a9f0cb506565a98b550327141c50d41818a3a28920b8cbd3029e2f520b6cbf117e603de50c80f70c1228720b4cc0d181e05960948a1882c72ffc0a98c0082bf2f045df8a5d172d02fe05f8baa8017002c5dd8bab02c2002c0c181851776057c5b68b7d171e002c0c2816b1776057c5de8ba3174a2e5c5c58b7b03262daa0b0cb8114b62e0a0afcbab16c629445b2400b832a058c0c28b7f03062dc40c08b6102fa2d440b8816102ca05a40b6815f00163b3c7668ae08017002c577415f82be2bf20b6c16d160d05a60b48b1482cb0594592416182c22cd20b8c1711685058e0c2818302d605f40bf8b93172a2e0c5be8b6d16de2d945ae8b4b167a065c0b38163163a2c7c58c8b0d012a2c2a0cbcb2d0b262ca20cac185030605ac5d38ba9172e06445c78b7d16de064e5ad8b53149e2d520c8cb971702295c5c1418f831e2c240a58b0a831f058c586418596e605445ba418382d606045af416b830606140b5816702c62cbc5988b29163a2c7c58c8b0d01262c2a0c2c17f167d060e0be8b4c830306040bf8171168106060be8b4e82ff2cdc0018b3882fb2d140a68b4682e305840b58b3282c305940b08b2282cb05a40b28b1282d305b40b48b0482db05b40b88ecd1d962b7a0b8c00b15d905b60af8afa82d705840b38b2082c305940b08b1082cb05a40b28b0282d305a40b58ecb1d922b720b5c00b15d505a60af8af882cf05840b18b0e82c305940b08b0082cb05940b38ec91d8e2b6a0b3c00b15d105960af8af682c7058457f816302ca3b147618ad682cb002c572416382be2bca0b0c16102c63b1c7628ad882c7002c573416195ea057e5098af08017283c571400980122a74005415b80122a6c005415980122a64005415780122a5c005415580122a3c0054007801229ec0054005800a290c0034153800a29040034151800a28fc0034003800a28f40034001800228ec001414f800228e4001414d800228dc001414b800228d40014149942a284451741479426283c5164145942228545154143941e284c514414180162834004413f8016282c004413d940e002a09dc977001504e64b8800a826f22dc00541358fba001a099c7d9000d04c63eb8006823f1f4c003411d8fa2001a08dc7cd000d04663d68002822f1ea400141158f4e000a089c7a5000504463cf800a821f1e74005410d8f36002a085c621000d042630f8006820f187400341058c36001a081c617000d0406309800681fb184400340fb8baa000a079c5d1000503b62e6800281cb14b400340df8a56001a06ec529000d0366293800681af149400340d58a42001a068c4eb0005033627480028197139c00140c989c6001a063c4df000d031626e80068187136c00340c189b2001a05ec4d5000d02e62698006816f134400340ad894e000a054c4a50005025e2508002812b127400140938936000a048c00709320012047c007092e0012046c007092a0012045c00709260012044c00709220012043c007091e0012042c003091a0002041c00309120002040c003090e000203dc003090a000203cc46500110196131800480c7097400240618476000202fc2390001017611b800080b708d40004059845a002202bc22b00110156113800880a70424002404b820e0012024c10300090116080800480830334000403d8196000201cc0c9000100de046800480670214002402f80c60002015c061000100a602f8000804f0164002402580a60012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x37ea11ac1551c1108ce11984111bf108ce0aa8e06845b08b42088df4845b0554701422b845608b40dd8d18845b1054693422b882634d210fc21f045606ec68b422b882a349210fc4131a65085e10b821f0376345210fc4151a45085e2098d3083ff07fc10b81bb1a25085e20a8d2083ff104c69741b3836607fc2198cde83ff001c67641dd846e07742198cdc83bb001c67541d3846a074c2198cda83a7001c67441d1846607442198cd883a3001c6734195832a08b404d8be9043d06560b48c14831f063c115821703fe2f9a0c7c169182505ce0ee8173032a074c0c781d1082d0ebe2f88a1a86f3053c1bc43a7920624141d783a6847b00041238359047912d60a682fa895f25544b1894a895b07ec3cb44ab8aee2a942be41e983d229b40f6407d94361bec55386f8805700ac0c0807c886b10d45134437886e289a08ec11d144912a621a8a26885b10b451344a7886e289a252c71d1439128e38c8a1c89431bec50d449f8e36287224ec7171439126e32f8a1685d30ba4511449980021eba0abc15712f105660ac89e088eb00143ef415b82b611d224bc1510a61125642d8a2489272154512449190ba2892247c8351445123607b8a150c15122e000823c891320dc511448780061392067c14f019d0bae1758a2285e30bc4511448582a6188a241c14d00cd0a1e1438a1e805b052c016417582ea2862142c285143d106e0ab841a8903053c2ec41bf837e2872147c28f143d0a361468a1e85130a2450f447f8caa285a23ec65d142d11ee32b8a1688f3056c50242b185622882153c2a7144111de42c8a2488e7214c5124471931e289a237c993144d00260048a0888db262c513445f8de6286a217c995144d0aa64c68a26840b10bc51341f1855228920bfc14d09e10586004847e807700ec50f409b840a026c5e48bbf0b6e2f0204dc45f03e22eac0b081f11756117c04d817f173a2e140ee8173032a074c0c7841703a22c5c5238b1882c32e5c5cd816102fd026e5c0809b170511ae6da83951b6d11a650d8505134e17bc37944678ebe14142bc44658d5e0992231c3610285105e20b8b2a83e307c45d9440d881a3a52230c40d1d25117e0f88bb4832b06545ab417382e62d9a22dc96312991166737896b1ce111566b082bb1ac5113e64c872b193511266da88691b6d11160028146886733540fd8cd28863329c6548c991936323453b8c8488571c5450e44298626295418d428b8516287a1ffc3ff1441109e50f828f148a0a2a211c0af03e505de0bb8a18884326844cd8a3288330c645428312868721944308a32863f1fd43fc829b8536289a156c31f06760c6a10dc6310c6e05120fdc21b0f2228720fac1af035a050a0eac3410686064628d85a2830b0be44348a2283070ab451041718c8a191c0a2416d829612b20b5ca1b0df62ad437b41638bca1bca05fca1d0bfa1c9438c400b883210840b1816d02fa2fbc0b881f503aa002c0b58183030a2f3c5df8bd11702064405f8b831782156c5aa40bf96b62dbc05f8b83178216045b240bf96fa2dac5bd8b91174602fc5db41d583aa2e2c0fd815f173d07d60fd815f03ea2e8c5dc800b17a110860b48c18883330ac60d420782d2305a0bec207083207c45dc817d03ea2e9220ccbcd03e22ecc5d58bcb1782297c5df41f182fa2e845cf819102ff059c5c3417d82ce07545c6416783e21064210817d02fe105c0b34421832a2d6220cc17316d1105e5108a1916520144593400799c2001c67144159a36001468e4413944234a41408d2a882337bc1938df0881f285c73289611ccd103674883d51d1d102e758815b1d6507e675c80091d7507d60ea8b9103f205cc0c18b6c83ab07d4205819503a9102e0b98b6a837306e450e44058bda1bca0b9cb6303022d920b7cbbf1782172c2e28148809328640b7804902e50fe6000826f07f10fee12482e887f3091c11e43f389fe1bf21f8c6f914350fbe2f686f8871f0cbc192838f0af10ed672183b51c890fb64ac894a87d703dc0c0871303710fa6299853502890f9e4698ac911a90f964188a2287c71bc450d41c1838228721efc433144d0f7651389c713150f5e32c8a1687ab26dc50d43b38b4e0ecc1e8c5b102910f360578341062d0f261e583d314610f0e1b9837102850f06510832705610ede5118837159220e21d9c5a701aa168a1d8c833144504d6512885d026a214a1d7c5c70b9228ca1d3c909120a240c48381490b82170c51943a39c86242c72243a190fa22040a443978d5a1aa451943478d561ac45194063943228841a383fd05ea0a9c0b780630092051a1cac87910e605221c9ca6502e90e4642b8a24871f140451142ab855628821c6cc4918bd0e2651289c710161f241c1c85d1556215a1bfc83b14450c061ab830086f70edc51843798bc617621bbc9c711f10dd673c81571cf504d606b813485c708541714355944a22b41544353862e2a2c18943519b0a366a0aacdfd02aa37fa19cce9b06710d3e1b3842c869b2a3421a43498e3e28721a3ca2107fa0aaa177c2ef1d490ce61778ea2866324144818a32864f22cc51243058a7215da181c9c3137628ca180c443086d0bf650b87630c6a285c32c81030cad0bee29984f085ef17a40a442dd94420ff415640ff881a03fa06ec0dd05b90bd650c83fd053d0bce43a8a3285df3a7c0ac8ea085db)) (q (ReplayFast.packedGroup 6 0xadc51845db8476095415844b18bb628920b6c4c1096205b2315ca19042a03d40bb462988aa355469b8d408c430bbc26c83390c41127624e8ac30855189e35f8a1a8c4b1d7450d461f8f6a233a005c2391836187c005423997c20ebc5f14173942e05cc25d82388ba3174450f46239bc20cdc6ef46219d5e07e230fc17d013514562a4851502fd187610185d508bd186e098811b0929186609381291291185e49088fe8a9b15242a681448c2b051430182be8c2704c408d84908c23285c0a2821b0bc2172204ac0950126168a307c5a90172168a306ca27139611c2305caa30aed18262d985b514650dfe552837e8a1f16bc28785a887ef0fdc1e344b58a2a12d2303c2490c01181650c804d1432100c07a81250361180612b848a8bff091450f43378bfe0cdc50f45ff914a288a2ddc43b087116e62dd85b9146501de229843880d301dc03445cf842a173a223c51b08e5063e621818b1889059e61881ba82b70f84223815a82bf059c0af818e8bab175450d45fb9ad617e66a08d548beb310c3538c44838f179c3b681c68be7390c48f8e448be32894132838303e21f1c288814887070e0c51245ef942e179c353847c8bb7219c28884768bb3388c71b43ad98de31da1d0cdb5074236da13fc49f020210aa0d1c27f04f2050a0d0c1a10346050a1d5c3ad0755035e24880d708e5175e2ed8480894b287439284a48bab17b450b45d39b5a370a034c0690905174667e825119fd173e09381e684b3096424545cd814a0cb418a827504de07d22e5c3290629172623d80c308f9171e4aa895b1465171610d89488b8738ec7274185830a051a2e0c52908220bbc26c81950672089a1d5c3ab146116fe39381488b7b0c6454483148b4331dc646459d8d5e11fa072ca250a3611dc08e80e50b51166600081448b2f13e40bf4105919e041446b45958b5a2aac2d345938b5e14442d445918a2e05fa2c6c5050eda15d2107c1f7041e07b22c3c45f01b20fc22c0c5af09fe15e22b9ca170bda258446a4349869228721c7c32d0b5e0e3a2b8c09f0146050a128c7b904a2288a2b7c8d50a9e0304063847e894b17f425245478886151a2b6c9b5143515ae1d3854f096e12aa2b3c6330c5e05122b2c0f1019d158e1448a7f0519158631783788abf14042d785788ab717ac0a4413391aa04cc46745598eba155e31a87568693143c39383491572127a2a7c9070a9724240a4439394320e4c14f454787aa0aa22a1c63512b2254226dc2730146136a231c35f08c5084e1098223146114c6122848a86030c0451341ab8eae06943c28a1c835306ac0d481428a5f03bc067436f86de0db40a1452d86ca14ae221843889b700c4095802c89af151c0bf44d58d7a286a269ca1f113a0cdc51144d19c3e38ca116ce0f1bca08b2265cdbb1b9d13266c78daa898f363c6d244c59ace35f2261cd3d1aa1104e69e8d56846308c420944bd993e32ca219cc9f197110566398c88842331cc64741ff8422317a0e8cc211875027604e8c348377308461a4007800e13546de4007800e134c6d34007800e13446c84007800e132c6bf4007800e10cc6b44007800e10546a94007837607440ff80071a0906ee0dd8d3e83a312f40e884c9199512f625c84c7196912e625c84c5194112e611484c3191508a611484bd18e908a610884b918c108460cd82291895066e04e8211186d05a60a680130482066a04ec1fd02d2308a033c14d013a01b40d1806685f7203427c814d0d9a145c17d44cf93b21f0222ec9d90c19103e4fc8798881727e4267434b93ee1ef2117c9f70d6901fe1a5807e80870d2c02140e188ba03820b3c167045d063e0b38baf031e103c5e341fd82ce07f42058bb0881b135c206437586ea136a294c4d709b5149e7208e548a4b38fc72a45239c82394a290ce3f1ca5147e70b8e2c8a3b385c715450d9bb608d2283cdb31b9113de6d88dc889e736cc6e344f19b62371a277cd851b3913b66ae8d7289d7357c6b944e99abe35d2273c22b1a9106ce65f81b289cb33040d944e3992e32aa270cc971959137e6348c7e8017002c62b422f975e07f20b3c22f02ce2e22117cb85173907e675481f8844f3a9c0fc42079d523ab20cacea71d59026e04d8c3e8017026c0058c4082fb0654612409b89be081c1178227013605f45f644df832a30a226ec195184d07e675581f885df3a74177440d9d1a103226dce8b08191186744846089b33a1c23043759cc60dd226bce6106e9105e72f84168823397420b42379cb208da11acded046908ce6f5823282ab37a40aa84111bed05560aa8e0489ab368c269cd8d09a335ec265cd650867353c20ac1bb1a7508ae685822a843f342410f42179a0e085a209cd0303fd06ee0038413082a34040dd8d10882b105468f4413882634b20d9ccd10365077666781dc83a733340e9423199920742003c4c90462001c663843319ad001e0038ce4899332c4263cc9d098b321c261cc71097b317425ccc47045330cc108c169183d07f65e2818e82d3103c0b4822904222f945e181fc82d305a4608440f975a102e5c28b9882e72c640b94239962e05ca0fcc23903f2102c75b41f983f23afa11cc239081e102c75a440f83f23af21bac3751cee103c736437586ea3a0220bc4171cea103c735441786ea39fa11bc2371ce6103c734423786ea39f211ac2350822) (ReplayFast.packedGroup 6 0x1e0c0d947b99446269c1d847b1958a10ba3d7c9990c111eb62f583d08f570cd451147a988c60f3c1e340b5912602d418a47a79c5e08ac71d852708b20e8c7274775943614143ba402f842a079a014c029005e06e21d4c0f507511e9602881b08f47289c4d387f508e10b3651387fd05991e8651389f3100e11b23cfc5370ebe1d5a1d6cca70862113c1d6479d87b20f3c1f3479b8c76294c2e7479998861abc6224797994a31b420a46b18b921ac423e43d987b2287a3cac9a30c4d09de13b8a228cff00140a44513944a0994399851303e109de33f82768e73288c431873885bb288411d82dc8f2704a417147918d921b340a243b988120ee44a6478d944e1cec236478b87aa110c237478792b2285a1b5c36b153e157a251ca1d13821ca42514783998a1a84661409b813630c461c440988122882363ca1b134a117a2e5c2c50b950ffe1ff83f511f90d3e35b86c50d8e28745138453058a0d3a3c0ca170eba188a27dc4fb02fd1dee5128473159e124a3bcc94f157a251a3baca1b134e1db436486fa8ee707d429680ce8ee312243b5c32f143d1c76134871c8ed31e1429b85a88ec307ec10a849e8aaf27c43c285370aad1d6629b87568eab289440582bc8e3f285c25b871e85e721b417947518efe16cc2d6419d833a06c239dc80f14491ce63db837e8e67289413281490f8e124238fc0bd0ca90cae1958a308e3b0c9418d471b896e15da1b5c5010b5e15ea1b4c36906d61b5a38cc15307a11c5e259857c8b8b25642e244e393560562270c4e309c2326464d8c91190a29dc6414665934a233a28fc7e31291147650d89a50b0d1436286851e846b08d428f4217846a14720e9c1d3042d026e04d8c528a3f199428f422b8cca38a210fc21f0ba208ac6a546f9843e351a376c21f1a8908ce6ec82328daf02c4376440988122862350c775143518f64d1863c83571b1c31a875d03551a3e3e286a08c0f09e416186068bab1b5c50d42038406175423e45738406175423d4565879e15ca26bc6c309fa135a0b4c00d02d109ee13d86f881070214041454986da1a3a285c8090a9113d61b5856486671aec27a850b02fd056e199815a8c5f1b042f0862f09011426361850909ea135a2b1c563143d1c561ea897b07bd01c60c980708e1f094450887ba83a313740e8470d83f61e140f5449d893a2872384c7e30fc20512382c9c7085d0f6e1f083db14611c0e05983148e030f0c24546fb8bc2117a32bca270fea271c32b46f986d2180237bcdd704651bd6092802d809a00b2379c0b70af51bc651387f5134e183635e860c8ddb02cc0a146e989760a1a373c33f06351b8e50b84b30c451b862f284808dbf287410a80ef03811b7648387c711f11b6e2f68a1a8d3f1fcc3e4869e8db326cc23c46d78bba1c9425046d5834a01da367c083028914b61b18365028514ae295852d06c6050a34cca1b0d32117a30ac3410639020e041807b0d721852055c0a70156050a365c50d0a390bfe17f8a250892288a028c0511431199e6df81558cce374c0aa46bf8af22a7c2bd4465988631142fa84648d6b20ac41688ce8d6304240a442ff9b6a0bfc6db46ad935e11e2355c51b14491a863d984988d3f1ed424c44cb899608b2340ca19024e1a0234ec89b11291a4635d85190b2d14fe29f84f90d761a4234dc5ed12b2233a34ccac307c50a061408a208d2f2874641844f191a328a34ac5e9119d1a4e402880902891a46404851902fd1a3e165868d848a099c300468b934a18fa218cca90862320c646468983de294c0f343b58a9e23f21bdce431c8a0ed41bd46879932197464d4685943e0a2c53e82888d071994713468187fa06c233fc501029119f60c084728acb048c2b2425184a2287a175ca2305e22934175442b81de06e2031c7850855009e50c80631442286402383fd0556009c17a467b8ebe286a33cc75f0a0a15d233bc6c5134e265a33ac8d11566235a339c7c9093119c605f81488cdf26944cb4063809e018a110c2210361189e4e389968b230ca416485bc8a9315242c841a78c4e069c50e43d18b5e0f42336ca1f049e0f3c143466b8b4e2aa42d540e781ce033a311ca170bda256423d405180a228822e0c53b0af10a1650f8285150e0a3202ac05900aa0a7a1bfca2306fe123a22cc4590b81103622c840c8a1b188c286422d9c16188c116423788b208da0aac62302a9137611c84dc8463174411842178ba2085a25cc23902e612e465c421f8ba2087a273c5d109cd05f611c817c813708e404d409d82e608e404e466982e608e425c8cb283ff08e40b981fe833708e40b9819a83fb08e40b981fc82bf08e40b9815e845308e40b98229191d137e00584de8a531164294437588b20dd220bc459082d104622c84108a3f382c28f451d9c161472119c623046508d63118ddd0469199e7058e128ccb382c70a45418a7a15040a24663824204940a1412f81ea06fa096c12d025e050a330c43118da31da32fc95312ae28ca32ec73b0e6e052232dca1b0d6e1966393816a8caf268c2384655942e126c55983d68ca7287c15c8035051919464f881e88c9f09bc13a81428c87289c36989cb08d916de5e085b7177d19065c0853b170518fe2a788d48c7b05143da88d88c77049c10a81ee81ab289443380d508ed18e650b84b30eda11ea319c173047207fc618462d856a))) (q (q (ReplayFast.packedGroup 6 0x14043b9420784f2213a0fcc20703f125d63af884092e7069c362842c92e336fc119496f8dae0b8a30ac75b0af1026604c861489c726fc271496d8df235624b5cdc1046525a634781488423084447949658f6a19ca2efc6b70b7e1bf2240c5df0901089e1ea89a3040906560ca82268d2f22b4287439f8d2e22ba1ccc39f073210b24a5ca9304092516134861482c7286c360875f02c524ee0af81ba923b35bc42949019b3e131a425c2c5064a212a422c9b5108914f635b879e892b219c24a44fb8a7a13ea427c2cf0c011dce0a48265092d177600b80130ee5155e3b1855689cb1b042ee421f89ca087a0d9c1b3043d139e27284e685df06cc273420785de081a0cac2ef032913be42784ee9197213c6cc4853909e365a04dc09b10a5077665e81dc90a3313c42848bb9196289a3ffc91d144d1f9e4808a268cd30a043f342098d420822303c7ff117512d627c84b487731e1c1dc435986b2181a06dc3af01b5073602881cc846319a411846038c06018a499c2c5065216f2031ca1d0a36018a076c32b01da0f9a356c8a30d590fae19588ff13aa0faa0b9ce8502e524c6134832d0ff524be3b2875b0661123607685eb091924ae35b8756924f06e401981be91e723cc3cb41739b5e370c37b823502e624960aa8dbf123f367c6d4447584ca153c23a814885db0bb43ca44b9858a070a0e9c4b903a524762218241094d246e29682048a1f146c4e9850f0b52183c2a7832b11fe17f43e383d0922f0ca412985bc9227144424b483587a220d41d945c39b861bdc7178e1b0746170a22cc52108b1244629684a688c336a46e18460879b09a41e64889811a2222334cc6d0cd1243e162871c9203278c4cf842e9067226c29c883288eb1f1c3db847490ab35b442a48f391e6328a252c349094a0522479c44f190912f625e82308b33166436b455b8ab60f9a0e7ca27034a1f420e5cc9919361a1c0e781cb088923ae1158e3a919b20442ba48cb8a5a20aa25ec339097922ae35c88aa919314b41fc48c79a72287c5108d4d08aa1312060c0c10ae923166aa88b89187100c50c48c182a6051a45fccbb03b922f66268850917713f428a48b99ad6215235dca27134e1b3415445158d76145245bc94b1582253a230c6f71b7e1182242c72509090e361c68c7888c305540b94339871a105211bc23708c20ce245acd6b10aa364a459c303132d22be65b81d2859b289c3c882cc8bf717ec42a45c38a421a0c22cc5c308b122ae30186e08bbb17742fb87c4897f102c25f48a7936626b451948a5828a135e28b84d6913b115469b467793e2271c33b44c589861312449c6b90d760512444c087144a099428883549103287c196828690ff1edc46c487d862e0d4c3b84405943626d4202472b99321cac64d46d3896e16c425545578da6155a43dc71d143d21d613281f08da31f1c1c144fb8da213ea436ca17121217a419580fd032d21a60fd868890bb17b434c40c1818215e20b1c505136a058a2fdcd4d1442287c69c84550bf5146619b889b062913ee28c84fa90b70cdc44d83168c43105c310485790ae286242cc3af019d215e1fe8a208f2b1fd43ca400991620022426c089011a17ac31f48198f6e2062422c73904ed03fe3da83b080e703fc0394835955616b2419c709104322b444a4321943e0c84410482d87a215e23d3c7b50f9d1e0e0a881488c83041c1f145d1908a15e22ddc44b0b7513664268144896b1aec25a443b8a36274c3bd423989b20ce2116ca270876112c2544173906a1e9a003c8330c8220b43c1822d0ba205cc11c80071b9d18ce41686410c65116641a8458898b20cc26244b98c8220b425c44ef906613ba1a8c83306a10276320809c8cd31904416866883ff190441681fe82bf19040af438d905a0e32114c82d0c8208a226fc82d09bd002e416800b18d23202177c83505dd0ce641a833890ab20cc6c04853905a319a428c82d18c5213e4198d82908f1d7c23388470955213630188f6894f289c2538a750409212e18a8a5906350c4e1a080af06250a5e14b828e8b7f1c942df48479022211619b8286908327d42a287568c4320d41ba8620907f0ebc468483d92b218d44a4483b8bca199241cc82d0c82306c0ff44338866074a11fca1f028e08ec11f828c906f25643e545598f0a1adc2ac4835944a3a5c4ea8e98906735dc4198d77144a1fe46bc483394460b246bc4431992610c2418ca2713e211ba395c72b039e2872417ca230fe2226c244482d98b2069c62d4661943a321464886609057289c22182c504091f56052832d06290cbe50f8a2306360cbc3ea47d1944e1f4421648298d0638ea413c08f0116153a410c811050d206648388d6902712f411848118976285a407c9070ce9200e64c81cb19352006090812505051fee1a08099062d1f96512839115a6124a3efc1450d2612623eec2d306251f6e19b831a833719045d585b7033507f632081fc8f2f31e464687968fb30cdc2bc47d78dda35623eac50507c91f4e3a78cae8fa32a441ef47cf8d821b0c0a241fd8b6e07f23e6c51b10bd1f2e4a68acd12951f163228480865723ec56588fc86470cec191831686430c8419547c183a6328c65b47bd80a6051a3ddc03903711ec63d8846c806f0ba401b82f08f73288c28287b883a71e0c0e942318f0608c20eec78303b913963c184e48367) (ReplayFast.packedGroup 6 0x3442d1805101f602c420482a7143201743318547042a287425a8a1a81f71f2c0e684cd0696165c46a83e711a60f5438783df02360a4c47f40f384361c244a6814f01e603ec50c84090dae23541f388d300b601741ea8037055e0a9c1ef823b00a20a4c0a988f902360eca1bcc9590d7e1f8432583790bc61c242858a2486f324e44ac85b10b5e153c469864d0bae0de41e888ed0c251936384850b1449192e3e5821b0a162892307c9a9135e28ca2cbc64b0c9a15d22b0c8dd08e505fe4478635144e005c44388831116155405280b301621afc1e18959129a165c3a3858502fe1c242b088ed11de11ca2cbc88f0c6a1f843f187590f9e286a2a3c2a70362017401c86d6819b183c0a440cb82ee00943de4017802e1b5c0a7888b0aaa1c2406580cd0b2e286a215ca1d042a10aa157ca21055e292c1584017814a02c4059830f060e155400b85051435005e00b8a230002064c44788831116016c17483d50a8e0dc4513842f138e28922a3c7e30e3614b42a38a2f144d005e51180170002287c122819305d2286c1ea87e31446223c44584f909fe1db410d87090bc2020c50e8a350a8e1e443ff4a3592b204cc4ed4a2f8f22286a38dc9590eee286c27c84ff0eda17b410d88d50f96116c482854f12ce182438d4a2d92b20bda3bbc77708f118867258e830c4128ae12882e8830b36dc17f818494530f440a485110b55285650b87630dd211ea1fbc4c102910da6093836907ed284e12282e88dff285c3b686228943286c2f082bf0dfe1282508ca23065201b41744a0f8312065a074c1470316065a023c39302ee011c074402582ee00940d84a0d81ee06c2505c5ed134a04ca321ca2713e6201c3214a098d8a281e4d284708a3b286c3628a1b0bda1d7428e47018e02050a12bc5ed134a235211ec25704790f0651083270782292c1574a0587aa26942534817902e2892501c4ab0afa15dc0c9833705d111de4f78204854b11dc1528390940321bc43b8a3293ff0a4c4e5842c93fb029449949f78892362a312c229115d117e0c9862508bd19be362866e93b322b415e49c5938e2892332c5ed0cc9270e23584ca919b0ba41438193119927064d288070c4d263650e8785093925ce0a182d9005b198c01643ad98ee198464983ac90bb286c3b6885c906f059441b4319864e22b418c48f384d2287a114c1fd09ba30e445e8c79045223cc50d495f865202624aec959129123964728e2e918b0dd411c8194831f289445688c4830f310c6228a19031e061a336ca1f064a19b23d0ca27138e1e8226ac1a7005e135450e492b8dae0684017478d858a1e3240bc3270682164a095c27d02551e9e2a8881682571e9c5138a1b025626344ec44878d5e121a423c6b7143a11444b948218fe2208240fc5ef053d1e9e3d3835d07fa049c1e383cf143d206e0fd89c085270a4c51248178f0a24aa2acc5510ab1203e2e482f68f4f286c3ae8505080a17b431a8959138a1ed431c87ce8f3b1edc407469592b20ea22efc35109e10f2e1e582b7084d15b630780e481d303a40a3443b8eba17b423e43a98bd224241f342e78a06177a152c1b5078104ae09589f1144d04ae4fa812a84c710ec512413d83020ea40da82a4825727dc1ae837304fa04ac51289fd0ec614dc3698a1b02c626d42f6850505ce0f8c22f813d058a0a0c4ac814b0f4e1a5209ec7630a6e1b4c1ae85ed04c60d9c50f8a25102e153c2b681490f3a257c4ae81010e6a211c304813d0655205e51288670a220e3c4e1456d8ada0bda368ca2504ca1b440a442e78ec614dc369825d096612ac2d7854f102e19d440d881505cd205e40f881705cd27f64fb837306e215c450f827d09b60a424fdc8a9066127de13e8a1f07fa27dc1e78127078d27de31a8a1b13ee26d44fcc7b50d3501f650d85e708fa041c03e49f7943614143ae84050dc61f3a4f0c50508090bde2a788d510320bda4efc6390289277631683c9051d276e35888d48a871c242a149d9944e1b144d382a88b4b16ac55785a48eb31d8c3ac42d7824e0f1a091c1230286013416b4187830e051a4ebc5f50f321cca155c047055527464ac88ce939f259c519412b8256289c4e786c51435273e4e7812b144e28943fa83dc939f04ac4f88a2681c7034c07185dc825709f409549c9838a18b24e2c959136a17b4467412b94360944095835d136a1a6a4e1c31b064e07c2084ca250b9211f43998109020e1a941a18159146504ae09583fd143e29fc09383c68df71b0437d48a584ba2292095ca1b04a225644da85ed119d048e0958122938303dc0d8465582ce306a063c4b70956031c32a456b8ad60e9c28086be937717a448488d290bf146c13287c713a6217a4dcc9f50e1222524dbc5e907a126ce25984aa935b0cfc18b499f82da05124ccc51708e526562a78564932706d40c14991943a114c07a81b8931f114c1d4412f943a114c097416783a2059c42841918f0a06422ebc5f70bad1a561bf869504c9048e091814289b7013426d498d8fea2892108cc6d18ee084450d498b8e4e0fca47dc8ff157223ea301ca1d13a6180a4bcc9d30f0a143c42484d911ee23fc05689788e871d143a18946811302242f585de931322ac3848946930735bc27749798bfa241c41a464f835e06b40fa864f091525de0a786d6918b146c23b484f9442353422a88c48ee7)) (q (ReplayFast.packedGroup 6 0x4ac72b874f0d8a1adc50e8c8503a635044278d93129205cc14d82d305060dfc2978115075e277a007c4331436285c51086350ec6155c3c286b7040a12a403e8a2505a612b413280e507060a0c0da800f078208ec0a886d08867289450d855303c6029450f8a170ec61b4c60d85b70c02372c2198d89076620aa219c0a5172e32140e98d41109e364c6a68a2108aa07f426e809b0016059c63e84e118da0eb427384ed0c6608440ee86ed1ab235bc27788cb089213cc50e8a1b0256395c3b1871b03c610cc38c86c508d11c66254845302e518062a989f50fe21c62219cd4d144211540528b9703fa137404d800b02ce31f42708c6d075a139c2768633042207743768d591ade13bc42984f314361c6c0f281e3143a321429781d30dae0a0c6a082470c02213c6c983b302e5074e3198c6d082a07f40b38211143610cc0e9872b0d0e00140c346fb8df6286a320ca1b142e179c32081968eb3141450d471b944e286c1d98a248e33226c456829311290c0e4b183028e1717f42b646ab864e1aac3b447058c6a285a37ecc31172e16dc41c41038206041c37e46db840207ca363c251049e153c46840038e56000a125c24b05191ae625689c70fa1000e2278687143a000c40181468cef1f1c43584908cb71fd42c88a22892f2634434849c890b179c24240a18a06125a013c027144100c651384ad13a612a40d28a1c805b0284018802c82f328640bb8a4b02f1193631a89f51291192e512851b13a6276231fc63f0fc2253a31fc21b0f9517360d781ad0b9a0a0c01880a5059e28844b98a188aa3146c45687850aa216a2312c5f50f06061a30dc26913590b363f087e30599185631a8165005e2862307c317064e098a2f4c1a70d8a0a6a2f1c46b00060612075c0cb01d6051a2eeca170bda25642cb821b13b5120e25689cb069901d64d282a880d701ac03a84828bb7289c0fa84ba8baf286c27f865a8bab238471745a3858a28122cbc5ed12b204ca03bc3d5134601dc1628a228aeb176c0a3420392b2080a2aac66305c5150e0958a168a7b271c1858ac508d913ee07b868089af05544808dc08977289c4a583de896b15f440843dd944e0b841ee44ad93aa2892250c08f010e02343b9446f823225e2223ca21143e0aec3f544379442287c15d87ec807f285c25d803e839320440e44421901e285a207c26b13b9011e0238a1883ff27d42a1412382462862063c0c7142d074e0ff81d284531fc441941ff83fe08a2016c01100590f2e0ff862480fb01f450b408981220222071c26b0795003e00780e287f31e1429e43b38fea19da1b6c00f0bb90d36513834d08590aa6513846f15aa0aa211ec2670479081e1b6820686f31fdc27d430f8fee135a0c2c1851b690c2e3828a26803709cc4254019803600640c3401d804200740c3405f8b66185201ec4211165008e02f802300790a4e00b8a168467069c1ea897f040904261198dbf1b8211246c584c681a3284c511404180821eea02ec1a705262614216401780ba222c00b8a1b0a2a020c384405d9116220c00b805d01a20c3c2aa8a1d02120c2c51384a707aa110c50d825b014a073c35f829308a61db41e885e707c6042c08088fc8617005c3f187e1055d042650e888b1106005c3f187e100ba221c157810885ef222c4418887002e1f8c3f0805d02120abe50d85ed0f221db436342a78c260522084c959061e155451384a707aa02940d286bf085a16bc2d882930a9e19d446a8613136d0346491805d002e221c1878883111615540688a27055e0344491893900ba005c4478887061e220c44585550212017450f8017110e0c3c44582a70dae053c50d85150e11042650e8a27094e110c5118a1b07aa096c05281cf0d7e0dac14987770eda16d42d983d10bce259c08442af855e129c1ea80a50d7e16bc2d8854f0db62352157ca1d014a02bc35f85b11436217428a876d07aa1c2421b86b90baa128414980e4854f0fe40da80f3944a274c22340d18fc21f8c06887911435034600b80a51106155435f85b30b6a223c445896712c6289431384211435017606880a51106005c2aa86bf0b6216bc05880b300ba223c44580f3138e2892079c0f3134a286a0bfc37d0dd103ce217852d0786256431f85970f95034605880b300ba223c44580d10a5a05fc4e38a2481a3248c0528883002e155435f85b30b6216d42d7805d111e221c445854f12ce258c07987770c7e19d418185e30bd2265c38483d101a2186a0bfc7e10fc611b43c88a1a81f7054c23540f3933a1eba02eca210fc2005c443830f1106222c185830705021554513817f014a02cc05886bf06de14b41e185af0b6a16c42d9895906f2069c02e81fb01e6259c4b180fb0c1e0bda07dc5b10b5e153c07d83d50db6235207dc585034e16bc2d8854f144e0f7c14980fb144e069c1ef82930b0a094401b861b143216cc5108a1f07a21c3c0a987bf0476103c15784ad036a1c2c47c40fb937604741e840f38d7e16c42d7854f144e287c3e588370b2e07bc46a83e711a61a841ea82510aea0f7c01b84bb05260a3447f823b02361c6202eca27016202cc296895906de02940578883002e155435f85b10b5e153c1e18a21143e1f843f1888f110e0c3c445830b060e0a040d380f3034e289c05880b30a5a25641b780a5015e155435f85b10b5e153c1e1830f0616) (q (ReplayFast.packedGroup 6 0x289c01c837306e21b5a01cc00f142e17b402086c5144e1b0c360874d0e9e20f43c0895905021c2404b87cf022a1a6c46989b51212241c1e88038820b04540a240ed8c8a22aa020c041015e04142da85b3008202c4059875f0f420f0c4fa800901da25d42c281591116252432f89bf06560f443e388710fc90566007804113ea03b41fc8a1d115a154c0ac85690dfd056644a82f7142d04163d0855113ea2874007810505ee285a082c0b101660f0c41e8a1681db18d450b4041816602c402083c3144e26944e38830808301043c3405b8aca287a020c00f01da01d42a981e3042202bc05880b306de05640828a23058a287c192831b064e00e4020874900b605c2020c21101da02bc00780750aa6077c0f181e5014a02c4059836f02b2041401c8a23058a287c192831b064e1d7c1fc8949129a102402085a500a202b417e8669028a1fa427c840b0afa02dc0e6405b8a2e16a2020ca211446287c19282c5014a08443af81e503c6077c2a981810a2e01040a781450dc5010636b805b00820f043714041836206e414e841d051a2044501403994460b1450f832506360c9c0528b9703fa137404d800b015e2eac32a8c7d09c21bf463c84311a72139c6c580b101660dbc50c8e571b96003c70d81e503c6077c2a980010dae00e40b583f9055225345108d4d03ba10246cf817908aa13b4376802503620d446ac80511ade16ac42981811b5a1b7c020850700a6109436581851d0a170a0b5c635142d0416057800f001202943af8553061e119c25588a311421e1c0b583310efa1e7c08287b502e105ae4da830f07ce235c2f287b5114a05c404b894882b300242d785b10b6616d40b5854f136a0fec4ab89530cbe0d0c4df81590e521cd41e8847504be1b74223848d08ba1fba0b5c787001216c42d7854f038226c446a816b0f5907062d885af0a9e0e842d885af0a9e288c3e3816b07aa26944d58a270c120b144b181c107bd0e861e885eb11aa26ac304845b0c6a285a195c9ab0bd61cd41f84009939a1e244b38008838312b447f416b8b2e285a076c0b10166003c0f189f113ce27b4513836f0f0e0e8449a80ed074e0fec51182c502d61f1c47f84ad0e2a165c50b416b874e0fec19585b50b620f442f580fd11aa234c4d581150c12055c21b870f099e1fba076c787074224d405880b313e2289c1b789ed13ce1d2c3a980af014a1d7c007855302d60c3c23384ab1142025c0828115102a208c0a286e101da238c473838282d71e1c1d08935016202cc4f88a2706de1d2c3a980af04221d7c0ef855314460b140b58325143d05ae18d816b064e016c2c985a90a1e169c36b81810a2e02b40a78041028a12b43e488ff0a9e1c7a0b5ca23058a02c4059836f015e0294108875f03c6077c2a9831b064e164c2d4850f0b4e060428b8a1d015a0f040dc81c1083a0ba45018193016e153c0b583eb0f8e19721fdc9b510321eb41f34105936a206428288d7020a0cc441a80b70a9e1cc40aa43c181ee00e43708598874327b44f3874b0422003c45b840912c60e8405880b313e2289c1b789ed13ce1d2c057800f03c6077c2a981811556146c28b83c10ea61d7c0f281df00a206c417e80390dae00040a286e28783169c1d38609135626fc46a85eb106a1b7443880f707810e861d083a70c1226ac46a85ed142d0f060ac873d03810e8605781e503be154c2d485ad064e01442a342fd8dc22832108ca1f04d2288203ac075144d0676204819c801f003c1088a2706c60d9436b42db940236da108c0b1144a003c059852d04210aa650d879707f23212108c9f104221b1450d42118552269450d41d99006111434340e7933626f4238400f943e003c1348a2081a7034c073404b8f0e0f3c4a6400f801e288c0f1882b1442286c0ec89f1001e288c0f281df0aa61b143af8a190f0e287c1278293014a0c9450b86350aae287416d800f1446287c19281e514320a4c127875f0d8a27c40f181df0326012c29783af08f6285440882110ac50b6e25a828b0422158a149c3cf07fa0f1a025c0b31446094c4e286d70f160fea022c04b008a05e210fc28f066e087a145c4b50ba1087e1458811084e15da0ecc78703b21b1450d41d9801e288c50f824f142e18d44f881e503be076440883250cda1ba4108828c83b327c450b87630aa618d43ab85570b1e161450c8a1f143a16c400781e503c60bf423d83af0a5e0762108c2b90566288c192824f12920ee41498a25138e1e2c3c680370e3a051c14e804883b3288c12780b3064a1b5c1298a2504b2271416d83950f160bc20e9c4f90a1505ce1e78857078d05562d7886712250246047808b012228944e986d0801f285c4ac800e81cb2e5c0fe84dd0136059c63e8bab0c6631e4218879703ba1bb400584e1043e1154275835109e235346ac8d6f10a636b46e186f7046a1a0c71d852708b2393c72b88c50a86105c6178e4b1c6e388c0aa8dbf1b52364c42781d31a81003e05981d903c607940ef84230aa6078c0f280a50e36287c50b87631a7230c450c86d31756003c2a981e303ca029438d8a1f172e285c3b187591a72286c50c863518621b4c1ea84430c821bec1d08a25061e09944178dcb080a3534510845503fa137404d800b1836059c63e84e118da0eb427384ed0b6e18cc10881dd0dda35646b784ef1b12214c2798a1b142e) (ReplayFast.packedGroup 6 0x3aa03bc46d00ee265a007ca1b0116033400782c5059203c2007c00f00c6287401c8a05010e02bc06683c10aa604343a380e50292164c5108327115a21ea086c75f010e0f0400780e50292161c2f68a1681e314f451340e58b2e285a045c087019a003c0318a1d078200e40f1874f0e8a27c4513834d058a12b450d8a05011617b450b408b8b0e05242a787c70c2e04ca043c0af0782154c0458a1b0ebe021c3a9874b106a1c7a043c0870c6a285a043ca2103c600e450d875f1432018c50e81e5010e1b5c29783af142e033e4ac85c8810f0434066803901ca286c51382c500c62874078800f140a1d7c043800104f2177405785b10aa6145c0e984f90b56033c19387da821b03340f1803901ca286c51382c500c628741a680f10f3e1d7c25685b1014a02c450c81e503be154c02880b70b36167c260857d0aee13e419b810d0dae068c000814505fa17fc1dc8297091504360a780ef028a1a040ac8119057903c63af80af01160f042a987470e9a20d438f40e581ca1b1450d40e593e2039403a8a1a81cb021c00789f101ca25f4406880b14361d7c2ee40e5938e19bc50d40cd944603342a980a501ca1d7c50d40e58da6285a067c08b0782154c05280af01821cfc2d886f3106903360578a23078209940078a1900c6321450e803903ca078c2a980b3014a18046e580cd1446023c06783d5044e268c3fc80310da1033e51187b7120e16dc2248d89074638bc70d87390cea1fd469c8a1f183a3a146cf80e5144103360a4851102aa287c066810d0e8e1cfc3c486570abe0e3c45088a30662033c141852f075e0f9c4ac8a16819f089c067881503e20aa451040cd943e288c28083d11442205c13480cd01e2288c3fc848f0f6a047c4f8879505da1d0420e411f9446289c141814f0cf610744528a1a81e30c6c19b84671435033e33a8a16819b26d450d4063819a288c1e0800f0aa6029405783790f0a146c03180cf13a603c41e887691162047c4da8a1a823f064408f81631445047e0e081450f921ed41c8826510ca02dc255875b125e047a0c8c51b07a21da44588785038202a4260841d015a05243a2875b0eca12843968a3312c6254c4a8411f8cbe235a078c0911445033e3c28a23106a1ce44da8a1a80c7109405781e30072033451187f90fea10b451389ff036e003c1138785014a0f040f281df0aa6288417b8a21019a288c3fc803903c61fd451389ff015e1e1421283c103ca077c2a9831f00c603dc1f8855303be079405780cd14462b3c01c81e30ff21fd451389ff1442109418f8063032222c407b87f1019e03c448c87850a3607042ca8751023e197c0ea40cf9446003c3db83271442078c11380b103ca20fc06781a3065e286a0c8c0f7032203c21f8c83500a2097a17bc3f100a21a043f9878506f205ac17b846f1092162c3a1842309b10fc641a879d142d06de07b81b700c5097e2038a1883ab279c3b286ac81e3230c3d240cd944202bc06681e503be154c0ea88ad0322014407886d70002097a0eac3f1084a078c01c84830f0a03340f281df0aa61e3450f868d0e3a1b5c0ea805101e10fc62a987850a36070421281e30072120c1f8849f13ea27c44f68a27058a286c10287290e460f5432f8a1f084a0fc40f180390906018c07b80cd0782003c0f2854908661b5c42c813284bf10943c280df143503663b18436819b078c01c8483084a0fc406688ad0f0a018c07b81e503be154c057819102d61a5a066c0cd07e2078c01c8483084a07940ef8553015e018c07b80d90f8e23ec0b5819114420c9c12f89f10f1a0fe206cc42507e202bc0f180390906018c07b87850a36127c30180a5019a0f040f281df0aa60f4441a8a210ed20cac0b5844510921f2422380ad012613043a1814901b215f2223c1450d22286a1fcc71d143d097e513890f143d03361f881e30072120c21283c10aa6241c05787850a36018c24f88df019a029451083d1106a070428786ab1162097c49785d7029202dc2bb833706360b143c689f1144d033628d878501990fc61f881e30072120c4f883f90c8a191c170866f14350fe61f889f107f2286a08ec51b115a047221bc635108103ce45680f287e3078c01c83eb086e289c21282c514361d7c5028a1b09061b7438383f10bda285a222c16b11fd10de0f18039069a06dc24183c103ca077c2a984450e261c4421b80af13ea22b451081910ada0cac0b58809100a286c0b88988888b287c0f180391442289c24184250782154c05787850a361c840668432886f289c1e080af144210cc50f40df8a7e05c44ba40cd8aa222b406f80cc8867243c1e886aa823f245448c811f0c1222c43bd44258d6e286a211c4ab0126165220ec3d1106a024c255427f943a1e1428d827e881717f448488f881e328640788407880606c21fdc80913310fae513845306990f061e0800f12120fac4ac8a1687d7285c12b8a1a87831e1c007890907821e1c007890907d6289c0f1803907aa0b1410243eb91aa17ac50d43c194460f9c2f58a1a874317dc240432b80a203dc34040398072286a17bc7850a1d0aae510823b08060aac2ba41558a020552154c32704d20c6a12fc269143d092e2288211880e05820c6ca0f146206340cb41dd8566092a0e0c5b5115216a20b5c051081206c20acc947081206c2020c8d7156a234a01cc0410d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x110c48840218042289451389f100e9010e1378530807f010c01f40218042288c3af83c1142d01de277846a8043287c510802104d212e40028a2480431e140104037849e110c01b40218042097c50e89f50a8a01dc51281fb0ebe014450b863512b217b441e801f034a1c7c31186e3000a065c14087e11442102409c8811039a1bd408784cd0b12167c2cd81d3045e0d2c384814f0dc2270427282fd048223b447788df0d66075c3f2877b031212fc50f824f06fa1f440ad8475043d12fe02081310e1d00864fa80211445097e1628a1d144a12fc502875f142e18d44ac85ed0e3e065c12f8587020e165c0a444bf943a27d422189c1094d10b60a1841d94460cd403684dc867325b421640198f82006419c435b990a12fc50e41ff9a821072010ca250a8a1fc444d80210b36074c1aa81ff04510bd627285f080ef1d2c03b41ff89ca099203bc127143e28942618a230a061c140288a2107fa206c0fd82f50dc21e243be859b144a074c38485450ebe014450b871f0dc613ac4ac81ff06b6022c1aa85ef12c6227c03b450384e6001425c44c39442150a1c6c38d0985140617c818689fb285c2b389de89df1a940e044eb900a202450b85670bda0ff44ac82fd0c721a4a274c0b909d102f605e80b708fd127e2fa8230883b107424f44bf98da168419c80190f81008605c80b7004107260e684bf039113a605b857c89bf288c127844305e11376511824f08860ba226cc063195d06ee50d8c6d0d7a31dc0dd44cf858a0c944a24461944636242248d9308c110b648e86290859130e6468338881f350420740218ebe0082255c443094d0a4e1ae82928953204c00c823087630cdc19283b08827350c20941e783f61e140f3420b83ea1a22070c20901c2082a0eec1dd143d0b961ea82e48943287c22a8a20806b0cb401a449f885a35346aa4143805a050a126ca1f0566093216bc27d07fa0b5a0e8c7c10bf506460e8885118620642227c0af043a079a19ccc6d14361f04203844f190a0ce224ac2691441123e1ea89a507bd123630a83ec891712b422988fe890324242a782650a06111223ac44b08a218b2237c07d0b0e11b60a4854f10fd00d601a856288d318140a1445d9432013c10e804888b72eac22d430b85c20c2a22dc5b70139116660d83f888af10241fe894c888f28942888494888b288c4da848e84e3286410e8270887710ec50b443787f61982219ca1b0a0a26d442e415f82be2144618893a83b3137c0ec41b380160fec2708661036510b66b88852884f35c446544259ae213ba211cd6f1195068e37c81a2883b1be46ad44158dda068a207c6ed1ab5101e65288ae8137026c63d43fb813631f2005c09b00150fe6319841483fb18cc63c41d183fa07421f8c1fd09b9057e0af81d087df103c50f408b8116051206fc6b701bd00ce0198a18852709ac14943c193c2286a154c2a9143102661348098823b047451243b986821aaa079c0f314490c2633b8a24859b2b341664031938e00c2136c8070cb500b6136802c8103020418443af8f62289a1c8ca25115a0fea004c9ed0011038e0718a1e87171fcc4b243878d2603ca1adc8ad0d2622521a6cd3902cd077e69c816683b313840ec41b3917e06ca0ecc1df0365059e5108c1b03b205f404d89311756057c0b3834d18fa139c63683ac83b30d6c60d817d0136002c50d8c6d18f6138427383ad03b1021e50e8c83089e021a0ecca17070e28746428c91194e006445e8c391861006639580190f3207621c3c9f50ab10de63938154849b0934213435b983605f404d8caf05de002c2708c6d18f50d360058c7d09c10d161348a1e844b08c4463406b80d6051a108c225068a0842197c3db084d0c7e2728144861b255422d416188ae0582184c08505c219ca129c03b08f5070e4da861e8027004c006825303850c1642a8d4d09850266196809881a3064c27e87ab01a1047e50c804f0806047a038c03700e20ba2180c9d30f990bde481815685db271c50442e5934a12ea16dc39514490ac6135812705250aa602782f48537182c2bd41ed8d421d740f64297895a271c1a64279868202bc162831c84e32864027868084bf286c3b683ee844f285c4ac81968443205c1c7831683cb353451081a309da227437641e3865a09a43fd41df875a22fa0eac663005d06161c3838b110103ee07d818483830b6c6da41bb990a32320dbc3570951068e2748d4d1ab106460fe81ba82b303d412f40898ebe14144da8088825f0b14180411f943203d411041198fe21a72086c2710915034e1ad80d281d7271c3fa899681cb0f4418240cd8bd6042c39a872f0cbe2352045c7c30f661f7a043cc91194d01de179814880cb289c0d283ea80c7001451240398f321892010c5050afd007e4ac82e4801f286c28e89a51329001651081e30072003c0318a1d000a289c14d8a1903be07942018a1d006609544c78065061a0c24158400580c62874007803903c627c4002874d0c8a191c17089c700ed001651089f111e6003c50c840300c6287407a81e503c6077c0128005010e0c9c51084030042007c2ba8a1e810f021c3628a1a800b077c0f28063143a286400780f51442097c02889f1015e0f040f1808b0e8e021c00283d10b4a06044c880751435022e50d86c50f3d021e201803300ea286a019ca1d01ea009409789910066) (ReplayFast.packedGroup 6 0x1f8400b8a1f0f9e0cb437a8057136a05ea02bca1712b218d421d875d112227d43ab810f00ea259c443888b07e617b42e48a23058a06ac06c808b07aa26ac4d8848f146612b418480a90e1213943e2814911de035a015c057001e288450b86350f0225642f68a2500ea00ac04989b5142e256431a843b0eba17b42e489e713da287c498809f183605f403a8a1f12622eac0af83fb142e25643ae85ed0c6a172403b807f136a285c4ac875d0bda18d435b817a80ff19841348d9f08aa0d3469c8c85038a0ecc7428449136a372c3c0803b1cae00d40c281cb18da05ec63b87d3191a22fc3e08d4d03ca1f5c2fd8983084613c46d68dc30dee08d403f846108a606da04fc3a908420f9c1328511027624142dc80a10b4a04444fd40939292007c04b8093142e256403a86350eba17b42e481c5076626d403f817b0d821f3c12e80b681270f9c0e188df0c5e229203fc9330146027a03bc9b50bda1d7450e86b713a60a7c13f846c80af289403a8a2313fa2882023c46b0d4601da007c00f144204ac50b400f944a01d403f8a25001e0dc41b9857114460ca416283190056011c5108a170bda0b9c50f84db078606a40368169030216944ac815b120e24241e84047801e28941ae8074801f003c2a18a20801f289403a8a1f142e17b41738a230b46024c162827312b21d7419688cf04a228841fe870501c6094c2e4843b11020a140ee800f07a60ad4253843d04260bc442383ef03120ef402b8151008d0bc65118a1f05ce168c50b85ed0116024e51182c5065a024c22f84dc80ff01fc2a18a2080fb17242c3807d029101fe5128a2300ea0b1403f8a2085cf0b9c510812b142d0b9e50e8a251446288413e82f105ce190c50b875d0c6a1e9c05285ca85e30bc44fa82e714410bc65118a210a850b9e51289fd00e90a7e04782e682eb05d414f80f703f612720adc15b11a90326064847e84231144108428b944e0b14255426f87a20a2a12fc5c90d1505ee2e4846e813b05ec04e825f04dd0bb64da88190a9e156a15cc7b707c90aae4e4823a82e317d43cc817084f30f54178422f894213120fbc2ed144d01d651386c500e9071650b85ed136a17240d3846e82f7306c0c841718cfe061a0a1c5490285037e4b1895305ed027e45d809f12650366511882b088622ec1c08a108177112c21c40a98a12142c0a48193145626ea045ca170eba17b42c3805680ff09f44af4057942e18d44ac85ed0b2e276a015c0df0d861b0405481f700c6037c35b81a7144a036405483b300a200aa029c7370bce0f8a015ca1d08a60d5c21a843f0fa20b3c1688a1f144209a420180f5000a085433181bf0372249c045817b0176015c02982ab04120d04106807f0055037e3af80a90782285a06cc0a900420bf44fa80d90d8608a206cc02112ea09e2054ca2501b2288c50f8a1d004205c435b82fd12ea037c054833682e305c451040d994460364117806308a61b1451182c5034e12ec21e84410bd20e6c35b839901ea014450f8a2104d21c741568183067e0acc15b82b90c5a084c0df8927038a051a117c06301b20d3c36186c113ea1c2441e8a1681b308bc01080d9142d08be50f81711441087e1ab821e8443289c4e387a280d7117403540b9860a364a03ac9f100e9024e0d386c51055022e0d2848080c708bc5118063144e0ecc512406380c608bc511830f14490226642838c80c7024c117808b143e00845108a25144602244da850504d208843da87f3088a0ec413280b90772018c18b4221944a274c511808901da1d7c0a2854100c60e3c169809104420fda1c7c38f1449024e29b80931449097e0fe8c1a83e70d740b94093943a288404982d1059e07cc169822f1446287451089b50e720b3c168822f14460ecc3af8021034a14140458a1f00a2001410a8663044202ec50b84e90c6a25640a4886d0812207a0f9c22f144626d43af8021034a14140458a1f000a085433181f30442097c274861d0e9a1c7a12fc9b5145a285a0fbca1712b217b40e184fc806b287c13482b9006902ee10a81f3143e09a419686db005a02ec0fb861b0a5a158c116862c844309a411040b78f6a097a049ca1f144209a41178a230ebe008450e81a50a0a022c25f84190b2626d450f8a2104d214143af87d5000a13a428c8679071e024c05b86b914591066193858b063610a43ec438f84d214143af87d5000a13a42de84190a320e3c19385790cf2160c049877b0f8e1f2418f8148897f287c510826901160c4a1c3c2510081075e2df81d6845f14dc010875f070e289c36289f10eae02a41178a24870f287c0458a2102e309a403184b88117022c0b8853f144905c6010808b05fa1adc4ba80a902e20cde51287c9070d022e04582798c6a285a0e4cc6d18ed02de05b81c881171d7c04580930c45022e50e89f5144a12fc51080210a8a287c134875f0eae1b0436187cf0986085451384cd115a1a4c384869f1372022c511833704f2164c50b83fd00a2256438f881f02911336384895d142d130e0938a170e1220f225fc3f314490d2e2c3834a8903085400281f287e71b144f989c081fb03f40a443dd891e23521a5c54f00b5007600e85f50bc50bf6360864512e909be646801880431d1c010425f89022362117c64507b9087e16284430da9075e1f98148839b22e4213415b80820f545154139944e)) (q (ReplayFast.packedGroup 6 0x285c5128a1d13a6146c0118067115a1fc404a860700de02dc2f8406780da287c5108023143a28944e9851b001a24c42e68067014a0cb41348497029e079c2de83170c1e17f416983270f920fa42b640b781061c2410d828480df28742fe80bf034e125a036ca21143e0034011812100ce285c50e8083025228944e9851b115a1fc404a8607031e1c244328861050a144c2fe85e7093a1dfc3c785c701322794115890d0d4a1212033c0a505060cb42de40238186285c4ac85ed001e01b40d2879b042a008c5128a21144627f4456827f0d1204a40928837013209041408a1f066a03640338a21001e288c4fe802300da069410a8689142e2564445809880cf03cc0c0851100ce198c122865300de288c50f8335142e25642f68a2501a2241c35880a503d901be07d8a1f066a09143298a170f8e23bc46e82bf11aa02dc372806f0b92094c0a48153047d03ee24884ad11b60f72079ca23143e0cd450b8959144a22b41aa80f30082094432980d081e7236c2b040d9944604a450f8335142e256404c82810a3e20dc51287090d26053428b866306aa091432980d111b623741c840d1942e25642f68a2311aa02dc1ea806f05d60be446080d0818701b450b8959001e06943cd82150046288451189fd144a1a2409480990a3e1f8450f80c30271034650b895910ee21bc11c839481871e444e04095944a2014325406d814a01b2043c443123501b650f8a17143a020c51289d30a36008c510800f144627f42f68959012a25642f68a21001a28740418a2513a6146c0118a2313fa069c0d681af03ea02fc16c824100020914068870904360a142e2861900da115c1e183c7010e096438687e50d420b6c06c83d505d502560f480950d42049c09486190a3e17243f087090d2615344498333023a19c204cc12702522522043ca25143a274c28d8349094a153c3e3804102621f92011c0a5004501b6511824905b20714068821a8047285c510800f144627f456689ef144a22b40438215034a1e6c30a82e3041e09fc0f481ed024a09041008a1f027212342f689590b92094c01188db11ba242444681348047287c19a88d5008202dc502848f04a201b401184750519021e5108087001a287a043ca17143a020c51289d30a3628840078a2313fa2b3450f81e51446050c7178a21001e049c094812114da09040618a1f04ce288c19a82450ca6362c69c8167195e306c0be8c6d0136021c45f841506a2395c22a8a25142e27f456689e513de367c1d185ed12b220dc2578d4d0fae247409d8099143e099c511824513fa22340d38a25143a274c28d80f306aa0964477841f093a128c175886f05cd02660f685c901f6174c0fd8e1b042e1484087819501c61044727882912e236a404c8d93175617ec0af81c9073d030e511800f024209045368129024e287c19a8a25143a274c28d8a17144227f456689eb13ca07d40fe866303d207b40368203095e188c2f68959106e02dc06188dd0a9e237c3f282f1093907961658095034e06b40d781f5017e090416c8001048a034410d828503ca1a840f5870d0ec21294375859681a3289414f839101a2107c12c41e5943e06b40d782d9144607d41228241142e25642f689fd0b922234512851b01e60d5412c82db083e0baa04ac959143a020c512851b115a003c0f4868903ce08740f28809100a1a4c10d80950ae507ee221836308ed07161338a23048a000419a8a250a36137c0e283630326096414f81fb0fc90bc63bf82f283cb289450e851b115a0792165ca23088628740418a2513a6146c51089fd159a0cd412782f100020b2c1b1826709be11dc12c81a707221f9405f821b03f50bc65118443144a287428d8a21001e27f445681f503fa1a240f38365043a11dc16481e483f70a141ca41e58c9615345128a1d13a61c2c24e4143942e28840078a2313fa2b344f78143042a06943cd861500ca0b8c13f8357024a090417283ed0bda256447088d48287285c5128a1d13a6146c510800f144627f41628329111a03cc47a88e9093a07ec13f8a1f03ca050c03685ed12b202da173c77f0f1e28ca0c2c4171c9606142f989c285230854052849505c609fc09282908273069410a8a230d1209fc0928241083a04e214fc8090a290a162a6899e84ff04840d68688849722643b786d88473285c2f685c9129a0c343b3876f139d08be4d3879101d508ae50b83430ece0b0423e40c9927a23da062c0c50191088e38485c4842708bc263420b803a174a0f2ca23001a15240f2820a83fb0034511824108590796090800d14461524120841d0cc50716511833509b9070e0af8c1a836f21e40b841ab821e393c0d58194831314940c441ab8822038a0d4c1110329056e711815a831304bc7278195082204420c2c4d11c9905ee115852282eb08ac71e41698d06148a0adc6831c7905666d78dc4827736b427b400b80161382097ce830a5104ae741837482233a0c11c410f9d0a14a2071ce85047101ae053806a81b30d2c50d40b787ce056a054c39302e9028e1858a26814304bc5134037806e288a029c0531435027e111824a81270d6c50d404382b22862016c2c300850036006802c81170ce4510407f832207f203bc78704a5015e0b883ca80570d44279400f944a003c50b875d0bda256431a87810076288401589f50c9a0d1428f87cb061a) (ReplayFast.packedGroup 6 0x4fe6cf81ea822f1b2c08b407b8a4201ea08bc521027d015e1f881c307f6002c03f84e7117e10542ef81e91b6a36dc17f81ff10f2015a089ca25142e1db40e582e5090613fc27c869b0bba044c08b8472838f165c0eb41418ba604fe08786f7032a20a410080e2802b04fc0a081c68023004400a88c8819f100410c80ce8047394401142019c9e008a0fece251c6d07ee72b8236821f395c087412f9cae04ba0f6ce57081904ee4c1813a83d7109409d41e986a204ea0f3c98309e101fe03f843083cb0c1421341e3860a36520efc8b91b2901b62d8806c82b305645134087810e289a0e4c9e5039106260c48a1a80ef256c03b41d1942e0dac3b685dc83970b9434c41c9913e255c23c40ff944626d407f41c78532225c44a40e781ce289a0e2c6bd0e4a071a0dcca271396064417081b8816f285c2f68a27134a1db435e898b144e269405b880b101a17720c7ca1712b21fd44d187390a7614143b685ed031e185437f847d0b9215743dc82770f6a1e4408141bd943206140ea41bb942e1db430f86b50abe1772009c0b1002506e651386bd140d064650b876d032104460888a18823f091408f41af8e76201c12141339432085409941ab896616320bacc3102e9039625b80e4832318dc371418f834e10120c4c4ff0cb1061e1ac818594e618140d04183972e2eac2db83f8828716dc0a1412b8b6219aa08fc2c304f50446331811e80c3388c0308e37025606540c2811082fb01fc6464175995e0f2c60d41678cce27dc0a9416594460d0c0b3413182ca126a08dc13102360e0a0b3c8a7091102ee21e80ba82c314ec29b85ce82bf0c9c3aa415d829e20ec36b8251040d05661b783ea82a7132426b414d923e05620a3c21312d5050e5cb8bab08b104f636b81d4827314dc3b186d2826b0b041a1413386b211a2094c0b30dae0a0c11e411d84fa0d4a07dc6d3029103ce1ae82b081b3113c4008312815f09f4057834106a501b603683d0814b02bc2674093972e116a03cce2502e901861d18e4e807702c405988ba806b09cc25c400f9c9e388c71b81690c4100360068a2700c200d450b800f195e289437880c3138e08843fa8a1d034e03c410a80a50ca21e6c10781ed0c2a1a241008121024a03646c48a21007628841348a1e8077287c1968317064e12c401d892900f217b41c0837d04a6220203cc5ed04bd00ee5138a25138e1fd40618a1f065a0c5c19384b1142e08840d381ed0d9a269c0798d9f144a11245138a1f03be34e43788c1b02fa030c0f18bab02be10dc45f841506a213c4110832d062e0c9c30d84550646395c3fa80f113d2287450b81a70c2a07b44e387e71b960dec6a687d7123a174c37b8235091a30c449d80930bf6364c6d4866702f604bc0ca81110822393c4758e2f073a289450f8a171242258c478849108e60d0c0c082c1037a06e41eb8079007618b41ed828881e70e2c2ee40d9814a245c51040d185560a3a030ca2100c2288c0068a27144a030c078873b014a0ca42de40619442003c0068a2713de00d45118329014a16f40308591144a271c163866309aa269423840cf867e058205fc69b0f6a177201ac035001a289c4d2800f014a13545108a25138e09b4238407d9b6a36dc17f82f910e6061c03e406984a2093c2f689a513a100d60938a17001a289c51280bf134e1fd401a85ed12b2187c0678a21143e09a4196800d144e02fc4d38035142e25642f6813311aa28943fa822101e2069c03440cf944e27bc16a86bb044501a6052800d144a289c3fa89a714da04a450b8651062e07b403483270d6226042584035801a2894061800d144e287c0ef8a2108aa3534276803504d20cb400780a51b96289405f86f1143a11243fa8d9f1a72049c72b812514da04840948c1b02fa285c657822101e2069c328891703c6186c10781ed062e0c8c1008d8917560c9c1bd835102be13c421b81bb117e1f5c48e85d30dee08d40688a1d01ea100c1d580d90756100c1d2844d0c5a28c41ed80cf0305036609e81b881a338bc0c488eb0cce17b44ac8da90b92364c0e581d0819f057420d40bf944a02fc00680c3944e201c4f780f0817f288c0928121014a245c51040b78c1a289a03ec003097901ee4148e57035501de4f2824a80df17b44ac846c80db22b43f8885e80d31a8403e406798360642011ce57082100360078067034a08543448a17025209fc0118a25143e0a443f8888914420034052828303da02fc03487e1071501a60368a21143e0cb4134800f014a0034033821504fe0a0c18e833b067e06943448a1703da083c0948023144a0a443f888890d2a179c03b80690cc601bc2968247052a16ec197406d8046287c033800f034a0a4410a8689142e02940f68129144a1fc4456806d0be2145c05b807b12b21842036ca21143e003c052800d00ce085413f8283034a1a2450b81ed0252008c51282910fe22224456877b036a01bc0a6806900da178403b85f112b21722036c023144a003c50f8067052222b43bd81b50fe20d545108269014a285c09481a50f36003438482850be2054c34a803500da2584126814700d2232433140bf942e12b44e386b907be0f542f68959084102de384828480ef287c134832d02a61a5411d856300ed01be50b8129136a198c4648a2d0bda033a036ca170bce252423e89e513d61a94115406780da))) (q (q (ReplayFast.packedGroup 6 0xbfc0db823080072874512802b058a000c50b8a21143e0c942de871d064e09a405a8007049e110c10f81a50d72027c00980790a5614b417d8a1f04d2064404287c904b225dc0a24085930e278c4f4876d01ae02141d3854f096e280a042c98701ae17b44ac897b0eda0ddc24588d9126e184c10385c901f9008e01188c6800f32bc5cb83f1143e00ac51080a50b6e2eac0e181b31a7210dc45f841504d2004c16283251b3e115450b8079143a06946e58a25190a386c1d1800702b238bc60d819b02fa00646a68116800f285c2f689590746386c6578b9707e2287c0158a21014a16dc5d581c3036634e421b88bf082a0b14192800304d202d438e83271b3e11543b68dcb144a28646428a1d138e27a44f1897b130e095c42682fb1206306c0dd819b02fa362c00c808903fe1b2c6a685f9116a05346d486f702d2001c71788290402072c72585d90cce070423586a9003b12dc23f4007828223a433e40038056287c5108d9f195e2e5c1f880a50b6e2eac0e18437117e34e46428a17064a287400e8c1b02fa066c00c840f144a0b1438e8269043e027c6a685f90366105422a81cd03d6069471786b90b7a14ec1938dcb074606446188023118e078c0a68da90dee059c286817b11d6075c00185ed12b20bec3fa822f03f212c4042854f0c79000e6c584df006e131c2658db710f221cc17c8171000631b40034023972e12a46368458803b285c6578b9707e2287c0158a21014a16dc5d581c3036634e421b88bf082a0c9416282690026367c22a8079143a06946e58a25190a386c1d18c31013a03646578b9707e2287c0158a21014a16dc5d581c3086e22fc69c8a1d142e3214618809d081e17b44ac8e1b0366105419282c50b7a14ec6cf84551b96289417d89a50cca095c60d81bb0322362c0ff80570d9635342fc88b5029a36a437b801d1c5e17540ae81050ef1007661883a31c362e5c0f68829118e008c118801d0ccd03660ac8e2f1a9a045a06ace1b074605a4414810f0402038c0ca40239c360e8c01140d184d21ba205cc28111060b1446640a78eda0bec1f487170289027e51381a5058a00ec18a408983d2177c0ff8db51b6e0bfc28080888123199c097407984ea1c0a03bc413017101b65118505076e04d410340539432087405380ab0cc60444077819d11ed00c65118695108900ae50b8a230056226c29c81ab00da288c50c802b142e141444d85390d7e16d42d98031144a07e43b685810072014c3f882df102201dc0d2807913d605944b18955143e179c352890d032e055c30a8311060e158c15d8a2080f3288c0158a170a0a226c29c86bf0b6a16cc0188a250fe201dc50c8821002e0b8c3c98837061a259c0b2406d943a181c04a86ce80a7289445687f10a0a226c29c86bf03f201b402980d4807326d4516403180ee289c4d387fd13de0b343bc8303085d00ae0158a170866288a015ca23136a288c5128031142e024451382d3089236246578b971862019c1f881b3086e22fc50c8c851442287c1348a1d034a03645d585b7013a068c69c81ff005611546e58039039e367c22985d31c5e1bdc11a8d3908920e8c290810f032a038c10081fb116a35342fc4039959e289c50f82690eda11246e585051c361a542cb869b12b217b436583d1102a235416f85c11b3e12dc3ee85d3145a0c9c37b851100f603ec24988e91c5d00c651189b5144628942248d89195e2e5c618806707e206cc21b88bf1432321450b8a21143e09a40488a27143a069406c8bab0b6e02740d18d3903fe00ac22a8dcb0062367c08d85d30dee08d460d8d4d0bf222d46d48667074605ec087819501c6080447580791c5e132c0a08403098e060401c82248063288c51284491b1232bc5cb8c3100ce0fc40d98437117e28646428a171442287c1348091144e28740d280d9175616dc04e81a31a7207fc01582151b9614142568d9f0ba61bdc11a80fb00a61ae4193884305a20b3c04f877106fe21f436b866304a20d94077836d006208b40df8927070a10fc06840fb80f625642f688e511a9024650f8a2104d2285c5128a23027a020c0e289c70fea1db4282809106f203ec368853b07d212dc3e481fd05bd04f65118a17041e289451187f5138e287450b88670322063c09e81f90c621b241d086d0841f0e240c8820e827b0bec51189590bda06440c7863d03f2153a029ca1d034a08543b68505095a1ae416982cf05a2155409e853b06ca03bc21581f904c206fc0c0805310e902fe4da876d017e28b429981f8838f020c34a89b513f20fa444981f9038d06a670d83a3035104be4758525074604ba109ca27134e1db434a859713f20f4410985351365084e513820f8a0a0aba06ac0d50e65081e2f682268407096c41641a982d2056c097c12f040206a203dce1b074601ea0fec76b0c1d03ee1bc80fa81d7269c17d89ef01d61b241144141943a069410a8990822f1f5c2fc81cd0276045c3658d8b0a4211240a041f98eda1b4a011c5d91c96008a08bc8b5027e053408b40238a4a008c0fc41fb9b96249447541ed839a077c0a686f7105208040f58da90d9614840f6819503f6392c0b385d8839326c40e441c78eda17b40e341f983f607b40fc41d783fa008c0f6819503f60e8c725411b9446218c08d837e81f71db40e280fa839707b40fd8194807300e423282b30549) (ReplayFast.packedGroup 6 0xc50f8005004a0c9416285bd144100960c88003144a288c012838b02c62292012c281144a000c5118505000a14dc01287f9159e14642338679012e0974272802307a100960c88003144628941878005050226d4012873910b60c9c014802b0f922b2c17a8144805726d4223854f029213942f588a5022a23644ac8a168053288c0018139142d009629b8a230a0a1d7c4da80ff063e080a011ca23136a0ae2008c0d7054d002e50b80c5017a12dc24340038016000c512853f142e02543678190801700ac50f800b064a0f34510400b801628940018a17010606e2005ca250056287c1928003058a01e4005824f08862884134871d0b7a004c193852d0022146c4e98a1f058a1c74193875505f60c9403c8269002614b42de824f0046287c094814f03220512011c023143e0c9416285bd0a761c7419385b10cd613043678a168047008c12c86d7029e05140c840118022027c01d81ad03ea193c0ed81e104b20a8c150804904c606c4038807301f1008e28d89d3143e098c249840b072a137a008c443058a287c05085db074a0042005cd390056000c5128a1f058a0c9403c8a2104d2004c38e83270b7a14ec50b8015186235346cf84550bda0e8c70d8b9707e22eac2db81c307f6002c28d8dcb195e0bbc2768c1b032201fc0e388bf1b161f5c48e80570d96005c717807b022e1bdc1058174802f005c50f40158bda25643b6851b13a60bec12b8a0b002a1d5448483d10d9e086c33580ad02d9005e2a4836f03ea044a00ac6bd134a262c3454007943e02945104003943a00ac51280030186001c00a8a1f1442286400b8a1705c6049409087ff0f26093c3b6862306fa006650f832501a1005e50e802b144a000c06181a5000e00ec00aca1f1442289400180c30056029450e8a250006030c0d28a1712b217b450c801505c620dc092802b024209046578b9707e230c40338437117e34e43c98d4d0fae1db40e489670b92081c02381b3082a386c0038a1f144211546428bab0b6e14e404e80170bf2362c0e6813f116a053410b8025013214e44ac876d1106367c2c08da9004625c41728e2f01a900560018a1f14422894061802b014a005200bc89b0ad60f9a00ac53b004a000c0158a19144a030c5108007142e00547178d39195e28745cb8c850b6e30c45d5809d1a9a17e41f88067036610dc45f8415081e287c22a81cd115a14ec70d80170232362c09f88b5029a085c06a80931b3e36a40a38c6d0031009600189eb159a285c4ac876d14422894061802b143e0c941628269110a160401282511376010448380e50a9d009650b876d0b02007400181c912b2288450f802307aa26ac17481930d7e0b7c3048811095e0a3432482bb01bd008e2f6876d11aa15bc2a784b7053500760fc8038803301f44b84015943a069410a845301ea18140148158800f000c50b8a25018600ac00389ef143a286400c802b000628940758a19142e201c45682fb000e271c00a80c280330b8c3c9830d13de287c19280c301d60484092824109ba064c00c89ef0a72287c403832501d6030c22180690eda1f8c3f080b911061e4402586bf0c4e259c2da85b3134200f200cc959013100564f78a1f064a28740d28215058a005c26f80370ef210244ac89490132086c00082bd071225bc0c082f901de032c36f4007942e28940018807138e27bc3b68a210186287450c821512b217b40e489c1134a095c4268a0b0d921b34482890304461c2431f80010f92257404c840912ce237c3c9853900a60054456896f01de05dc0b58347003a28a2001ca170056287c5108d9f04d2115400183251b9634e45128a1d143232146578b9707e20f340098bab0b6e070c21b81b3117e105401182c30cc6306c0cd817d0032103c0128e2f186200bc0158a250006289c50f8a21142e0c941e68023059228741618025186238bc6578b9707e216dc5d581c3086e22fc69c8c85183605f40cd8019081e06cc20a8d9f08aa372c29d86d7029e35342fc81cd0276001c45a81df1b16231c24f803e805f00bc0d38d4d044217e46c581cd011222d4003cb97029a36a437b850d025e199c0038166807f271c0fc86d10b5e14140fc82650712029a012ca1f144209a401580131432008c1618663143a021450b8003144a289c16480f1064a0bec1278215080603d40678133030e18143158025029e034c0f7805900860ad415b823b02a2249c22683db06420a1c01f819f03221bfc0cc8145127e1abc3538968808702d450f4023995e00ac5cb8a1f064a28841e685b71756070c1f88437117e367c0d98d39082a28745128003142e306c0cd8c851b96115438e832702fa006420780431862008c71785b71b3e289c4e38d39172e11243fa84b113ae079c118841303ca231c2e981e30dee36a428680908047362c04481ff1c5e35342fc88b5029a36a437b850d025e008c0b340d9938e1fd40fc85f0808700ac50e8a19010a288450f871d064a01e41348013049e085420180f506b2068433181ef008605e4012829d00b202d62b1828f007e0f841068208810b28940018a27142e30c44d28959109a165c0b78e1b0056287c1928dcb1a7228746428caf172e0fc45108455079a367c5d582130386362c21b81b3117e105404e809303fe02243658c1b1a9a17e445a814d1b521bdc0d481530cce001e4638db51b6e)) (q (ReplayFast.packedGroup 6 0x30c0128a21000a28940008a271436000c17d8a1f04d6004c12783cf143a271c50c812705620ff410a835f06c2118c50b86d7029601343b68019023a06bc19383af1282250c49689e313d227c440f847b07ae07542f081a7028a11c407387c901020e24377801105be04dc1cb4005800628845128001004a286c00280c3015d00160008a1b144a030c0128a1f064a00045138a1b134a000c510826b144a00141dd8a17032201a437486ff0c62250c05140058746386c6e58a21004a287c6cf8d4d08aa2e5c5d585b703860fc4636809b000a0764276801d1b160eb445f8c850b42050c203808b03d21b2c50e800304d6004c50c80011436289403a80091c5e148461882d7142e306c1ec876d0bda008c69c88c7082601dc0a984c7000e056c007806112861722004c215000628841fe8127143e09ac012811f030a048c31581bd0c7613d402c8369008a036c1e980e0800b00045138025143628940018a1f195e13640d781f68003000450f8003144203cc50c40018002288450f80a5004900060028a2514360004001800906ce287c510826b115a14e450b876d0bda25640148a170eda14e451288ad0a7e274c00183bb0322020c0a286930e121f2424c83010d1e102c12880dd04dd000650e81a5000600241b98371143e2884135802514360f141dd83bf1432085450b85ed000202ac15486150dfe089c408818b0d0a1bd44b982b3048201aa000ca1712b2009450d8a1f000617b450e8a19000a00241e28539077606941b9837106ce28841358a25115a000450b8959143e17b4192896f00c618d400583871429002e5128827121228a2004c0050012289450d853f012a285c0c886ce8013287c0018a2104d6009450d8a25143a069414b80151432049c1fe8215078e285c1e983d90eda17b400b804f04220aa4138845d01ee1b74004800b02a2009c11d833d132603240c682c50175005e0128a1b143e000c5108a19142e17b43b6812704d60ff41e383d9143a06940028539042a00545128297115a000400b808d02a2023c27f85af0b02144451484b509a6014419581dd0152012416e80e9036a032200bca191436000c50f8a21142e287401281a504d60014093853907fa0f1c1ec85ed0002153c02d82c51409002e1da8149127a207a004ca17096e1672000ca170eda08540018127001216c42e484f9001618d430a821b02f202cc00080ef125500560128a1d034a000c5108a1b00ca0fd450b895904ae242c50c8127042a263c12a8032800b009450d8a250006287c00d803504e60c94162853b016602c418d83c3064e285c3b685ed1442005450f8025000628841628273055a0c943738a17144a00d400280b301620f0c18d8a1b034a02ec0104015943a274c28d8959002a005c014801f07aa08cc102818903ea076c2a7824504b2043447c82a309f500a605e812a8043000c1e18a050d3609440d280030786287c1398a19024e0ff416b82150c760f2402a8059054605e40778700803b28940108a1b0186000c00e81271431007650d8a17004214e444d836b143e000c139801d0006287c0f94021804a287c001827300260c9450d8505144a285c3b68029144e271c3fa82fb0eea00ac1e7824f0dd20b7c4128389070605140da814b08c600b4010402b9436285c0148a270eea00aa016c02d025900ae4d3879d0a0a289434a89f907a2029a014ca17004a287c001827300260c9425c82c50a7602cc18d83c3064e28840158029004a285c50f800304e612e400980b307860c94162831b064e286c3b68505136a101402e80bf0d362074258402b943607e450f80030bda1db41398505144a271c4d387f501b20f8c2588101020e042c363856507fe006409883c68053021c0f08172804b286c50c8025000628841fe8a1f04d628945118a270fea269c4e381270de211c41d98a1d034e173c05980b10f52084c50b4025943628645108a23004a00a45118a250fee1fcc0018127143e0a4c4da81a502c2285c0e888150d3500a650e8433142d009650d8a191442288c0128003024e287c1498a230a0a28940d28161142e1db44ac8009017e00c42f683e710ce14440aa87311146228419888b103e1009650e8433142d008e5cb8bab030612a2010c003143e118c0b9400f91d6386c1d1800e803f286c2f6885d0b2e235427f854a801312dc2d8857c800f077c0a68da90211000e50d8003004a27d451280070a7e03b4384883d142d001e001802513ea285c00f8967107a18d418680090ebe072451280c3000e222c441806c8013287400480030ebe009451283f313ea15144568a19142e064431a883d12b217b43c082810fc217243e781d310821c2401084e51452023c014802b14450026001802513ea002436086c30e1220f450b4009805e008c512802501860b1450f8325000627d4004883d142d00260e98963115a00243af81c913ea24e4491870911161e7c2f286e10efa23b447788df0922234c1f388d51402094413c402f800600944fa801f142d008e00180250a8a2894511889b004500965128003004a01d2015ca1f064a093c0bf828a8047288c0158acf144626d400485050ebe119c060858100be008c1e885b505da153c06684e30cbd00ae0048a230a0a1d7c23380c10b02017c1db85b505da219432f4029942e14144da8207018e040c0374025944a) (q (ReplayFast.packedGroup 1 0xff40938005143e09ac5128001144e271c0128a1b0186004c28d82fb000e1ea450b814b01661b3c0af811c800f28940008a1b016e00160008a1b144a) (ReplayFast.packedGroup 0 0x286c000800d143100060018a211432))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000500000004000a000000004000000084000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000500000004000a000000004000000084000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000500000004000a000000004000000084000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 86, 91, 122, 157, 159, 174, 204, 206, 226, 229, 231, 235] 0x8a40000500000004000a000000004000000084000000810100000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
