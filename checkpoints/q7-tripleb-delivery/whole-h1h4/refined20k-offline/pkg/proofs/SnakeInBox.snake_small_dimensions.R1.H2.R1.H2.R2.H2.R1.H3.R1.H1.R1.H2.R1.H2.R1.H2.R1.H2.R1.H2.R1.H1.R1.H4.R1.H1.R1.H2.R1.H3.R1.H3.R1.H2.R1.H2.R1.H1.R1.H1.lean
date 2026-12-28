import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x11519b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x4f01e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11b806)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd65a5348)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11718f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1722d452895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b4558a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1181ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c1380)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd159b244)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11e88c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134838))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb956b236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120890)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd4da2246)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f88e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x114197) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcd593242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc59833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x124898)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a)) (leaf 0x1de37c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x123896)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4d82302)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10d197) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x16e29c4b837) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61cc3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1540e815)) (.fork (leaf 0x1762d459833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x121812)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394668c5)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb255d2b8)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6a054)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466891)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239452865)) (.fork (leaf 0x111195) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43b869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc6d8623e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1121dd)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12781e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xce595242)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10213d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10e1e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc7d8830e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123816)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc53837) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12589a)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcbd9031e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128820)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc53837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc024e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466851)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x10e195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd55a3246)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc658523e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe0dba372)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x115197) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11d88a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcdd94242)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1d9)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd45a1246)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b235462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11f80e)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x121892)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1a233c668cb)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107147) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe45c124e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6d66234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc758723e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744c821) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12789e)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4778b1)) (.fork (leaf 0x11419b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xced96242)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023846c8a1)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8e1718a4085f31a24343816285bf20f416f42e98e2a2bc438d42e38b822b5c2e142e19496073411042df9076058a0d7c1af148903a6074810d02cd0b76402880714b10b6e1d68aa3075d0b664408afd10f50b5e09f816685ab1fdc57b87f4844b08945254137826e2932168c28b03fd08861108a4a859b19fc4f586b6858b21040b142c3830a11a2160c67f05390afe1bb81fe854b0a243fe429f80fe145c526405d87520ec402e83c502c9056652281590812077214ec9ed0d6d0a6e4f4882510f10a664bb82978352291214ac009141225d44f18a268527291c40288070d361a8c4e089bb14b21b64148c6d705110a3e4e389cb05d90a364d98aff135d0a2e486890f02c50a26404880302cd0a1e16589e910f109fe2cd8a3e84ef222413b427b86860cb413cc2d105a6058209bc13710ce09de446816684eb167c51f4273823604740b24137949a218c09b886684e30b24162816084df01e4076426d854e07f2135c2cf059a0582134cecf1dbd07a60f48d2c84cb07a4695426383d234a2130c1e91a4d062e0c58c4084bf062c61f4259831630f212bc18b1875094e0c58c38831b0634619424b831a30c2124c18d185d09160c68c2c84870634615418f831e3052120c18f182508e60c78c10846f063c6074231831e3032115c00b1809089e0f08bac843307845d5421783c22ea2107c1e1174d081e0d18b8a83b307645bd420583b22de20edc1db16d907be0ed8b6a83332d740f78199169d080e0f78b4a840328e428c41ff93d224e20fec33d065907ee3be894b0f21044e0898a4083d334840008d2283bb069452240239482043c0118114839f01e403941bd97062e140d0c515148d063e604816d181506366138c290c1d062e61a817d186d03162b380c51495041e5fa8bf3178e2a345e440fd97ba03f45ef400b80162fbc5ee8bdf0312002c0ef81e117de041c5ce8bad177e002c0f081a317de041c5f88bd517ae2f1c5e48bbb175607ec5cd418997622a245d9410797be2f745c98a7b1729002e0fe810703c22ebc0ef8ba103ba2e440ec8b81031a062c0c781a1037a06240058edd1db62c42005c00b163d06260c48b2c837b06f459b41a183422d120c7c18f16a9062e0c58b64831b073c5b9410783c2077c0d181d903b62f0c5e28bb117662eb45ce8b9f17262e545c68b7b16da041c0cc818d169a2d3c5a48b3d013e2cea083cb5d16ae2d6408381e883fb07840ef81a317b22f6c5e38bc903e22efc5d68b9f03f72e2c5c18a77170907c65e48bc717622a0c5d941ef83de2ce40b48b3a83df063459e41e98b6229020f0cba302ee2e920efc1a303ba2e3a0d1c1df03c2068c0cc818d16be2d845ac8b4d169e2d2459e809d167507860ed8b6e83bf07645be41dd83ba076c0e78b7083bb07645bf41db96ce000c5b441d996ea05ac5bb41cf8316068c5b1418b831e062c5a9418f8342063c5a141a1837a068459a41bd837a073c76d8ed9161d073e0058b1c837b062459541a3831606645a8418b831e062c5a0418f8342063c59941a18342068c76c8ed71619068e0058b1a8343062459441998316063459f418b831e062c598418f831e066476b8ed5161506660058b18831f0624593418d83162cbc0c6818f1da63b44583418f80162c520c6c1891645062e0c5818d1daa3b4c584418d80162c5a0c5cb25031328ec590400b946e2c4a004c0091582002a0c3c009157e002a0c2c009157a002a0c1c0091576002a0c0c0091566002a003c0091542002a002c00514d2001a0bec00514ce001a0bbc00514ca001a001c00514c6001a000c00114c2000a0b6c00114be000a0b5c00114ba000a0b4c00114b6000a0b3ca3d147229520b2ca3b146e294a0b1ca39147a29420b0ca371476293a0afc00b146600220aec00b145600220adca1f0015055e4fd800a82a727e4005414f93ee002a0a6c97d0015051e47f800a828723f4005413f8f1e001a09ec78d000d04ee3c5800682731e2400341378f0e001a095c76d000504a63148006824b188c003410d8c42001a085c61d000d042630d8006820b185c00341038be2000a080c5ef000503ee2f5800281f3153c00340eb8a9a001a074c54b000d039e2a4800681cb151c00340e38a8a001a06fc543000d03762a0800681b714fc00340d989fe000a06bc4eb000d0356274800681a7139c00340d189ca001a067c4e3000d032e25a8002816f12cc00140b1895a000a050c4ab0005027e2548002813b129c001409b800e128c0024099800e12840024097800e127c0024095800e12740024093800e126c002409180061264000408f8006125c000408d8006125400040838006124c000408180061244000407b8006123c000407188ce0022037c465001101b620e800880d70da4004406985360012032c2970009018e149800480c309dc000405f82da001202ec1690009016e0b3800480b30594002405782c60012026c1610009011e09f8000808b04ec00040378142001201ac09f000900ce04e800480630264002402d80da0002015c06b000100a60328004804f018c002402580be0012011c05d000900860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x310c62441ef83de095c1228237183907be6218c46837b083c23481bd040a07bc101848c885339fc4bb8e80828305b40aa8140800300043cf8770853b27144e589c7053a0ec21cfc16b0146022c039435b81860724128847b04590bee4a38949085610a2004c009073d0afe00082fa83f70db415f411980120d6a014c00503f500965208029004a0462276ca3f0b322b3413a44eb948e1a8c56786a085d30ba452544e98d3e291a273c69d148d13963518a46800f001c3b342ed85da2932271c0010ee106160c28a00890b00143c84187830e1212078c0f1147d13862cb8a3e89bf165451f44dd8b3228fa26dc717149513663898a4a89af219452644d590ce2932266c181120113260b6814085d70bac52642ef85de2932178c2f114990bd617a8a4c883f05ac03940f581ea28fa076c0ed147d03be0778a3e81e703cc51f402f82d200ba0d5c1ab148905be0be816e8307060c20f41a7834e29120c9c1931485019e0018066832b06545214197832e290a263c16d0be5130e0048a2689831c6452544bd8d36291a088c1111481043e0878a40845308a452544bb8b8e290225cc16b0a0512de2e08a40896b172452044b38b862902251c71b149508e62e28a40842f1c5452541db8e22292a021c043148502ae11c80ab17fa2ffc5fa8bf3020e085c0558bfd020e2fcc5fa8bff0bae29045ef8be3179a076c5d880c51765085e51f812317ba2f8c5e681db03132ec405c8bb28157128c10b8bdf17ba062410b8bdd0966128c05581db179e2ed41078469037a08140f7848d04062d1c5368b488967085c5ee84a3147e2f245e680ab03b506265e38bcd0312076a055cbb101562eca159cde10826378a0c8c19114850ab615682b302c112c64f5867f08b112be06080bd02c112b6522815503b912ae5228151036606ba254c37502c1045608a8a40894f0fa455583e6891b12345ad4217842e2f9a18ac3151d45129618a8ea08947085c5f441bd837a2e1a234c469172d12865238511093f291c364869e893b33243668cca893737844478de2893309c41a08332892f00140b244959a0e0784682449399ae33246658a9e8923363c4058d90891f0cac540833488cf0a0c176429d8506293202ac05509aa2902133c28908ce059a0d6c1ad1489096e4e089bb14b108ae1f48aa507c10866445888714b1081e296829c83e310341f641e183c207c41338a4483e31d3c52041e19496096c3a98a4083bf292c11982228347075c0ea8160831f14b42e0418d85fe223c526418b82d212da07eca470d462b8434f40f7948e27142fe869a80c3011c0308160819b182c36386ba8017123c248818b031a0764612818f0432081c00581a303be07846028bf3180e2ec40f880f717662ec45fa8bf317062e140668583147d03de5c58b9f01fa2ecc5d88bf517e62e4c5ca80f70b46290207ecbad17362eac5e08bd501fa2faa103c207177608ac0838bd0843308ac083821917aa2fb40058c068923310c626448f98be3142120cc4318950766120848f042e2fb40ec821917ad123e601821717ce2f745ef8c0117ea2a3c5f9421783b22f4c5e881f103b706645db41d98332081c5de4199842e123c24881d903b612340cc4491837a2e22247c469173112362468a4116ae13545ac448d96ae01545ac448b9a26001c68a44899a9600146a644879ab21e646ad44839cea0fe473b44819d7e061c76042279d8e00247644219840e2f04113846903be2e72103c219090206f4103448188d22e6a0decb83148e2e140de829f147d11e61b6805c88df29140db8049052d11a65c98531172906a65f98bf50bca177c0b341a59b1236746cf8d8f1b22360c5568d7a80af29140d28057035105de0bb816488cf1dec3e944658d921b1c14444638a1a1a92230c6a1148d0f3672c83cd1cb5117e22d86d905b9117634c8a4688b71b74370828888b326ac57d89b2889729042e2844b08af17440b344538b3a28fa02ac055148911461fb83730751113e1c2838302c1112e52085c501b6170221bc44306e210e2216c88305ae21e2215c5e10bc62962214c94d1292251c4a581670bb6177452c44259cb2253c72d441d87d22aa41f1441b86ee0f8a20cc37707c1105e2f385e914b10b1642182c4862b3a7474f83151392293220aca4b0e9219fc38b4413913e22640b3440f948a0a642078411952a06aa203c6d514b110164a8895714b1100616f89aa87f731f464943f38a421af21f8c60d0789045e08b8a4087d70df420483e087b3220c56a88808447088c52543c787a6295a1e2c9eb051624f21dfca4104aa04621d9c60d05a10e5640a8394875b0f8455a83e4874b27a4145893c87473a240c18e8a873f282c513439d9536088a16bc0df05ad0e6e72c8e5b12ba257c0b343958baa2402190c9e906410e06520825d02310dfe08c8a4086df059c3bd886a86d726bc57889b486d30cbc557832a86cf36cc6e443659c42060471143639d520d8a181c3031d650d8e1818eb085e70bcc52643619292251c52c435f93d6182c49c435d8fd61f843e6435b9416278c3a68a2686af24ec582893e86a727a443c43258aa6140a191c8d911920cb2190c2df10f10bce1788aa305e50c6e522840d052d0c6672c83c91cb50c5674e84491d3d0c463e58af70f910c3e44d8a5886073ab40c28eae85f71e6c42087730ee1)) (q (ReplayFast.packedGroup 6 0x291c36382008cab291c363860308c1194e39f82248ca312f408684e88c9f00f401742e3948214b4171443b887610e2326ca4b04660892325c3f707c519262688a4504aa2902323c1dd008a15522f8c2890be2059a322c05f02c9190e14481670efa1f4a320c903135d18fe4f5813488ab115421c4073811601ca03ac08700e904ee525824f0441037e43c813b1106037c0b3463d8a5a21e231dce530a7e17ac31cce611cc60c647248e4c838b31dc0e28c788c6f183c35f463598ca121a319c447030d0fce6e08dd51bd507be144846507e5066614487fe820f066408381ee8c6309a402181bc8c5f31dc0dd8c788c5b14a40b1462b9c7a3932314c2071481189e64f8ca68c4b1af408486b68c471dd427146218392072c0b0461f949608cc112461d821204a41ab461b9b72370230ccd2f050a34c21a6ce09069a382a1e1cd2f0f0634c21e0c3c30781185e44180df10f1185666486df199518064f6852d040e042435e45a78d8a180209ac6c70b4d04ce5fa8bf3026604d40b24613824a1182302c605148118460b185f7098d181e13b88848c0b095408746018d9629622ffcdd91bdd01d603a841e8b670abc2d945fb86aa29022fcca4b04aa0882028c0510b1504ee441813b0ffd17162e2827710fd0b8612882e08beb0a243ff45c595aa17122f9c341065917c63be87ce8bdf3944730448f86aa123a2f6c18d02c917ae2788469060613cc120836304bd0f061e08a568bbb0cc4553832c8b9b1f3457987ce8b97142c25c45c98d921af22e3c6c90a4a1af22e2c2771105170e28384b886df293409b82770a220dba2e0c4c50ba2114a20ec3f7083916f652085cf0a4612ea2dac3f703e116ce20683e08b5f29040618255022911264ea84491499039625e80e508c1079e0f381ed03b902ce05780b302c116b64bb83e48b5725dc20687f48b53074c0e885548b4f182c35f45a5839a16522c6c4430b19154614486d30aa1168e25f818a89cf0a243ff42018c06139a03fca4d00fe08022cfc905120e058a2cec77709c5166e1fa83e28b33148436485978d822b8c35e4595816a15f22c9c1c9028116464a5894d02cd01fe03f81a1834228fa2c7c1e1049e136a208ca4508220a5a2c6c449135912a61b984a88b1700e4059802e8b1305240cb458783a607440b0458583c2093c0ed45838e8a1c7c26d458182aa13222bfc1b3036e0592233ca4d08922934138833d08cd15f61278233045915ee1fa841a807700ec01745678ad212e21a6c34d11aa29322aac2b5056e05822a9c9091216058a2a8c2dd0d9e0a222a7c90909c503d651f80f514ea03ba2a6c3f505420f9a2a5ce3b1c9509867188e0d04c115266f38df88a8f36f46eb45459b7a37422a1cd951b5515066b58d7e848b35ac6c24205840a091228ecccf19c913e66678cea89df0fc465c4495994632e2246cca3197d0e561ca8c92846308c4637448b98aa31ba244c23118d1121e62a8c688907120c2778ce68907120424a8cd089030fc42468cba87e30fc42458ca487e30e542448c94872b094c2438c7e84a708c41298c6a839f05ac008826b039d08c6121823118ad02b64678181072901ce0b580ad00f2072c0394325907a141c0b586790a520c92046c08d01020fc21d1c9f50a3906660cc84f883df06645f181ef09062fea121c199048612045f2431587460c5227ac3a309e913c627884f48a7f395c733453d9caa399a29dce571cc914e672a8e648a6f38dc72345359c6e3912299ce0504c914be6ef8df48a4f37746fa451f9bbe37ca28dcddd1be514666d98dca8a2f362c6d045159b1a3682287cd8d1b45142612c8d7683d333c40f4450599e607a2281ccc719b514066628cda89ff331c66e44fd993632ba005c00b191513ee0058c8889f32f8c121419989f206645dc44f9976a2f3a113ceb7044d097e75a822684973adc75d42419d6a3aea055c0ab18e5080e0558c70801702ac0058c7483b3080c62c40ab89f2090412f824b0156076461144f98406317227bc20318b5089e75c822686073aac18143159d360c5227ace990629129674b84a489e73a5425243a39ce60e8a278ce71074511a67368468885739ac21542659c260992131ce1104c50d9670783651c2e386a1b2c3651c4d096669e825884af34ec12b42499a720922122cd35048907a668181e8846f340411b420f99fe083a102ccfb040913be6668495996e1236650848b9922122663d848798ce094e1188c5284872fe40f742318906121c129824318362fdc118448798863112241cbe109032ed45e541bd969206f2134cb470379089e134822709023b12113c2271d9909a6134848309023b0a241c2271d950e8e1d18e87090639f21d1c3a31d2111a62348e85090639ea234c3a31d1d10ae2158e83090639e2215c3a31d1909961328e171c3d09961b28e2a84c7098c70b8e1c84c70d94714426184c2385c70c426186ca389212cc25904c234fc6a442618912355a12cc4871ac9095e12b82591a7e351a12cc4891aa9095e2438d628493092412b8d3f1a89095e2448d528493121c6b04245848a092469f8d42849312246a84245890e357a0f4c1e9048a125468842458916347a11bc265046e1254687423789163472107c263041e1254686420f8916346a102c261040a1254685420589163462101c20304b202ac60f82488407) (ReplayFast.packedGroup 6 0x96472882690a7e38f42998e39084a39823b3ca4b049e0882220c0c1009e00ba21ec43d088206e23b2c441030d03d651f803f01e91d8e1b6876187ee0f9a0fac1f903ea07723afc9c7104a26ba3aec2af0eb710341d64759941e20dc4d5462799ae124c24e86268ceb292c33a8a7f02751d5e6c788131b211d3e49c8b011275152e72e8e5f084a38e42a547079cb2396c4af874e8d6b283c35a467981121c1a33bc6770cf2058a3aac60d098d1d4e41f89aa8bc3112422189b28bb7176c2f0839a8ea333dc11f8cf4815702ac6328c6c8e9f39643568e5a8e83291c4e284bc8e7f11cc39ec2c70be51cee23d80b506d11ce614083a68e6f155c52046d79186232c36b806305d909be51f8161016609ba051c0a3039d1cd62b4856d02c506e60dc81b514ad1cce43c8af910f51cbe45c879906591cb623d822c8e573714343ce611bb239446f787110dbd0e76525839d04490b861708a4a8b6719440b34537907621e2136c83f04d90c3e449830e8a0711ec2d944ff8a0613fc6648ccb19822a7c6594535948e271407240e389ba038c27043c38ae61362132c265078509261328534841f083c12440ab8156321a1e1c6870a6d09663438e4284af095c1e182591af11c9612b8d748dab095c6b942639c06098a338c0c70da9156e05c855b148115d605c8575148108fe5218a470e7e08fc51f4573817215cc5204619811e1862233c9c708cd17de2fb8a4688bb209422e40ef8e4e03ba1a4c449069116262c48a428c471e4c31142018402291a329c7270ca5169623b85a48b07160c525454f9076153a285c6710a16159a01dc2ab0075166e153859a839f00340e74039809e00e2356c3d70d59135626a8a4c8e43080c3818220891713dc245471b93d226d238cc9c713611c5e4f689b0817702ec20f4715898a1f42320c82513d21902389c3f507c51c4670082628dab03240b045fd8bfa131a2fbc5f70d8e139222ec9c70cd61b521bcc37906f6058219bca4708ba12f208bc355066d0316063841e817f02ec05f8160817302e40628a3e822b290408a8a6f022d0d361a685348073029401c41338266126c526470794820454538837e8d1737ac1b2c68b1bfa0d920e3cc77038e31e2099cde1060a378a093c01f003a2fd45f98133024e28fc2eb8a408de71d2452046ed842e2bb426c45499b1e2ab46c842618a920982375c33d1499177e52581db15b213022e1c1230bbe28fa224c449148d157e334852b0b8509465208251022912e62af85070cd212e2078c0f1147d1176573845c8dcb32cc24e8cbd19a51b8e06385548d1b28fc5e4868c897320e429584b8892733642498cb319790f1e72c8e5b079a0f1a26bccc909ae332a370ca430466064a34ec28b0d39052e0a58a428147028c05281608d5b0f540b2895d0d590d264e383488dbf1a1c72046dd881a07722a6c40d0a991b6e52682810da504460878a7d02211b6629888788daf232c46182f08dab27b44db46d3949a0bd453a82ee869329341418a4d06920bd2367c7490d6d0a7e393851309c1068614f81a08d9b19cc4e389b68d6b19fc4f589b68d5b000c0b346a5809206ba351c9c5136d1a8652281ab14de06b234fc9030d3b27a44db40ef947e1cac521803f01dd1a6e521814b032900c60898031021d1a662488d988d2f0d0416585dc8d2b27ac4d5464d949611ec05a864c88af173c22b423985060a3a090ca4104722b4425a411f823e048452b469180d20592346c107048617545ee463b84e217ca30cc5530b3917ae46788d714b110a60c884fb09c509a6214863a83b309a46328a451486314431781d918da3202299c4290bd50d361a6853284c318641a68260885710a42154365869a0d9227bc26909ed08161e1820484930f0c12442578786095a284c3c30a1108c613481d8837b06f41348230815709a405544ef84d206f4277448184d206f42404489837a09a4244448384d206f4241439584d206f41ca425384d206f4129424384d206f4121410784d206f408343f184d206f41f88cbe89fb002c27e44f1885213c218ac429062913d621484f488d310a423445378c3214da29ac6190a69098e1a6826284cb0d3470382648d17186471946878c3238d2142c55d0ac2058a0c8c783050a2932013c191004e065a26bc6e30dbe059a079ca470cca1b2407e40f181e629ac07844d589ae2bcc26a464193861902342c06302c90a7e14f8a4685470a8c15481608d0719fc4f689aa8d0329341a082f28baf2fd42eb8bf283132ec45d981890ab628fa33ec591120624f233dc47b04d919d6525824f045119be0de826918ca0e52336c3e3156e0f92331c7a1117d19861fe83e68cbf10a472986390a7e13d4234865b860613cc1b1865a8cb31ae457386b689f71e4c3cb8162840719b4523400b84d213ec1018c630c62196400542038406002a318c62f189d186671683771c5d09a660b8c190296290a0dec1bd0c6228fc265826887870f0c30c8a4c869b382c704834d0cbb236451f465b9d7a089a32cc1d90155187e52580a704aa187a32bc0b50be516260d985888cab1dcc27145d597ea048c5f9456b8ad615bc0b14039807200ba04fc09f013a12da2e0ca3f0ba213142e085c995961372290c5210b91174e2e985d514b117062e08a3e840319545658200889729040b384d108950fb620483ec8403))) (q (q (ReplayFast.packedGroup 6 0x21963928d86873f074c1cf48638a261c9c3284765847a1d92360cad50d8121865fa841717e5217e0d1823304592176246865e84bf27a44a142418482097a42dcd6f10af1b94107429f947e234c25f829e8f7708cc3dd4855820e121a429cd87109f36743d2484d9b9a15123dec2c70f4f0cf419a47578116107a2a0cddb0a8e1ef226bc7ef0f4e1d5c2a084d70a391f265238c9d093a1f22425ce3f1c9a398c23483150496089c3ea842b06323972414cd6704891e7e4f8874e8a0b376c6f74245848a12443f740a38022004c05142578a0a095a3b5c76b04ad1426282850886071dac284424b8606092a120c303048114663cf85188ff31e7c6e347a58f3e3712055c0ab0f491db6677876c8f47320c3d147798ae61de22bac7f91495112e411844a84ff15d413f45fb8aca17ea30cc37708fe0fa2214c08f012210a2235c0830c310fb61b683f707d90dee4148a4a83a30dec0e8434588d60d12027c907009d184e3098a3e80cf00fc08e81b70092019a3f3c51f069a1f9a1e8c3cf07a209ca424c60f12751f9e6e08ddb1bde151c3f34843918622fa3decdef1bd61ef2420c60d0d9d177616383410bb91e2e3c58e5a8d9f14b436741319c92164409842a9847e08cc26c403d855200f22e5c52b0b951cc61e883cf02c91c8e398872306c11fa63f48e588f830d346f787c0906b337c107483399a613e2418cdcd1ba9121613b8591090a059a0fec2c703f90a7e14f8a3e905b16444a146678c1a199c35d47e59bde1f92415c0b102c51f7629288848bdf14e42f743fb87f612323bfcdc11bb237543bf46778cee1d7a3bfcdef1bd61c443ee433788d20cda242c77f090906560cb8a6b032907660ec87a28f4f366c3d348298aae1d243fc469b83c2130232fc49d19a50ae61a182b8894b2f7c083436397ea04b45f94337862a10ac18184a504960d8c113419383261a6c19b43ab87622a441d5443f9b0637bc6cc87110cbd0d161ff843f06891eee12a822c868b0d1411e818682630e6c71c87ba825f2fcc0978130903f166409a816687ab2b4406641779cb2396c1cd83d707aa05da09ec13d128520764a5894290370974087465f84d21e9c1f9c3f306c908361ea83b08417332466584d7041a082c24b44839ca2197c29f8e3d1c72109424140a5836a029240cc2591ca1205e1e3824d00612056117822c866f08fc19b404f8cce013a3c4cd8f1b221d5c3c4481389a2048206bc0d709c11ab64af86ac8fdb31445218a4518ca18bc3f646998d321e9a0efca4b016a077a408cd830fdd04f609e87fe901b33b43b647f98cca1c9c26d47f199021e8a3f7cd990f4d1fb624383fa8f1b234c3c647e98f6a396a3f3c7110fb737ac3ed47e58e221eea3efc3fb19511f7613287db86ca09a23ecc3fb09291f5e305895f12791f5625283628f9735c46c147c9892a14723e3c3651ade37ac6c18dd50f8b36643d38dc08f873754345420f99d2083a3e0c7110a721b7c72884839cc211a432d41318262295a102c48304091ef612482630f7714e436f85ef8bde14ca3dac3d507ae05923c6c2890f191e6e26287cc814b08ec0c9404f8c1a17f201dc04f014a00ea22dc73502c6134c0c541d183a21602148c45b05211dd6305895f1275142e294850a8a8715042a145598eea138a26ac88d09a904460888a4085c3292c06185f884ff15942ac82e11481035e06b827e8ef3155c2b2879a88971de42714097812e112a3d8c59112851eae305893c8f1b173426282668877113421d44df81a2137a3c5c95512b629623c4c80f02cd19be29689f10e65152e7248e4d0a9513ce279836284d31e3413441e98f161e340f4465f8f1a197a05cc789017219ba299c78d0a65150e3c585428a331e2c28c43678f160d9a0dec0b9037913be05c878909dd120605c87890901122605c8488890702e43c48482872b02e43c48394820f02e408343fb8f120fea1f8c78901720fc227ec78909f9002e3c4800b193632c2181c78d06050d8e3c683628f4f1e2c6d747a58f1232623d1c789192d1e7e3c58db08f3b0a243fd445f89a61fd2148c45f05220b723cdca4106aa0caa09bc651026d0cd61968a8706691e461aa80c3065513260a284c8807b00f422045bd9482155c2de844a8cb71e3427a865a8b2b18842ca478f8f1202e424483fb0c620e5227cc4f9041d15262a48d7a8f1b3a944f98ea68f1736943c58da51052369a3c5ca4d0596369a249ccc3092503a628680e90c25163622184490b1a2c144d8461384fe2b1413a45fb8ae6155c2fd8368825304a430940e9897a03a42744581828a16023c4cc8d0406323a1fec3fd07c51dc646987708f0f1b7c728451d8a3a08123c2c33315560cc233aca4b08f619d2197c35501520cba3c1c35501520cca129c0b914822f7c2ea82528dd711dc32b468d86e211cc2cd4243907e20dc41286eb0665060e0c18a56831302e4121868c81732ec45d98189017229023bec6d51b0d1dce1a080a90661090e12181070bae2f7a3b8c4bf0fa11dbe1fe83e48ed328fc08e80f48ea3083c6698ce88e571da44d545b3893e16ca11bc145075100d6176803505e9083e3a8820e83d31d4427f8cc303d2335c2848ced0a2e08dc1b386d50a36361c1a68d9d0a7236c43958532840b1d44102476d8ea208da282c7510a091dae3a881e88ed32bac4da42699c92) (ReplayFast.packedGroup 6 0x2084474418f831e29021a5c34b0ec9172e41385ca89ab1354526433790960cda2acc8230ab10e7e4d98afd1359076e0ed8a4a859f0b3c1cf423d847a18d2360c6c10d7d16ee0f085ba896712cc52042b18dda292a028c2b100a10f0e23e83c289831304525482f905e22ba285c8270a1517b62f68de08f7b11cc15387bc8803020c04889e90801250600d8017037d24fe010801d037d24de2bf8194875f292c310813a804f0ebc013819690872084421493586e6166a31ec9f10c7924ce0be82b2912327a444140ad912202b2396c24f0cae02d4119872d056a0adc3104783855e1e0a2dac4a90b6924c618081b890570404415492f867e0ce40dc47c18f6a1ce40b245ed9bc604cc2f6465788f6195a322c673138a26ca013c0270c89080652389c504011a463e08a468733291412a846e872f0e640a483970da600d4348492d83221f3a3c8c47b0f2124ae520835500a600c2493c36d07820b6a0c3c46d030d1a16526834100f2249407882f1006e1a123c8c2af0f212496526834100f20bb22e0c5c102cd248e56287ce9243149443d47c18a1a127a10bc3550f8108261398209023d076e10b8ae903b5247e4f885250e651e0e1a08782922f183c0ee49158e2e2c0c34149118ce627144d740bf9496068c05f85f892170fd41b883e2873f01e41cf490993d220dc30b488793d6221a480cddb0a5e0d3429c84f1044e13cc23488ff9cc2394436f871109db20c46f844dd89da09d426e81a1068e0bb244ec37f0a6227b441b8878804b015c14b802502c9225644a889d14b1138e3bb84e289f313e410746a38db20dfa02dc6730d450136026805b035d01b60368a56829f24f449c814f12e6296247ec0550fe90b162bc857700030a2c0b182c5000123e651f81b30afe09cc477c07d01e106c60a881b0835b06cc0a881ac90fb0fdc11b478b80f203c238ac40d0ec11a7e4e288370d3d0a563a582948a9706ac30784110e921962025ca45081a012a19bce491c7e39342a58e63066d197e072812902cd18d61a583fe8c0313dc5228c6518da18d2288cca71986189a27cc18909ee31b43f88ca907e2197c52340a5814a290a27ac46909e913ae1fb87c8822f0d0408b42918e9218020ddc8090e29067604681628333120427c41238f16396206ec8f915e2037452183f7148a2bc447c882508fa27a447d84a712ee1d7413d8a0b140a048c0a584eb148e0a443ff412391fa291423e8af1148623e41fb875d0cba20944f488fb094e25dc0cc8a41032a06ec0ce812307ee2bc441289e911f6129c4bb847d04f6282c50287ff1106201c10c88ee81bb20944f4888d148e144427480dd10f9206e2918884833f2904045881a833b06740cf8a41015223fa0ccc82513d223ec13d845f03320a2c2858a46832b065452148ff86fe14c414d48a3833e228a47ecaf111f211f452183f7104a27a447d84a712ee290c51f8a4507ee209432e875d03320ddc13d87ff10c60a2247dc37706e226ba0ccc9e9135e07fc12f8371021609ec0cc48f9938e291a47bc35906a206e247ac1610aaa1102479c2810afd23c65208bdf0baa1222477c743000e1b4636885508cbb0db420483e88cb7359c1a145419316261c4a144f589ea196c279847d04810d1e1a3865c838b1e9428f8540837f31dc63c8a45038a06fa2ddc5310b76043a34ac67f0d2923b6026805b0d4123ae4f48758809706dc02584108c67102c25484a687ff0ffc31948e7858e1d4a2fdc2af0bf5231e4738a47118e209445648e98f2a210a25ac28b0969239e239875c91cb11cc24743cb87960f3c08f48e385161d5234dc6050d35238630782069177078445d48df8a4621ea0d8c57f03612356059832c91a327c413b87dd090923363a182188eff360c3d287ef0efd12b612e84ac918f23341bb88c715e227a43af8a46919b0abc23e840d07c117665fa85d917e50dbe4e3836e918f0dc420682af08fa0f8228cc6d50a3122b633989c7115912d64f48458896712d456d84b28e2f19fc38b41bf837e0592462c47d0b351f0625783328e3319cc38c45199ade06946c487a50a1e376428c852f0f81230605983328d371a6c087415984ba056202fc05900be1a8245dc60f03b918d631a88b98c621fc245bce6908d11ae635c86bb15d9123e157848e916b14a443c4635891618d43d1418f8e92063a459c28b09c519e6520811b0cf122c620683e090bb3274653885d148d22be4868622915b26c458289ac8983136456d84c08787087c1e148a999a61db2097cbf517e604b40974731820e06245ef837b179104be0938731025d229e4a18ae3127d21064f8884090a71b54429429f947e158414f48a58e861afa451c19d0225228626284dc84a728fc5e4825283bf0adc0ef488f9b3a1462445c51d093a291a444ca4709de127428e45438186095439044a5894a121a1a1cd7b0922150a19dc34306690cc619d835106611b9665386e48f4f09c43d348878cfe26ba440c55507c521fe335875e8f930ad41b983e2849732cc3e442278496089a43bc1a3014d077e15a81de90c7218c523427b8f320f8a01dc03b04f521d606787d090df156c11f861283bf292c0d181de825f04bc5fa44d593a6135227cc4f909390ae602082b890d71c9c07e44d58a221352434c571117d1eee6f58262814f029c3dd4867854e0ff208bc0a9022d)) (q (ReplayFast.packedGroup 6 0xbac523824f05c60fdc1548df71d2618bc38286f10dfa1c3c1198235045e084451f85570ac215746e684b513d20e7c04f82df149a36e43a985e1138226ec734816d0bf619ec6b3827d0f321554032816d13d217845ef824f1c721e6418385550116067c05d82510046015401982e705ca1fa423c8de11c921fd464e84fd178e062427b80ab195613fc51f897312ea319430084170a222fd4284878f10ba31443b681990a31019604580bb0f0a068403b835906a20a4c4bb846f035a059414082f511c601a417e806502e2060a13ec24f07ee0fb419585ad0ec624e44a180550c1e12ac0d781b702f205c4220827d0f820ca4044807701750a4e26187ff0526052c07d892703fd0bae38286fd0e161c3c4f5869513660bac1198a3f148e158418f82de85d7291c38586fd0ae61c1423d82a90e1e1a544f589b30ea612c422482eb148209541868561063e0b7a194c1610952132218fc60d0eaa1a4c35f430d8f2229344f583f7147e1da42f98799056e291c2e3863f05121ff43ff805512ee0fa402b868509510bae2b982a9149a27ac1fb847b0e0a1bf42ab8a3f0d2e17cc3cc82b7148e148431f828909ce1ff44bb80550b620fa42a584a9036606dc34242e392061c143878a47138a0e7a154c7050aee15e414588ea84fb09f422842a5889210844d9418d85020634175428f8e1a1c0c1cf41db9b82062e6ed852f069a14e447f8532824329040f0852d096d03b611081e105c5027e4f4871b15d626aa040c7ef09ae203c6c7407b851216443058944808b0d94021c84d1bd9009e01387a1008601ec5228027010222f402180ed0242292c23d87a105c2027c02a84d3008a103448484e680f72904269807a824303b40218081117a009c525847b0f42062c02a84d3148a290417082550186080c112823f008a1024090418b813e2912090c60b06be0d5c4c58128808b29040618a4504aa11ec0ee804502420c5c2aa802d0c09048630783e108320ef40ff40ed8086009c525847b0f4202c43fa82af075a1fd42068a4480f71fd41578a4b08f60eb43fa840d1489010e0138a4b08f625dc02183270759010e0c5828f004e01ec41b8081117a03b45258a451406282423d89e903b602c4525847b02d20ad402183af024214b444284b701d6078414485510e42182c35d418b851e009c03d8837010222f407680b1149629144b98a03141211ec3d089e902d2150c0618a470316076c40488030fc60ad41d7881f0a5a1d1c44280cd061e0a92147c02700f6020445e80ed0162292c522897708f61e844f48a410a86030c2fc8a47031620243f181db051e18641fb8a42851f05a415a81a3063e0c3418b8a4508f620dc4d7875f055229345208255018600b401585af00460a3c1798281006e05940be82a508261f72154c06107d20fdc52141db92ee0eb20c5ca4b08f61e843ae87fc81db292c522847b0f42027c04e84d30fc2290406180430b5a0fe41fa835c813f292c23d85a3031628fc521864d0c3e0784520852d013d02060138a4b106e01ec23d87a10106020445f85630ad628fc5208a450c3e290a03dca45004e20dc03d8a4b08f6232451f861f148501ee520863c8087292c23d87a1055e0c5c3fe87ff00aa134c52289770c0a29042fc8255005a191a013c837141e15e433188c9147e0ea41948027072e11ec4f4883710f214c452287a106ee02d4021805509a6181418b864b1485010e2d584a707ee290a013c7a1141e15e441b8663075227a4041807b0102291c33989ab100220dc4f487a1141e15e44218663119228fc5268a470ce6178447385b513560ea4041807b0102009c4648a3f0f421edc04e88e90ff9009e22d85790f42283c42188370cc623241d4816913d2291c33989ab088e28fc52683290bc2239c021807906f201f446581db05ea09f40b08a4307ee0aa40a28026808715e433188c9147e02a446587a11086020c03d80810d021b5c4918a3f008603b41548a429247116c0ed48019482116c26987b70ffa20041b882af08e625dc1f048e988e60abc47445b5949a1b6c17f888283b7062c2678a450b6a078412a81da8b6b02a4351827302fa104c4414447941e20dc4f4890300b6291a1d4ca0f106e1e844f480b1148a290c2d5844706ee0dc41d489aa888f0fdc25343a98ce6291a194c7a10af201545218a0f106e198c4648a3f10862934465816903161edc02187fd055e29141d480af065216d21d4ca3f141e291c33982a901da01e42548714872f283c41b85790cc623243d0884311962914481837713d228fc526816914860fdc25388af12ee10342d5840b0806117c0588a410152248c1cb844712950e5e526811d04e60a041d883a9046e09c41cb49238d460784491494b888a047a491c1db148d23be3e9850d051123b6204837d07d123a6163811691c7018c03483a6823325d408c476f854e1dba46dca3f04e623bc0b248b38a0e184a3e9c9230fa522be521814903660652425c4db148a078402981dc8b471e5c2d1482785121ff215dc2bb05a9017e02f88ed074d10de2398436844708fc3938222904702ac1188c508ecb28fc526834111b51a163428a3e83330664523476386aa0b5227cc08111c50e561ca84f88da3023c459415d82ba1b420acc159148906b60d68a448b3b24142ce44e3920a138a376c4090ec512b62568a448c6b) (q (ReplayFast.packedGroup 6 0x22ac41d82df05f2004415b8271147e01e40a1816b148e0b8c502876511ba0e8c03f868101ee1c7c44a42079206071452341df949a270c41289e906d507164f48910834b0a9c15787990ffa033c267889105be0692003c975011a1c8c1b08743000e1b1452341a5811a246448d87ce8317211c4288890817f0a24242828902ce00a4209800500220adc1388977148a01545558a4313d619f430781ab0afe01dc032c3f708420e4c1c782ee804b05ac00882af1cd225dc2fe879905121ff402a82b703be29346dc8271017e059c002802509a6291c03285910b3e092c4f5866b138a023416f89ae80cb2aac032837108420fdc5214065855e1e6415382890ffa01542fe897703be39a46dc80bf02ce001401284d302d60adc15a8a4b051638e42488d7b1ace33845228aab00221b8c1d7806517ba07141078d6f1b061fbc6e081070c0232cc4118cad1982189c40686d51b0e36743d2800b09fe0c0c28b83670736392474981a5031618341038df684972934153828902ce00a42098aab0f320dc4221842105ce0e84321834705e9081e15f8162827304e404641c5820e180418641a58f320abc1538a45056a0adc555801114961b8c1d782890ffa01542fe81df1b7225dc73480bf02ce001401284d300ca2f7408381a503c2291c3358206834b12446bd8d6719c218046598823195a3304313880d0daa361c6ce800b09fe0c0c28b83670736292c0b58e6912ee39240ee8221061a183c0eb820f1d2635bc4f583c51b0619f409f87ef1c72378c6e081c50686092c3f64065948a0ad415b8aab14961b8c1d780550b7e16e412a8a4703ba27ac032402580220adc5268271148a2aac52586e314820b8412a802b005a00941df8605006e0c1c17940bf948a0ad415b8aab0022292c37183af19663384411800b00aa0a9c15784911af6359c268864914822f7c02b8221017e041c5238c9d005a3a4c300849d19561444302830d0a0214244068317041e145c36a8df71b9a35bc1b381a505d6146c3bf41df8f320abc1538a45056a0adc555801114961b8c14487fd03be033c26886490b9a290411082e7017e291c101837713d6271c41289ae83bf1e6415782a7148a292c00886e312ee0a243fe80551556059c002877b03be134c3b88a41147e0b8412a802d00ae09cc1df41df8f320a9c52282b5056e2aac008816b1486291c1338aab11a628fc0ef89eb051621fa133c26705ce0ddc30d80bf0cde290230dc9eb10fd1866296887a898f0b6c0a584c702c60b7c21485fb076117f65228aab14860fdc32e45fb8892110c1b5435d80d60d722fcc2f105de0d1c0c887d082bb057445282dc8b930bf417b81b8830f0cfc0c344538b92114a23fc24108fe089a2dac6210ead16c641287188b5f0c3c2c8441b87ee106a2d0ca4b08f6187a2b3c6890acd161e288880c8afb223440d42bd80aa0af416a45518d821d2c4664247848e205228ac9330bd9016e481805a8a1f0d0446a44878a1e14542a48d86880f0624243415d900e20140ae84070aa115de15a82b70aed0446029835502210f46144879b0c8506ee0dd8809098a0f422bbc1a3106a161c186456b98da1fc218fc80d0eda0c7c66f4389871239622b4c90311d5150e03c841e8a67330466b45219af6124440840978126025a28cc5130b41135e523867310d5025e04a80968993115c25a43bb86ee25dc1dd8942877b0ddc30783bd1279130e0678590896f1644453418389a2060a25ac727088112c606a87fe88f3240c40e44758a5a21e2079c72701e511863a4852d0c49116e0d084e488b3126c30d4447907222d210fca470ce6118210dc05512ee0772109c9170bf9065e0638197019212a20cdc4c509b9065e10f8a43032e0514223419794860fdc10d821f0426065c2238a43099229140cd84a688a324342144447818e1552220c50d0c2510864bb83e888331124221839e882f19fc367421f843e192c52141098516027a082c1050211083622187b5041a0b6c0a48164841b0a04106403f82ca15fc01f86e087a32bd43e6410982121182040c7ef010236421d4c2a10eb50e5e64e8a47091a0de639887ec86bf0db4253414d8fea05343fe423d88da08f2155c2ab0c9d0d6e412869714990ce6292888d11090cae4f8893a86530f4408f431f839a0c365238c9d0dc90bae15980030bd90b9e1fc897707d1008e0118a4485cb171c14442e38aa627141cf42a98682236a149c077010a107a13fc44908861c5a13ec877045f0adc01c4199800a15fa035caf50fa101a61fb865c804715cc011847500d2093c0e6822d0afa08d41178a3f0aae09fc5208199056e07442aa8279011601ac1fb837108760fa4128c4030816295a035ca4106a21e14035825084670d4419c87848333008c23a83710c9503ce523850d01e5060e40487fc80d3008c03486fd13e21c140118475148e171c09a82af05121e641b883f707d225dc3ff40bb91da0fa44bb893880d30dc423a864a80cb183c32c40238e0a1bf423d83f700460ddc20d890f121a0ad415b828507d228fc2ca8a470c7e25dc1578799160a171c14487fe80470aa4382870f05d6008c52085570ada15a451f89e9096a1d4c3968a4c804711ec15482eb00460d6c2b9824f045a072c2aa83ed07ee1c1438789e9080211643a98a4d0e5a16b451f8939050a1832011c57308f6) (ReplayFast.packedGroup 6 0x158406c815305be0024380828b0e1226dc0af816309f6114423581a3034a24a405041a588e61124145820f07ee290a0d1c4730892068c085825f016e290a0d1c20f07ee290a0afca450812062c52141538012004451f855d0ac20a2c4f48101148a290c239837107ee02ea004c3711486002423983f707c5037e004847306e2290c1fb83e280b7042c12f4009802228fc2ae8561056e016c0048a4680b70b1c13c8a4d02da0692004c009134626841b886fb0f3203644f4815302be004451f85a90ae615742b08557148200244d189a100b60dc4239898f056a0adc56c844308aa037c15a82b702da0584045841f034212f452180fb016e0b4206fc16308a207cc06f816101160a4c20f86910d5a06841e286ab09d1057e5268009040d054e09a80a3016e290a06fc009134211441b8887d1485016e3cc84e302c6013a004c011147e15844f48009148e016c16f804e801300243398a468013004451f87990aba158414580df02c6156406c82df08a227a44db8153058e110c15a82b715b2155c2b980090496068c2ef8a470e8626ec4e082dd148a057c0ae424b93d203640088a3f0ac21e642ae80df02c60b7c228828b02a60b1c2218371086e092c1fb8a4284970ec41db87d708e6108405141f792be028a0f9c3ab1485057e16f879902be0c8444887fd0a62225402a82f5060e1a6a004c9750e96002206fc15306e2004451f85610aba27a4145860d14860fdc05b80df1271064633386930ea9057616e8a5912e61ffa0a9c011147e15842ae8a4d051627a441286cd148d043606784de81bf0a2c4a283c9098d03662398011147e0abc3bc8433055e22c452240a190f2028c06c84fa802300441b884731486037c41f88371076209416f8735149a028405b8a410ec61dca06fca4307ee0dc423980df0f320f8a06fc9e9148621e406c8371016e0fdc23980df0fea028c0508a45051601944a1810b03fd037e1b8841c816f25dc0c540a381a6037a008c16d002215541b8847307c60fdc521406382961d52008c06302d602dc1458011149a20944f48a470d9a081a031c063148a0dc40508a43031616aa031c06300222934103406382d60a2c0088a4d104a27a43668a46802311cc2b980110f321e5439e401180c605ac2bc828b106e15c452082cf0d6a01e4006801104d611cc4f48879112214c442c8153014610d452381f30d6a2704224867f052a0d041768191058a18340ae8a43021a1ffa0f9c41d148504361fb842080c70034008826b08e615cc2ee806314820b3c08685310a4a028c21a8427148e07cc0508a450b56062c52141f383e605ac145867f13d204d430586f50df611744928191033218420f9c2890ffe25dc0c58a42821b018c52082cf0cfe11cc2b985dd02d627a429b887910f626540f9806314820b3c23985730bba27a443d867f02d6183416086bb0dea03e427c810d05121ffc4bb83710316290a0f9c16301421ff4404880303e6182c14480f901ce165c37385b283e719fc35d8465148d01d60b5828b02c60b7c2ac84291249018e2b989e90ada092c0b5828b001a004413581d300ea073c298853710f20a6c17c89a10bc2074c522800d002209ac1a08079124a0bc40318a430afe0dc40c5843712ee0af40fb81f3035d092e20b852d0c1a0c82111ca43028a08dc4798194824f049c1b18497035101ae144806b07a1083e210894512720f241d842078dde03720efc049070106964178162818b11cc23e88ac810f01dc04382c9039603120ccc09105be1b420c9c1970ae60ba20c5c3f7094d010e6dc85470085050e51f80b30f1504ae482844b0256188a07bc60b0655034e25887f4817f19943a4859880ff18bc522406588120d7a012c83d1229001e0038025055e17f43cc82890ffa01fc0328825149901fe00382d3004a0abc4bb85fd0f320a9c52282890ffa015455580bf01a601fc06982d3019e092a03fc9eb00fe19fc4f58799054e0abc3fe835d068e1674169816b1556133c2688163148202f407b81df034901fe0b385f10cfa00140148a4307f2183c2098421028606aa032ca4505a626540c9897312ea25dc02a82a705122aac3cc8199148a0b4c4ca8193051201fc06781670052104c4228a431556019203fc2a705122aac3cc807f1076062a0ccc199013a033c2c8808d05bd06661ae807f068e22ac0cc8003099e134452080bd0f0a0d441ac82df011a18344a48a43040e0b4c52281e10e86015c14b85eb087a1a12103c2cd0a62077c20f4199854e0a24555879902ce17c401482e70826108c2fc419392e625d41538799034201dc03c8a47147e135c52182890d8a1b2c2f5835d07a2033c26583f902ce06640c941df884e10d417682e71259069605e86d9083d03de0d08079005603dc5238223147d062e169816b00aa074c0c584cf09a2058c17c8a41017a022c1678a47083e28fc39381a101ed062e16982a705122aac3cc81670be200140148a4307f2104c210840f0287108c2bf80770bf1034e3cc82a705122aac03f80cf090902fe3cc82a705122aac526807f019e121203fc5cd07f20dc42104007804a240c0ef8025055e25cc4ba85fd0f320a9c14487fd017e133c067835d0316069403f82a7055e0a243cc85fd004a1ff405f81a5019e0d7406880d3099e240c4f4820711ae050c16f8006840f2444523407f840e))))) (q (q (q (ReplayFast.packedGroup 6 0x121c481804f0d4e058c4a184cf123a167a00dc49118ca314442a862f052a31b41fc87df0686124c3ae8d7b001613fc4338d670a12145c6598cbd093a22a43be888f058229041fb865d07c60adc0c5897709d639a413d81e113d2172c6fb87271c72013400d81970b8a02a42578cdf01ba2f1c0a288571b720b6c6b7884f0eea0bac2c38e931342028a00dc1e107ee013471c84911af63194005829518da0fe41a184ff0c5e314442a87df0926359c2848517196632f424e88a90efa223c520897704f627a46e6803f0dfe037466f8db910ae213c6b78dd91b0614bc3f7834d1b8213b438880590006006c0db81af0c1e0d5c49c899f133a3a4c351813104e613da02cce391c9204b40ed8e931342267c49c85b4807f12446bd8c6500160a5463683f9068613fc3178c5110aa1f7c2498d670a12145c65e88a90efa223c52089771c9227a41fb84d9193a1f644198d6f1b061fbc1bc8dd90a5e0d3407d8017003606dc1b1803f035e2f1c307820506ae24e406c865b053e370c6dc84ed07a2010c2a287111d260d9436f89931ca204a429f8059066d03ee09685ed0a7237bc38886df1ca217bc7308e9308d2217c18a82410faa10ac72e8e4d1c7a0d946f58dd51b8236e44e38825053e1a7202cc2eb04c1013602681b300b20b6a07cc7270e9a1d142db84d3064a1ffc16c832105a2201440380fb0c12096c07c84e6825b05dc0694015948219740c589770eba13ac13d80550b8a136431085950b0208b4123844b04e208d40cf808b010e00341a8838103421ffc52b84f70c26077c09684e502ca052c1e782da8027005400982a30f4d05765208343001606141a1800b021e067c2aa81450b02055464e859302b907963ae80eb107e0cd20c2c197095e337c0aa8c9d035e329c0db8177041607a20aec1af19be079465381b71992110a075c5ad0145036e07580db05b1055e0ae89bb0d96061420281571242059a2e5c565041d01c6526882500e1083e507820e89bf17ac26f45c58ae6065c26c45c388f613022bcc03705e5138e3f087f309c5118e6c88578826f12c409b435d9ade0d7207cc0f908c516d635786b110f116be02a84d305b20b7c109897704be251c2d7459f88c61642246c6171059029e2688a41014e123413ac0d104e916762c6841902060b7a2cbcbdf0b7e2f722c3ce491b7235ec6c187ef03b61f9c72c8e5b0cb6257c4ae81a9111115e66bd881086bb0d741d0457191aa0dd41f1455f9d2636e46e0890105c638e22acc82b01b1153e2aa83ac8a9300cc1794537993a1f620edcdb903b514ce23d859a8a330dc432544b181a2033c25844f986e21c5227bc5c3059d138e6c88d7b10a5137e06888a084eb033c13a44d7920619121f3c5ad15720f9a0efc61d0511016602c81ae82372904044811b06fd006600d8019148209cc05481de87571e4c243420f906e083a091c5db0736178c091439786ee23aa1b7ccdf148a290c31781d90fbe0e5c20e407186de2932037c06f00e20eaa265ca4307ee22ba264c7271165131e1358c9f0a2112d620683e089631c9c28c444382ee07a2079c0f3148d0f661ec85c50ffa214443a42ef80ee024618382ef006e0452047c4c9147d020e04183f71485020e239808f010611443c9890d13d620bc526844306e20ec421084b10145020e041809105bd12c6305895f1289083e464820e811f023c04884fb090d08860f087490441125e444865a892b0dc41fb81b7041912360d0800c891711ec1b8844a890f1ddc2a7433b854e0cea242c83b0d05120e522846f036e078431b86a08743213c1d084818a92360a235c4a90b0111563da82da88a71af445d86b888971554325443786ee1c52219c47b0eb906260c487a318ca101a213ca4b01860954110441d948e1d4424e43d19bb214bc1a684ed1baa24043888e591cb60f444af836505d637aa20bca4117ba175c24443f98fe218c408343d184b2120a1e4c2df013d0c5e3ec8631062d0f1642586f309b506160c2889b112e059a1dfc4070fb10ede65e88a8875f058c0808a4501b21dba1d1c67308e611f41714107820e1e8c632885480ff0c343ef807f189d0a6e27e829a857f0cac19784ff04d60afa109c907042506f614a81bc8743367c3d243799b3e1fe21afcd9d0ff10d763928d8886b71b5424343598daa36221a3c82319550d0e4118cac8017208c00540ab815632aa197c0ab19590cae055800a817302e4246431781721252186c0b9195106260c4848a85f3062427b4107820e122a008c3770021050e0098142801b00342da418d831a2932178c6dd148904460888a40859f12d451f42cd906e0d6a090c255024106660418198857b25dc15e42c588a628fa15dc977057509e633485ca841f1e5445f403b854e11cc01d41f399be208c65981f30e621dac300820e84cf208c0ec826719be1dac406837904f10b0641e855e853713fc14d42bf901a1daa14dc5870ed5083e107880c852b041c27b4279995a32a4249426b996612742994267801632b427f424b85be1a0a107ccad1982189a103ca4117be17540de41f39966002c28084ff093a327c65541a58ec2290a0d1c4811115057e6bd8d830d31054e23d847d0bbd03664bb840905a10286157832e80230db402d81fa80130dc40088a3f0ac21574145815f001202dc521400984be27a40088a3f0aba) (ReplayFast.packedGroup 6 0x112c043816b0516134c25580b1002a2674051416b87ee07fc12f805b036e05c422a4129894602c406c882b1076028a02dc0550c1e06ba006ca430c5e006c02c89e91d2629343ae84911af639a471c814f1bee37346dc8e490e4e015404a80990c2a0e6c0b584eb07ee27a402a824f001a0dd4008840f0b5a086c15b8555077a1884043812912be02742bf844902e21ce2006c197049e05f427583f7031602dc1f184030816187415b86210b02112c138805b09a6290400681a10ca2139409280b10a8200520b5ccdf094602c4632800b017600444bb840f0ede06dc6b3851518a20764118832f03d2182c36386c30a5a12943ef40bb831602dc02dc28b00b6036202cc00902d6006c39380bb06e2016452140bb85d21c744cf8a4d13d20dc402a824f14860fdc275864b016e074405d82b704be05843078087092a06ba0c2c8170e0d06062978dc103b60d342768dd50e0e1c4409987da82d7006c4f881350b8e0a241b88a4307ee062c13d815482bb1e6428c8a4282b73924159839b0fc905564bb840d0ffd053e2b2820e826f073404e413188fa11ec26d410387760f9207dc13d0b7903e62e984ba81cb14dc28e40e3820a03940b340df8fc21fcc23140db834209d204ec24f032e08b2044c673141e1a7a02bcbc7080d00fe24e88a8806706c40b2401b8ce6006a018cde30a2a0acc43881b7129a06bc14c8848803731942cb829518da0fe41a181e100aa3734248801b08fa00fc74985cb1bee11ec555846d08e2337c01886f5016227a42d88db9148618bc3a1874b058239a41d180571c7206cc0da81b70dda17b47248063051625cc3f98c5104ce0e7c12d8d7b10aa060428b87df078e0d9c249851b101a0d3429c84f51cc2394436f87111bde3764427836f10c900c600d847d08e211b4555847b007e078439380550786170c26c85610aba0e8c3a1874b13da16c452183f700ae1bb40db81b3149a27b4084828b079220fc1cf84190eaa023430689c1029e052c0c087c1037200c401b830106120644179853100660dfa01bca41011200c41bf8309006d015e0d782970c1e036201fc473003500de01b85488037290c034803f00361bdc0f08055148627a42d88db90b9637dc74986f919be02c437a862f092237346328597052a31b41fc83431c92135c71c8e690eba35ec04e837713560f24200883d02020ebc0318c5104ce03646b388550a2e015c3ef83670926203427183d11b821fbc6c1836f1add027605b82c100c70424168810105bd00fe521803f08120df40c5403f86e2006c52186f507ee02dc01f806280ef040c30680ba80c702c404182c110560b4202cc04d0162074428c818b010615540b5855880371c9c00d8a4d00c6006c52688d300b1018e41289e90e32037202cca4d0a261c9c4e38825001204da026c2af096900fe15781f08037290c0f08055003615cc2ab85610aba1bec01f8377083227a41b888e70ebe1cac17182df009a0364306404d86ea0fdc1bb8a4103ba0eb402b846f00c60ef42aa804d0f8100fe00d86fb0aba1584521805500b215742b083f70df60784004828b079201dc20481dd00c600fa03bc0b713d224e4306405981be0b8a026c031010a01dc183857906fd00fe1dc82da8037172c52181e10e4e01541fb89e900360ddc1b8837306ea0db43af803f071e0e4c26b891102b6281441f804d107e1c9c02a89770b5a086c1098555077a0b7c49282fb013a1372026c1fb128622ec17d83df0a1e0b3c26184dc807f1d2471c8a4300aa27a400d875d1af60ddc1b8875f1b720fdc6328597052a31b41fc83430c5e314442a87df0926172c6fb84911b9a002c27f87271482013400d8a41148601544f4875d06ee0dc43af8db907ee31942cb8c5110aa172c6fb84911b9a1c9c01f801b0fd607ec359403f80b2078402a84ab06e60dd42578e3906da1d746bd8e6906e23a4c1bb83f718ca165c14a8c6d07f20d0c31787df0926002c27f89770b5a0a6410d876f08de0adc2aa83bd1ace17b42848c9d0a2e0fec1b3851b069a00fc37f8cdf101a10742718d6f1bb210fa01fc4d908321884043803f0459016600881fb11760f7c0f284e70682036c167404d996612743a1874b058232f445482570a2e0d9c026805506da39a46dc8e4906e23a4c1ba83f703c225dc4b985ad0436015c3b7846f056e15541de8d670bda09c4271851b1bb20d346f787110dbe17bc72c838902ee0e1c4ad892509bd013600881fb117618341ef84fb01d6079416f84e711b20d0404e80e2807f05c43e0401b80aa290c4f483f70b2e1c9c13d875d0cba062c4bb80f90036290c1fb827b0eba19740c5897701f2219c4f48727007e240c4a1894d1232247448d88ef0e8100fe71c81e114860154255849118ca165c62888550c5e0a5463683f90fbe0d0c249875d1af6002c27f88671ace142428b83f70cba0f8c15b818b0806102c4bb8e4909d639a413d89e90b9637dc6e687271482005437f80dd19be36e440683670efa213c6ec852f069a00fc1858a8701520c74257816d03a2055474981af036e17b40ae80d1099e09d4264816305be068414584290bf60bb201fc4ab13d200fc00181b7035e183c1ab893913162674094842c807f290471c8e490bda37bc38886df025a17bc74982c707ee07442d4899f0aaa250c149820c80370b0400d89c50e9e)) (q (ReplayFast.packedGroup 6 0x154001847d00ea19cc4f484d70922172c6fb8aab02a611ec09880b119be15cc2ab855d0b3a31945ef81090516018c7348295107e20ec16f839f1486314413381d912ee25d44b987e10fe620ac0d2816d138218bc42a832f1af624f41b987df0a2e124c1b3880d010a0fdc520847108da2934208825d036e06cc01b857f0f820a042e4817305ea23d4184819e810b32cc2e386c10d6e215c24e85a710e6219446784cd193a213c09187d90abe14746b880de80eb11cc001c0030aba0b0202bc1d10aaa1462001c01b0006015c33989c513d2240c1b589b3107628145058075011e026c0018057120627a44e2836b1076290c393801b0ce601d441f814f149a021c1fb825d00aa25dc05b821b0b5a12b41de8555123a0212043c47912861d3c48c891d123620ac0c9809d0cf612f407188ef098a021a04ec4a3050a183204dc5c7013a27a400d86730b8e290c481872712ee1fac3b7809b127a0234307882b0436095414284a2813b1d3c3d8860d099e0b7a04dc9731252164436081bb119e169a04bc977016e0eb41ba80070aa9023e52085bd0aae200c014881d112e21cc4b980f8810f1e641918310810b14d4003407593d2025404c867d0c15015e001805680b327c409a4057920619cc02c868d0e4e015c48c891d12360574477874080b3253402bc37104be02dc521401584aa0b1c375822f056a217a001c6730005002e04d808e800738e40a78df71b9a36e4724801b1cd21d746bd849100b23a4c4f4800b0aae15845ef82950006002c2ab8bdf052a0cac02c8a410ae63a4c526875d092235ec7348e39029e37dc6e68db91c92015412e8a430c5e008c66f801506ea015c66f8a4104ba2f7c14a84911cd2373404a801112ee1dbc23781d91ace145404e405798a2041c19784ff00ae2f7c14a832b020e0cbc27f837507ee18bc520825d1cd238e46dc8a4d1c9201544bb85ad0ede11bc63282b70aaa359c42a8271033e0c0c3ef8307193a145c24983fb06ce203420e84e31ade037c00681da80af07ec307805b03ba319425581b5036e102c1ef885505d60da43ef83510926203412b851706ce146c1a68057007a1e9a02bcd670efa213c6ec8def0e221b7c2f78e5907121fa41e38387067e0ffc01a8179005e09c200ac00b1486008c66f83f70c5e155c520825d17be0a5419580590ac23a4c3ae84911af639a471c814f1bee37346dc8e4900aa219c0c580b7017609ec6b380d900b6319425581b718da0bac09687f1065e12740f48c9d194d000e31f85c7093a290c31783f70046337c00a80030c1a31440ec81fb01b2319442a832f057e1dbc3ef826b0a2e359c42b880d06ce35bc1ae80df1bb20602001c3750aae2f7c14a832b0ac20a2c520857313d212446bd8e691c7237346dc8a4d09f60a1416f80eb085217ec32a82a7056e0f7c2aa81a902ce359c1388003124a319402f8bc718da0bac24487f10fbe0cbc0f487e9010a0bbc01a401587ee0a240c5827b02a9003672c83890fd20e1c01a400b93d2006c526875d0e4e003431f85c714860fdc00a84a301620a2c02b837500ea1c9c00d8a4d0eba0164006863f13d2171c521801500ae0dd4659849d18ca002c2808cdf07ee18bc74984911af639a471c814f1bee37346dc8e4912ee16b43b782b70aaa359c13883030a2e0d9c62881d904620cbc135880d09c63764297834d02b6000c26880a717be076c42a808701bd01d60fd860d105613ec16f84290bf619540758167056e155406884c504e201d426e40878fbe216a02bc3f70512062c13d8154802b290c00d800d0c7e1d744f485c705120054043801b149a1d7402c800d0c7e27a42e38a43002a0dd41fb8e93092235ec7348e39029e37dc6e68db91c921c9c02a89770b5a025c3b782b70aaa06dc0d98d6704e20bac0538056812f25dc14c81ab04aa183c314408783f6183427d87fe80af32cc24e800b0a0231440ec8231065e09ac284851706ce146c1a685ef0dbe1c446f78dd909c622a465e8c9d194d00561fb8289031609ec0aa400d803601644f48e93149a1d746bd8e69029e1c9c02a8a4307ee13ac006801506ee021c25180e90e4e006c0a78e69149a1d746bd80591d26290c275800d002a021c632800b19be0dd41fb862f092238e46fb8dcd1b72392402a8977081e16b43b781b703660adc2aa8d670bda09c462881d904620cbc053849d03ce07a404b87df015e015a04bca4d013a025c045841f0a86036a074c1fb0c1e20ac3c9883b01f6097407583df03b9029e72c838902ee0e1c49280d103350276197800b1c7236e4724820b02ee07a464e8ca6810f0ddc1fb862f003627a42488e391bee37346dc8a4d1c9201540cb824f193a13f40948375049e065c1fb872700aa103c2d6821b036e0adc2aa83bd04e218842ca8087014e02742bf87b502e2001414083a702ce1124074412983f6097c307805b03ba319425581b708160f7c1a382eb06d213fc62881d9194e144409482ab0b1600bc6b38bc702f21424203851707f60d9c01f851b0efa0d344278dd91bde1c4436f85ef1cb205dc1c383d3012e061c47b4129836e065c1ba83f7095209c43108087065a02742bf87b5125e05c41408445074d00561fb801b13d21d74393818b016e09ec09483f707c60adc0c5840b08061d7413d80b709d627a43938055032e093c310822d0b02) (q (ReplayFast.packedGroup 6 0x89c0b9ce6102b105c62ff816f869a1c440b5c5390f0e057609a815b9cc209040acc4690255055e12c853a82a70964729414f8dbe14ea0a4cddb1be1050e6ec8526828337646f8413f8656140209bc32b09fd04d674984f082573a4c279412993d6055a091c3dd07be0aec1b441018cf2040208ec3c51495045e4bb83e6822b0dc41cb40b98172062418641038ce60e7c1fa829c8203046c47e40db85d617b43638482815f27c406d408994820e0408a80550ec501360de87f08077359c0574015802a11f42398673138a240c1cf4015802a00ec1b886730c8100ee5268341002a0dc41c5837300fa022441f803b056e15c200ac04d148601a405b801505a903fe3fe821b0ffd00ee01d84a881fb27b42d840fb93e2016417240f98a423702078c795104d03be295887881d711f423984d681d3061452040e5800616aa071ccb3093a0eda03aca3f098a01d2070c3ef08060fa206fc28107960ec200ac003002903566b38d7b0922214a067c6e901b902be6b78520812f1d2c16e406587ea0192046c489062e0352040c6a909c9002e51f85570132002a00ec35f09020de200bc01f003a005c51f80a9055101ee5fa85e517e501de6bd886500ed01d62f282c4806335c46c18698802b290c51f801501022bf4018804309ae1d7402a808f104a20f441f84d109a60b7c0b68a4d068213ac1fb80b302c21cbc03c82f30076108405d84e70826148c16c403b87260e3c492403180aa28fc00a808f0c5e02044128a4d068236e441f807500f637dc7348dcd1d262f2417c832b1482081c12e848f06760cd401d8d7b1ace0ad419784910b2a13fc63281590956337c47883030fbe145c2498367101a1df44278dd90a5e00c46f78711193a099413480370f8d00c617580950061020600a807d9206071203dc6730ad101de248884e80eb290c03a87490ce61344269829113da14b42e3816710f20b6416f813f0086023203ac075147e2904054801513da0b340268377122101d65218a3f148202a400a89c50ce601dc1a089ed0086135c48188871416281441f872f00ea25dc0aa88a701a6201403d83610e86171a03aca3f068200544e28903110e20fc05489ed09ae1cbc02a807d00ea025404b80d280eb19f4305807502ce001447c40258ce600941714077802a19cc3208a4c808710241b6818a805303946b840158052005452181d300ad005600a8043017e00a42688435120627ac3d8842107ee290a021c3eb0bf900ee45c8188802b290c00a80290b52146200aca41005228fc0448015081a2394157843107c1005652180df084a392451f80291482022401d849117920be45ef820707f20cbc135832b09fe0c7c12b8d6706b635ec3be888f015237dc24e8cb31cd2080c317801501be00a409589f1086a002413c8043099e058c1fb8077009d010e4818825015d00565268db9002a0d0439f884f19be37343cc857718ca376464e8d6f11e214bc3ec8d830a3a020432d8dc10a8a010c276826306ca10d413282590a7239447308469062a09043ea842b1cba393471f8261016e033a06fca4308120df40c5403b815200ec153804707fa290a067c0d3019d036e02c85bb0199035628e865a819f28fc28a82b3023a180c36380f101de116a057c9f1067216443d8893d0fc2182c46840a782060f8a014c029014e03544638a4306e20fdc05b827b0ffd029e51f80af0052029c5218371104a240c26a80b7096d029e4f88781058e0d0406f809501aa033c2688a41014e036c3de83350f320f6442387d081bf290c1b889f1104a02dc48183390f61036e3c088c30f2a1f440aa876f148501f633285250d92114a014ca43147e2934163808900fa036c205897700520d0405789e90e9e037c057807d147e00a426884d30b4a25dc4f4874f0ce600244818119128612342c882df1342148c08085830982161439485ae81bf2904054825d066a0cc402d83db036a10f41a58251089a10e206dc383070a0f7c287407d948600a402a8411036e06cc51f808f149a0b1c03e8383070a113c05984230d0901f62088a3f149a023c06d40298cca022451f8a4d06820b1c05789f10052290447283350f32290c03e897702aa1e7c0698803100e119430581670b8e14943a5874310f60c3c073872901f901f652682c7011228fc0148a4106820cd415b8773031628fc0548341070a113c0a180ff039d00a605789f10cca01542688749103e290c014897708f100a63a4866513e211840f7881f005222640028a4d0a5a28fc163854b0afe01f434040db947e0d041f084a7056a05ec0ba817f028209ba068c7df18ca1222057c37d0812062c52140a7855e045a047c2b70b15006e48f82888007006c2ae85610006023c339828b013b27a43af408f8012006e04786650006234c2588513003601644f882770b8e059c3bd809b938e2094436408f80361c9c04d808f00061c9c41288ad01b9023e3398371013a023c001851300361c9c52183f7016e09ec4f487ff138e1ccc40185b90ca216f204ec67300aa000c00d8a41011e027405487271482097402a882513d21a8c070813701ba136a04ec3711482290c1fb81d109d6015c05b827b095e022c1c089c709ee218c2fa409b8ce604c2047c2af0eb5021e0a4816e810b240c16f81c480eb015430781aa806f0fec20e40039b722934724801b0e4e) (ReplayFast.packedGroup 6 0x4f405d802902ce104c46f4041949a0d04254807905e6290c1fb804105fe0c141c6893680db0adc3cc8a43008627a452685fb110621e42948041016e117c05d80a28083290c1fb8a4d068212a403c892505e606341c88305126d00a64f48a4d06820bcc0d080790aaa05b416f85fb0da611440b185290acd006e31683208033006446380190036290412e8a4d0f060444298828680330064014867313d201043af85b108fa106c521405b8a7a0572020c019148200545268a4307ee08bc11e8041059212a431983e306260282020cbdf052a3144083832f002a2934521849100863924520862f1b9a36e400c80291af617540548e691bee38e42f98657010e11f466f8c9d107a1444653829b101a145c1b3804106ee243c05b818b00e613ec01b87ff01ca319403b880b1792019c0d1812d1ae2057c04740419b7235ec00a8a4d148612445ef8c51020e0a5419780190cae337c520822f0682006c64e829b0a2e0d9c054833306a217cc23e8471008639246e6802913d209747348df71c72016c339839f002a290c11e83f70506010404b834902060ae4052806f00d9016e02d8295020e0cbc6dc8977016e3194237800d10aa05fa02dc76312720154001805b0236094c0db87e902fd021e52080a9003217cc23e847106820ccc00a823d07ee010c01489e90ce6006c1a9858d135614c41bb80b703161d8c04484030006037c1398209065223e40a8808680e72f7c6328854803300a44f480190b62281450586730ebe0ddc4128799148602dc3ff88071122086438f80dc80330adc5268019059212a40598a4280330adc00a801b1482293464e8aab068236e4153802904ba2f7c7348df71c7202fc1ef836d095201cc045807919be0064179800d148635ec2488d67052a02ac09b83030a2e0d9c7248dcd0c5e033c6f1851b069a14e409a8241025611a473087870e2217fc06a880d0a2231942b540cf860a0bfc0d68164817f290c059cbdf052a0ad415b80150036290464e80ab026e2aac6e68db9054e12446b38799005235ec12e85d5015239a46fb8e390c5e010c2ca80b70316392466f81010ffe034c072830310162f2428b8067009a0d9c3f485150a22146c406834d01aa14e42ff81350e221e1c0ad40b18f0e05ca014c01b148611cc1b88a410152015c1a280b70316038404582d303a60224205843b023d006e7348df7002a38e4659866513e2127400d847b155611f42398cdf01fa36e405880bf0e9214b442084610d9e0dec3c48c6503e61af43078bc905f2290c62881d90c5e010c203832f0fbe3924265826b10ae0bac4068029016610dc2068485073e1cd4347811c816735ec28b836700ee147c290834d1b82141438887870a7a04d4113812b08d2398472d839b125202ca058c01b08e611f407e801508e211b45558a4d148202c41aa80a08167134416a40b1803611cc23e80fd149a29046e68bdf052a17540548db908f6337c555846d08e212744f88665196639a46fb80151c7235ec5218c510c5e010c11781071c92124419782bf0a2e09ac1b3880d01420c4c1a880b1002a290c1fb801b08e611f407e8a4d155611b433282830082025c052876104a2111403786d281630354058847b19be0a54083832f04d620346dc80d51ace35ec15f8a4d0922145c1b3847308fa38e405b8c6506ee12a442a82a511ce1f7c49288570712036a058c2d500062f2400b825301a2215c01485211b82050472c83cd0fd20f1c194823b01e902865208a43045e0fdc054849906ea05143b0819505b6100c19488a2812f0ddc1ba84a9073e01e4233408f9b82050200dc75d003614b43328a4307ee13ac04b8665003621043a4879901f61ff4269808e812f14641f1837706ea02740598a4d050e17ca047c52d0641006e047809701fa0dc400d83e307ee290a00dc0970eba023c07e8a41056a290c13e8371016e1e6422e80fd001209e414588250cca006c3ff87f51122182c36388070162154439482b0812f023c52080a913e2199452680e7148229341a080a1011e27c433282b71486010c04b8a4d148608f41fb834106ee12a42f088e700f224943b982f307220a040ca857f060223da04bc0b70f3219943ff80cf100a201c23280fb0c161d0c3a5835704b6025c0928729043d039e39f85f30ea6106c52140cf8cca1ffc069880501f60a243a1874b019e1ca409440db9ade03e40a040cf93e2199404985250b8e21ec3a1874b1126039c09489c1093d023e4f88665011e033c41289c711f60f8c1fb8a42819f023c3ae89f10cca1e645218825138e033c47d80fb016e1ffa00dc01b0ffd023e52080a9149a023c00a875d140a282c5208a4d1b9a0d046dc8d7b196612745ef8295027e27c43328e691bee38e415382b71ace12445218c51099618bc02181071c92025c1978977016e09ac06d8c6506ea0dc4254850910aa09c403c85170fbe0d9c071851b01aa0d342ff87110f0e14f409a8241025611a47308e5907120e1c176408f875a17cc16482bd1486023c1fb84a907c5025e3cc86650ffe034c40280fb0e86025c094895901ed053e18a853d029e0c6472441858d1611a471e8638830335ec248851682ff359c2888ca7101a03540a18141069a370429c8521026a35bc11380370256250449f84690bda1a1a0a0c1431baa0d340a0817b8a721c4409a878702eb)))) (q (q (ReplayFast.packedGroup 6 0x1c62059c8a9193a0fea055c9e91206270c412836a81132914157875a80a336e401d8dc101ce0394388826500a1016e0448a4680a3109440c805b08fa0142044c08901662912044c9ed011220dc23a8a40813f1c44132809f084a02aa059ca4b08f6109a044c089149628fc52280b308f60b8452083251486031e525847b06ee062c20d828b12ee1e6422f40b3948a10cc5254089949611ec5218a4b148a10cc2488ce11ace2f1c17c8c6500520cbc09b83031af6145c1708bdd00de28fc52085d700fe124c406877d111e39a407b8e391bee010c044813b0192031c25480dc811339245208ce10106359c51f88570cd6025c6b7803b01ea36e40598dc101420e6c04484d101d9005e6fb80e5069a039c05087111cb2396c3c3895f002e37346ea40f79496291407b847b0ece032406384a901ba290a07bca451496020c4e2866b13da0e7c4d7847d107620f42198a43084e29044f6866b00860fdc07080f5051203dc3cc879709f616b41d940dd8b02112a035c66b0376271411f8691040201ac32184bf1226154c283874081130224520404d909e013206bca3f0e4e0372005c66500161b242928a4100a6114a038ca3f149a01c428988d301ad03be00585c08137144c13b809a8107290c5238083148a03bc0808a3f00060dc405b82d48203010c5224071949a234c0384083949611dc52280830276031c02b8a4281f328fc401828908ae1102041ca45149611dc52382e11482040c5238a45149611dc1708a3f148203bc335832501060dc407c8a4b08ee17f41f540f981ea03e43cc8797020213ea081c66b13d60f5431f4101875a183406c40f98512060c3fe87ff02ce134c173816302721f4a07bc1830ffa1644269819c81db156c07640f5947e173c51f850d0b320784110886f0451026e3bd809a811f291412e8053011d03be239875d148900160028a410cca044c05784f700ea059a022c5470089039e418814881cb37340a140e1929a1eaa067cbc717ba01bc18b40b386b20e82044c5d11025010671c8dcd02860d346b38d6f1c9211f406f803b1b8202ec0678dd51cb2396c09981490f76257c044403f9b72370401f8041141e37da047c3bd03b900fe6dc8dc10b9637dc03940219c72050c1a68e49011e37042ff8dd5007d007e71c8021003e17b405940cf9b9a39246ea8149019d034620680d081bf11f4157875a81b70a8448540a597ea2fcc0d485e70149034e6dc8e3900e6396c4af83d705d6147c1a68e390a0a151c01fc7110d161e1c71e853d0c7200fa047ce491c7237846f181330936227c3838db9011d034615683ac8163033c09980b0819f38e43888787069a05bc00b80990e0d02ee00e80ba817f0d5425783688177050c0b780a108b217fa059c7e902e101be5e38417147d0106020847d00dd00c60188dc081631c4471c851f0d160924055405182ae0142055ce391c7a054c31c84690256053c23f40a9854e07f2052c5e9080902866e681431baa05240b7409f8e2209940ab8819026a39840ac847e812f27b43af408b846e09c2044c787002d013628f87ef069a14e46e081350a0a013200bc53d00b604d472c8e5b04820f5c00b812a810f292c0e4876680db27b407740679baa14143dd824902d501361138711016100fe09a804c803331dc63c81c7037e070c00c4029807e062200dc56f09a6048200cc2f705fa295a00ac019002a208400d8019002a00a450780188053002431a401b941e22b200ac019002a19cc08a401785d6061200aca43002a0fdc20684a6802b006400a8a0f106e27a40138017149a290c3ca8a0f106e21a41fb84a702aa1ebc0cc802708e60b1c1f1801b121e01b200bc4470211005600a8019149a290c3ca84cb07ee290450788370ce616341a080a9094e010c11780e502aa005c405822300ce09c446d8029112101ce6e6814080df147c282824902f5014609a8174809b056411340418a3e14140b7403f8c6215aa01cc1070c620132014c2ff0db5006600c80290a16290c02183f70ce627a441289c7018a23ec3ae83e303161e644bb845f0afa02ec2fa4029949a0d0433989e900520abc521843709f20fdc3ad80510e2a08f4238847d06ea0dcc25487530832230403c8925069e0bcc1408391032a24c42bf40298032290c0148377121a243c05b82d509a6006a014c019002a293452189e90ce600a401c83f70592239c23e83e3075a12a415e858a8073005400c8029149a290c1fb89e90ce60d0432b806f00e60b7c043837106e615c423e839f011236e46bd8015149a290c248865700320fdc1a083730ae211f4133851706ce26ec4e0837119be132c0218e490c5e314408c8e691bee21cc020858b007201545ee8c9d05aa12cc4b985d3028e2f2412d85d91c7236e46328395031208c4197830d09260fc401f80771d26068c6b8815f1b8237341e8408990f614b2043ca43008627a405b89390c1901be00a80190052293452183f713d20d04441887900de290c0b4879708be010405b406f80de0dc41b9809f08fa15c2039c1190ce615b4269879708be1ff40a681170b5a201423e839f0b06096a037c529008627a405b80bb05aa250c26882d680530adc3cc8a4307ee010c4f48a4d00520b2c16482710952051405b82db03ee250a014ca430f32060c15b804313d201b441e802900821862014c0b708be) (ReplayFast.packedGroup 6 0x131c40680d5193a329c42b803b1b8200041fb800704060a240228bdf009637dc3ca8005051227b45238a3f119220dc25c80b3004e03c407f828b00aa183c44e893d00ea10b2025c0e71b7200142488d7b19c2359c5e382f9027e0c0c28b836701ca38e45258a3f014202c41cd854700f60232022c325008a1e6427d827b0b5a18340fd40458ffa03fc2df88e0800300144f68a47000e080c51f80930a1a149436486670d76183c0198177014237dc46484b90f2a02cc013800109c21ecc07f4033948a06dc352402f9496006c0618e69148e36e400284911af633846b38cb3178e0be424e813f0606145c1b389ed000e080c51f8a4518ca09543178029044a327419784c7194e203442b80d5007603946e080e7005e37dc0198043148900ce724809f008a196c28e87d9080e3142017c9c511921e54035828c8037290c5258007003607240e5855515360fdc1d6864b0f9219b44bb8377095219c40ff82250c1e0af40d78179005d006e5218db9000a291c6708bdd178e28fc52085d7148a00e4632806f00fe215c01d8dc11b9a375473482f9065e131c40680d501ce12446bd8d671966127409f83030a2e0d9c0728a4b0036010c724863d016220dc6fb401b9cd200146dc8ce1178e0be45ee8a3f1482175c5228039065e131c40680d5148e3194037807f10ae00ec6e080e7092235ec6b38cb3093a04fc181851706ce039452580070406006c6fb803300862912019ce49013e011432d851d193a022200dc9c5149629144f6832511921e54146828b00d6106c00d83270449001600280bb006611ec5254033800a00cc4638a44806700cc0038a4b03aa075c0688a448067001405d8a47000e080c002809706ee29142818a4a8017097439b858e800b0014239875d148900165218005148a103406780ad055e293400382030096037c005847108da27a421b88e7054a062c0238373014a014c12e808f042e1044178892f03d6078c1e982c30b920c0401940a5948e29145258a3f1482035a005ca45055e1d6a002ca4301da11b4238847d1b72033c66f8d67178e0be45228c6500520cbc09b8303098e20341ad8367147e292c52380d71482014c1aa8bdf13da32cc20680ad1bee293400382030c5e0014005855b0aba1584734818b00860ddc72488e704960e7c05782330c1a270462880e9127224f420387df10ae35bc1ae855f014a0912076c75d1489033e2198a44815b28fc2e580ac816720dc2b188bd021102b65258433148902266328a45147e29042eb80ce810718bc1df40419b9a0102033c0ad01dd016e6dc804500a1010628d8066800f28fc02d85cb000d007e0218db91cd20102003c08300b6001c5238a4501ea27a40648db9011212446bd8d67178e0be46328029065e04dc00f84c70a12145c1b38cb3020239a424e8a430c5e37dc64e8ca701c632f43be80d518a2101c3ec88330081007e041805b000e291c52280f513d20324526808901da290c51f8003020211f407b82c9017a0a4c12e80f9024606b423781651b7212446bd8d67178e0be46328029065e04dc64e85110a12145c1b38ca71cd21274724862f1bee314420380b301aa03946e6801e8203001c523805b148a28fc041849d01ea27a40648db91c92290c3178bc705f23194014832f026e03b404484911af638e46fb8d671cd2314420387df09261424059851701aa0d9c080847b08e211b466f837b17be041c2488d7b1ace2f1c17c8029065e04dc317808318a2101c3ef84930a12145c1b38e691cb20f34097839500763734010410780e637041b7803a82032914521862f178e0be463280290106016c0038a47011203d462884070fbe04046598cbd13d203246dc84911af6359c19781370926142428b8367093a02cc06a8e691c9238e464e87d9106600ec6e080168203020c02d8007148e291407a89e9019236e404484911af6359c5e382f918ca00a41978137148618bc51f800318a2101c3ef84930a12145c1b38a4d093a03b405980d501ca39a47248df704ba03dc05e82c9052603e409181ad08de05946e6801e81f30fdc05b827b0fe903de27580f7018211ac25740f781ee0fdc2c0888081ef0dd4091854e81eb29140218a4281e703e43fe40ed80b6291c51f8a4501c329042ab818f0006010c52140dd87ee0fb400185ad05a9022606e8355055e020c02d8a470ce628fc6fb8d67178e0be45228c650176103402980d7005229346dc89ed17be0cbc044813719be0c0c52180df0c5e1d6c238846d000a156c2ae85611cd2010c3b08e4906ee0e7c3a9824b18a22704119860d080e0e9449c87df092620341ad836701c232cc00580af10ae03a46b7835d0abe20a4052c88912ea0292070ca4504ba07d40874005948a037c1578355147e1c9c05d8a4d011227b406b8053081a19cc2ba811d03c20c6c3b0837706ea0dcc3a984af0f0a24ac08788d90afe07e400240dd947e016c5238a41148a035e2ab87270ce61d24098875c8177231c522408988f6030c1b440259b9a148405d4007800e016c4f480eb148d001e041805b147e001c2b083ab050a291c0128709009d001e0448a43148a016c0418a3f13da035c48180e1148e000c26b8a0b140a03744bb818b075a0dd42aa80f3000d037651f82c113da240c070879f04be183417d84fb059e1e7206bca4300862912064c82501ae)) (q (ReplayFast.packedGroup 6 0x441ba8671001210b430b84d105121fda015ca3f0006063a00fc0010af619ac04e401d948e007452689e900020a9c23d857b10fd0076346800080371f0c40c853d0036089c095801d003e18ac2128e38805300841a14027904a181a011c5ff01ce126c011400b80160002012cd7b0061008e6dc87c480430be40148a44803f398c45b401d9cc222da00dce690269004e1b38142801f003c009400d88fa0a92003c00718ca122403f800d1489005e14d8180801b0fec31880b880171efc3dc84e0801320fc41b867a800f00e4522400588120db41154001801a11cc51f8001148e291400d8e49001a11f44f485b11b7200142488d7b000e087466f8d67178e0be46328029065e04dc181851706ce080c00b80091cd21c9c00585cb1bee03ac04a8099073607b40708c51080e290c5228e3919be124431780330a2a1f7c249880d0efa01346c1836f1add006e522800d15561bb4521400d800e005c00685a9086a0f8c1fb8a42801b290c51f8001148e29140068e49000e080c0028017001239a45e382f918ca00a4197813713d2025404c839b0b9637dc39384911af6359c1fb862f09d6004415b862119be32741818ca70a22145c406877d0036026404a89c5020a19f200dce39003632745e38037080e314200dc88f1ade0092008c5ad00220f8a006ca450086290a004ca3f148e000439389e90012290c0068007085e005c0e98057148900265268071053e20bc2ae8009051619da006ca43000a12446bd8bc705f229146328029065e04dc6b38001000e080c006821d19be0c0c28b89e9148e11f42d88db906ce03ac51f80170e4e002c2e58df70c5e006c0018e69003a0ddc1ee839f035a007c52389bb000211f4003821d000a080c51f855702320b542c189730bd6019c12d401f94822f7c093848900fe124c40680d518a20e5401d8dcd004100760028a3f0002291c5228003016e0b5200dc043148900365218005092235ec5e382f9148a3194014832f026e359c00b8a3f0002008c15a8007056e188466f83030a2e3274288880d0efa223c6538a47003e000c3cc801d148209745ef8e49003638e4101862f004e25dc05b81ad08de39a41bb804700c20bac093809d095e09c4015802d091236e401b80d5007600fc72c83890fd200341c38090804f29140028a3f0002291c00f800305a9008e51f8001148e291400f8003148600141fb85ad05a9007e52285fd08120eb200dca3f000200142e58df713d22f1c17c8a4518ca00a41978137002e291c39384911af6001c1018d67015627144818e691b72290c317801b1c92000c2758c9d194e1444284851706ce007c3cc82b70c42337c40680d5003a29045ef825d004625dc0d682eb024e122401b803b00a237341f9402388f2250c3fd891d1012197a00fca3f000a000452380dc803b001451f8a4700021c9c2ab80f2803729140218a42802f291400b8a3f148e0004003842f086a006c0018a4307ee062c13d85aa803710bc0348a42802f28fc0028001002e11b42388bc705f229146328029065e131c003821d19be2034523847d01fa36e406a84911af6359c24e8cb3027e142428b836706f62f7c52085cb1bee27b47348a4318a218bc02184071c921f7c07588571c7200ec6e080731cb20f34069812f092d005e00284911af6359c523849d178e0be4659813f148a3194014832f098e142428b8c51080e290c31787df01c61df4447801f19be215c01d8d6f003a28fc00085cb13da03247348db91b8201a472480170002001451f8a47148a007c52180691c9231945e38c51080e0be4014862f0fbe337c42b803b13da03246dc8dc11cd2359c6bd832f098e038c3be8d6f003a124424e8cb3027e142428b888f0b9637dc02d865b0a3a327400d40179c72005a00fca430002008c0028bc705f229146328029065e131c5238c51080e290c31787df01c600044f680c91b7203540038215042212446bd8d67093a32cc09f85090a2e1df44478cbd147e172c6fb820307ee16240178003031e009c02086ff003e016407d8833024e01145ef84ee808300145238a45148632cc6328bc718a2101c17c80290c5e1f7c65e849d008200ec4198c9d003501060008a47000a28fc522802f000639a40138a43178e0be46328029065e131c62884070c5e1f7c07189ed019236e406a84911af6359c24e8cb3027e142428b877d111e172c6fb8dcd0041009e4e28903051e009a017ca4500d2290a013c04f0b460212000c001000e292c0ea81d70916290a00dca4518ca020a000ca4b08f6290c0008a47000e080c04b8a4508361e641bb8a4b148e271c51f851311a6001400382030036291c51f8005064a031a00dca4104aa030c329865109d21284232878d05ce1fec086809b0b6500065218a4b000e00040e581c91536006c0618a45073a15541fb844b09d60eb42d681fb11ea0af43078179035d00060178a4b1cd238e46dc8005092235ec6708d6719662f1c17c8a47093a04fc181851706ce27b400d80c3000e080c51f8a4518ca0954329804300523274724832f098e329c406885701aa00ec6e08001009602540be860b019a0e6c29580a11bee009c06c83990bda0102025c01b1b7200142488d7b19c2359c6598bc705f2291c24e813f0606145c1b3802f1c7239a45258a4504aa030c51f8653008639246328029065e) (q (ReplayFast.packedGroup 5 0xe51f800b0ab60054000833d003a27a40018005148200ac1fa836d0506001c23e847b08e211b4525855d0ac219cc2d8828b11ce26cc006803504660a7402e83b9076a0f045228049049a07040d3400780060db40174005947e002c2ab80051495000e0028e49147e292c66f8011148a000c0118bc7147e002c2ab8bdf18ca003c4ba801d13d215742b0828b0ce611f44d989bb138225cc4308977004200a404e8001004e00ac1418753002a0cf400682f508da11c401a8a45003208e40d083c91b721c9c1fa8e391b9a37dc6bd8c9d0a22005c4068007083a01dc009834d0bee31440d1805f0f96009424882eb0035008e00782d48037008c00d4011804e0044522402b805600744f48a3f0016156c00a800100fa03ac136402b800a292a013ca3f001629042ab80051495007651f800b0ab6005400084730151002e00580051495002e00089e90ce6002c41289c7018a23ec2cd400b8002002c0328a448017293400e867313d228fc3938001005600b423e847b026203ac1588a4507ea0a0c0018a43007a002c0008a45007a293414183f503c211f419e89e906ee0f741ba88e7001a26cc237805f08ce00d417a816503420bfc471887b02960202005c0b7004e002c13f808a805b00ac5268011148900ae0158a44804f003c41e806301961fd2005c00f016e0004526833d003a19cc4f48a3f0e4e26c411c81a10016009c3fd87ad09c1009e000800b0f521fea008c00107ea005419e82a7066a0b2c4f4800f147e000c2d680110fee185c144401d88e60004153890a802b001452585cb147d003e007800108e6036a007c00f000a292a007c00f08662912007ca3f001e29042ab8727082a2914000847d0751003e33989e9001e1d6400e8a44801f00544f4800105420d54522840d001e00743958243017a030452184a90cc1007600083770a99003e00082a108fa23140078375017d005652688c7148900260048a4b002a2912004ca450011006e388801a80130024526801508f619bc520861f148500260048a41002a0074013847b016a19d404381cb0aaa17cc39d863b059605a44f483530a520a2c1d689770812036412f810b085a134415d402793d6002452088370a5a21e200ec01d08f602d40048a410866040c4f583410a5a0a1c1968799030600b401382b7056a18f41798079095205840b682df08be02dc521402d8826186200ec009148214b441b89eb10f1002652180150b41001623d800508662912002c02d0002291400283f513d2007401782a701860ddc2d68011001224e4051806d0c1a13ea017c001054e1c4a016ca41003a000415383f513d214cc49a80a70b5a) (ReplayFast.packedGroup 1 0x291c00480010006293423e847b08e6292c4f485b08003000c5268001054e007c00083710b35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804804080a040008050000000000000000820084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804804080a040008050000000000000000820084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804804080a040008050000000000000000820084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 101, 107, 172, 174, 183, 198, 205, 207, 215, 222, 231, 234, 243] 0x804804080a040008050000000000000000820084000000010040000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 99 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 111 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
