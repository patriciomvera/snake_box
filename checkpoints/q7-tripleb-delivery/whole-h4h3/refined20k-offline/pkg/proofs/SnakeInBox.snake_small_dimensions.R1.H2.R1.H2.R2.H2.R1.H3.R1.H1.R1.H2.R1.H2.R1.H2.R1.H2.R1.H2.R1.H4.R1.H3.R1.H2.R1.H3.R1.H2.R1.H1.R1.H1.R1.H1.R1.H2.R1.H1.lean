import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x118a2f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1a232462889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678c7)) (.fork (leaf 0xde19c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x420740c815)) (.fork (leaf 0x1822e45b899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6d66234)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x107151) (leaf 0x19222424809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822c448831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb2d5e2ba)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10b139) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ae33c638c3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1722dc53897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xbbd702de)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c631461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x110a1f)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb0d5a2b2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10716f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb8d6a236)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc5a899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11318f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe618c29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1722d452895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4d62234)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xee1d439833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19422825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045f8a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1da2b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c658ab)) (.fork (leaf 0x117197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c31847) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e1b1) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a804)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x19e31c61847) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x79072)) (.fork (leaf 0x1722dc53837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219422825) (leaf 0xbcd722e2)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 99 [97, 103, 35] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c2b837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb1d5c2b6)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb9d6c236)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc5a839) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x85)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5d64234)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1101b9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c63847) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [103, 115, 35] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11620c05803)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2023045f8b9) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2944682d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1b232462889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11b806)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1a433863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a473867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xee19c2b847)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb355f2bc)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4778ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d454839) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ce33c638c3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x72064)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbc5712e0)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12222408809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c631c61883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10f195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb155b2b4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c668cb)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d45683d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x17e2e45b897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb956b236)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181f7)) (.fork (leaf 0x1131a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x11518f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10815d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x17a2d452895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb5563234)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744c821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2e45b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63cc758e3)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822f45a89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be36c6989b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8569236)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45d89d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb4561234)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x10817b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d44c839) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2344580d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10c175) (leaf 0x12c828))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xbd5732e4)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbe15c27847)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622b448831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb255d2b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ce33c648c7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2d44e83d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba56d236)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x132834))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb6565234)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827)) (.fork (leaf 0x1141b9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1d239c728e3)) (.fork (leaf 0x1b232463889) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1161bf) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbf57723a)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c22291c3190a4513962728af485430a8414d82c28a6f171c578453595e6102420880e908720b72290cae702c612640e644c58556131228fc08314c22bc228ec163084d146e57a851994c2292a0e8c1d115cd145e0048ab3145e29fc56b451590962ea4427450592d225ac16544ff8a121382263c8cb098d13f6484890116010c8619083230585131e46782de898b0a94161408381061b7225ecaeb0a12025410844bb8b8e171407084b58222044c16e44b395d6142c04c8210896329cc53084e8895f142c27044ad89c212ae18e831b05850116022838e851b2bc4454828d115912a617982f905b9129e7d98fc287270e4c6f6449b872637aa249c3931bd112461c98de689030e4c6f243298652340a23ec3291a0111d61948cfe88e70ca467e4471865233ea199c33319e911961998cf288c70ccc678445d866633ba22dc33319d90d661ac8cd688af0d6466a445186b2334a227c35919a1108e1ac8cce883b002c6634389871231ba20bc38918d910161c48c6a87f70e24634435786ae31321b3c36718790fae1b38c3a86d70dac617433186d630b2195cc1f06560cc460843e9865630321e5cadd0d2d0efe5708592877b2b742c1426d95b609b20a7cadb029d021656d8084808b171c2e2804484d709ac3d48af2877723d45d888f8877324ac4794045808a03621dbc31705850e6e17485bd0b650e660838ae4872737840008de2839b0734573438d95ca040c015810886eb25b44b782ca86bf2aec4f8409f8bbe027c575435999960bb4666433399d233ac0b2c16515cd0cb666c8b3b19b50ca667b82fd19f10c9665b8cb5166a322a005cc7500160de41c48cb1064a317c6378c8100160e241ab8cb1064a32cc64b8c99191631f4636838d18b90c966508c9f18aa2ca462b400b87260e641c48c7106f2318c1ba8c5306ce310c1af8329065a0ccc1ac832500163f047df8bd28017002c5f04325864a2fba1acc35917f10cce1998c06865b0cb460b43298652309a1afc35f18690e666428c7487270e241bc8357193632746458c75190231bc630838d989a31145918c4686570cac5fd82e517f90cae1958bfe871331941778c6686f30d5c1ba8c5086af0de41c4835706620cac6108c231836303c6088c0b17fe092c5fe438986d630c21bcc367187d0dd61ba836b06be30ca1bac36718810dae614800318550d9e61b82e918710d7e194835718490ca6196832918290cb6199832d18090cce1ac833317ed0d661ac835f1f7e3ef45e8435f80162f7a1acc32517d90d5e194833118250ca6196832918050cb6199832d17e90cce19983571f7a3eec5e7435780162f72199c32517d50cc6194832b18010ca6196832917e50cb619683311f763ee45e6433180162f6a196c32517d10cae1948bf106560cb47db8fb517910cb60058bd686570c945f2432986520cac7dc8fb717950cae0058bd886532f9c192cadf17c5002e56d8bd4801300245b9800a863f00245b8800a863300245b7800a862300245b6800a861f00245b1800a800f00245a5800a800b0014588800685fb0014587800685df0014586800680070014585800680030004584800285db0004583800285d30004582800285cb0004581800285bf2b8456e8afc85bb2b7c56d8afa85972b745708af885872b6c56f8af6856f2b4c00542b395a2002a158ca9f00150a6654e800a852f252c00542959292002a149c94700150a463e38006851f1f14003428d8f86001a145c7c1000d0a263548006850f1a9400342778cfa000a139c5ef000d09962f5800684bf17a4003425d8b5a000a12dc5a9000d09662d1800684af168400342538b3e001a128c59d000d093e2b68002849b15ac001424b8ac6000a111c0070ac20012110c0070abe0012107c0070aba0012104c0070ab60012102c0070ab20012100c0070aae00120fbc0030aaa00020f8c0030aa600020f2c0030a9e00020d8c0030a9a00020d1c0030a9600020d0c5470011067e2a280088333150400441938a4200220c8c51f001105e628e800882ef146c00441758a2e00220b9c4b5001105c6259800882df12c4004416d895e00220b5c3bf001105a61de800882cf0eec0044153853200120a0c297000904fe14a8004827b0a4c002413b8522001209cc28f000904de1468004826b0a2c002412785120012092c2870009048e12f800082430974000411f84b6000208ec2590001046e12b800081fb094c00440f3849a0022077c179000903b60bb800481d705d400240e982e60012072c1710009038e0b7800481ab05b400240c782d6001205ec141000102ce09f8000816304f400040af82760002056c139000102ae09b8000815304d400040a781660012052c0b10009028e0578004814302b4002407d8156001203dc0a9000901e6053800480ef0294002407581460012039c0a1000901be03e800080db01ec000406b80f20002034c0770001019e03a800080cb01cc000406380de0012030c06d0009017e035800480bb0194002402f80c60012016c061000900ae02f8004805301740024027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b8457446d78dbe2ba2368c70d15d51b3e00387868d9b00043c846c7862228e2362c98715e51b0e18c8aa48a8700143e6431f863e150a35ec74d15d91aee3a58aec8bf30bbc2fc46b591562bc228bc9310a2d1abe00082608bc3027457085e08d5722b4578430f861e2532204c40915e51aa6176814287830c3c1e046a785fa1aaa352c2e900fd0b3e1678aee8d470b9401841d383a62b9a34ec2cd15dd10462088af2880f101c579440d881a2bca205c40b15e5103e2078af28d2f0bf40bd44b7862212da0e7c1cf15cd01c600180708d070bb43414215842a2baa10bc21715d5084e1098aea84ab001c12a421984322baa16bc2d715dd0b5616a8aee85a30b44577468f93122bca345c98b15e51a264c68af28d0f0c7c5664685949a2bd2340ca5115e900260048ad68cff292457a467d8e9e2bb233dc6dd15d119c64c18af28cdf293c57a466d94962bd2082c10515c9040e0818ae489c7138c57a46658cca2b92333c2e90b65197e32f8ae48cc7199c57245498ea22bb2228c66315c911163a48aec887f00242a44405887e111457f436b88a2101465f8cc1196e32d41928119193e3294647836b18e91016336840518ea0dac6488c7707f617dc30383eb066218441f48c09162e302a336c4051916323c63a836a8cd7242c1dd46618a1a058c1ab465d818a030c161465b95ce055c0ed81d68ca32b9411f805302050f461e882c28a7b018c017853c82130424572464f8176045c06d464d91aa2374580464b80c20b72308c611183913ce2798f868c9313cc7c24405880a32aa303c607189117de2fb8c588c8f2bbc01f806305a11916575809b047e0842321cae90b86190657487190dc118f64ff8a050a8918ee72982fb1ca918de6c5871d1b1918d675288d11d4d18ce12383b30cba0412318c38d05b904e657782cf02720b42317cdc7048e3712316cd991b36362c6c68d7f169235da315c8d716010b4e1698aee8c53036459680d68c4f0a0c218462582c610ba311caef0c430b5c58a82d28c3f02ac05481cc8b232bac10c8211085e01dc1f3405b80b61644572461d9412179a30dc92511e518665748af5149e1bb437041d583aa2b9a30bc2470eea2b9c57284a100b2073230ac15f15cd184e5308af08b6323344648b0089ff13fc57a458795e609a421c840c81c3038458a80dc8adf1434108449d893a0604237441d958e161a123caed083a091c573441d8ef62b921bcc5dd0cbd0d6635b86b905950d5e25085b086670b942b7432d95d21b945cb86e0824702f409182c286532bac34f87170e1504365728399164e0432005c32d0c260ca4199836719ce0d640058c7506ae31f420e83251925002e20e832506f2325c657800b1991184e3028d10865b348c6908613065a344a309c36719c6119423e84578c0a343a1b3c4570c261014657836706f23262309ccc5080a32a464f8ca1198632dc59b8cb4880b0d9c64a8c7506d70cac63c436786560d5c63f432b880a184c30a836706d6184419546158c0e312a309c5f718b518463088ae51832164460d46119832016c60d460f9ba6001c6ea460d9c1a0014707460b9c361fc470e46098c122b9477083b31dbd182676f893d1dc115c65778f57091e3d62279c5711f0613cc7c045718ae22bd220bcfa3063e3e921c4cfab00123eb21bcc35719060e242fb837918bd0d5e20b86090c0e0d5a304c5f718b9181e6228ae90a6e311a302cd0515da1aec68346039c020a146ff421184222baa300c2cb0fc223ca2ffc6930db917f60ac81db03a917ee57381df009a07422fbcc55013a315a2face4d1cc2398c7298e551c8e2d6c71f45f385be0bbc16e45f180020a8c2f545ef90d22c022f6c84710a216342e982df10c22c022e9c85f0ba517ae13382608bd32ba43498ae914be1dac37145e793f22ecc4f945df8dc62ba22e9c86505bd172e2dd85b286170c2c57744439e6a110c79b45c995e626245d2898a8b830c3418282dc8b7f2bac10c821101260b74112821f15fd16ae7528ea711be2bc21dbc313076d086e10d8aea89e713cc2d58af289cf139c57a45b995ea2a144b18a48826b0ce409a833e8b630a0c21345af92b2256c16545ad8d6a2bb22d5ca7115d116a625a803d01b5169e52e8af28b4b1d6c3af804101b5168e0b082108b431f8c3f482ca80b7016c57343e7887210ec16e43e587ce0f94161459f95e222b45d288ae8b3b22a4578459b930a2bca2c9caed0e95161679a89b71e6d160e46d88e105bd160600181f502de01c2245c48b15dd15fe579843b029610322becaf30876052c207457b84f610e42bcc431167e10aa2bbcaeb02b6089c1094575924a24c45804573957e23ca265caeb09be132c10845719f023e0c5318af08ac7125c2b1456d95da1dd43a6456b967a074a2b4c96712ca0b2a2b3cd3f1aa5159649988fe8ac70a0c178410b82162b922a2ca790a89158657381d7167e07422afcf6b06223db22aecae50ab708fc0864107821a2b9204fcae5164a041a04ec09d013e2b922acce771d19155e776830f1ddd154e7c685528aab2bb455f874c8a8f151c7cb45538a8e3e522a8c9b1135e2c022a7ca7f14ea2c022a6c6250cc9152e79a843d1e6d151e7c883191f2515165418b0083af075c57345418e222baa29fca7715022c0229ec1630932076229dc42d16a610ba29ccaeb150e) (ReplayFast.packedGroup 6 0xb0a1f1c97107c62bd23fbc15f0d511fd60be86a88fe7058c2868661109e212c14284a3084d1fae1688b4d05a91f7e0498214851f1a2c147859a8fbb1a4436b47db8eb21acc3a943d192a60f423ecc9b3136a0b7a3ebc5cd0b650f761ee83c307ae2bcc3eaca5f0cd91f4e12386bc84372bac10c8b2b043515ae573856b03a11f463598a0913f90f463cd85b6879f0f3c1e847cf8472090457f47cd813a176419e47cb806a03040bf86a28f930a0435747c7829606b2057c0af015a13823e2caf50a1613843e1c1fb03f20b0a3e0c24708891efe3b987550d791ef60c184448f5308dc35e47a784ce0b0c0a383d503f21e960ae86a88f430f841ef82c28f3f06945a081a68f33076c0ef82dc8f2f00fc0ef81aa8c3b1acc30e479395ea29744ab866c8f23051416e478f806e062c351478d8f621b323c5c90d15e11e264868aef08f60104168426b84d62bba3c3ceb51d3239ec74247859e72181a3c0cf111e551cc67888f2489273c0476a84928e433aac75f471f8c063a6a389ce811d351c467408e948e1f3964737470d9c5e390a307ce2f1c91182e307860a8e1736446d247099b2236aa382c5e51af51c0e6b28d7a8dff35946c045a98b52354a211c4231a611bf668b8d308df3108c69546f59a2e34aa36ac6d51e761c8479146d58c121c8479346098c121b5438f8f028c13182478946d58daa124c3898ed68dab18bc3888ec08c5f18343878eac8c1b180c3868e968c07180c3858e828c0712043848e708903118c3178e5a88c70fec3068e4487f7180c1fd8463090237da301c6031c610fee34d83fb0e0a36f234dc6050e06369a302c5f30dfe364a2f9c5e50dfa35f22f2c5e50df2359a2f2c5a90dea35522d4c4710c0a3502238c42308e234b2211c45b0846346202ac01d003602ec2d44031801e00341728055054200c22ccc30d10c621b418285f28b2f1e042f2457194621a6a2afca310b31129e5648a98876b2b242cb4249958e1b52118c2490461021e124808684df0ed4137432b86561cc21f4c32b194a0fa42b88cbc88b70cac22d84a7194d13ce2af84f28e5b157c39647298e521cb23c1cf331e8d1dfe7988f468efb3ccc7a2477b9e623d123bbcf091e3d1dbe7848f1c8edb3b2c2fb476b9d463ae23b4cea11d711d9e7518eb68ecb3a8475b47639cee3a3a3b0ce4f1cc91d5e7288e648ea33944733474f892238ea1c9cdb107251d366d983928e9736246ce47479b0e36723a2cd891b3d1d0e6ad8d708e7b35746b9400b8016353239ac00b1a951cc6652845a86571cc41958c7a8e6331dc64843899f360e2223ecf99071111967cd8f9e88af3e647cf436786ce34d21f5c3671a65002e1b3800b1a6d0dae1f58d1a86cf1cc422b847d08ca0dac1b38ce48e630fac68f472f87d634721c4cf9d0711151e7c7854689e73dfc279472d9efa13ca324cf7b0c911cae7bc86488abf3d542af47299ea6157a308cf510c211c9e7a786108c0f3d3430347239e96181a390cf0f0c131c7c77f45f79dba17da24dcedb0935155e76c85570c123b9a2abc5571de91c7e389871f1da61824771471f8aae3bc2389cebd0e233aa4387ce930e1b39fc385ce6d0e13395c317ce410c1b180c71644919bfa124223acdfb08e911ce6fc84728c1737d423146038902182c3068df30c06380a306c60d1c21182e3058e1e8727370c1c9445d9b821172227cdbf089d183e6dd83fa89031c14240860f1b7218bc6e4460f8c1e375a382cda30e07363c37fcd790dfb358c37ccd510deb34f4302cd2908e3108c68a445b99760fa2211c5710c0a11c422d8cdd1972108a302c6051a1115c665184a798ee3232198cc0b0661105e60483308713129c1c484171f510e261c48fb0894f129c2b884171f4d15c61c48fae8abf157c7b485711ebd157e2af8f728c2318447b385711eb918462af8f708c0f181c7b285711eb5181e2af8f6e8bef17dc3048eea8bef155c77c449b89361824774449b8aae3bda249c4930c123b92249c5571de5124624884930c06382a249c60d1c3112463058e2688eb11d424886031c1112463068e1688eb182c712447388e611d43018e0688eb183470a44738c16388a231c46308e6180c70244738c1a384a231c60b1c410e4e1c984630c5e3742231c60f1bbd117624d845d0c5e373a22ec60f1bb9113e249844f0c5e3732227c60f1bb50fee24883fb0c5e372a1fdc60f1bb10fae1f5847506d6338423143eb8c0a34321f4c3e908e611742278cde87d31814685433187f617dc30383eb06620fa430846958d2a2ba2379ced11d9e243457843b3927a0ecc57245ef8e2a1c6438d87170bda1ebc16f858d1096174c2f742cd95de010406d80d9059a2c842e045eb80021fac2f58aee895b2bd428384ac8c572bd428584ac82870bb40c4815d028516ae7528ea70b5618aa2dbc0010fc21ecc3c845b385d216dc2d946278a0e189a377c2ed0792051c0a1407f85d202dc04a807e8dd32bb455f87488b970ba42e545a795e209ac13385a711551b9e174809900fd09860008267078e0982372ca8515122a2c28e8aea8a9b153457242ad854e0ab41dc46e3867e2d4c1a046e186862c9c19e46df95d21b945c086e282f70bf421d815903b6052c0bd409f813e042a05ac2ef016913a62748af489c3138457a44eb89d62bd236ec70f15d51b6e3858aea8db3))) (q (ReplayFast.packedGroup 6 0x267c01681cc8f731edc3dc41d395ce074c58d81d49343263413947b98f72109a4cfc24703a9267611f81cc933725445428a5280bb017c02e81aa93331af412381d693232ba40a4814713211d7e3af803b01b5265601681d493271af4573824703be06ac05481d4932319ec52f8af2931f05340d5498d8eb21d7c0d4498b873201d4081414d829a1a545794989930a0e3409a82dc930f38fc72f8e2b0e1919fe543867e930b2b9408880910211260e06c807b01b525fe04d833881c7069c07181a892fb2b942288b830cc525e608a811715fd25d60a982dc92e31f944b0496b864a116c45b8c9e92d32bbc34e8b5905a9258649988f292bf1e2c1d9835b11f9257617e82de912f2bc453088aa907320e4420889690732bcc4208f2f0f0623b441c489d90821bcc46a8e631cea397444e436b91a2349c5738d13111a0dac6978d4290ab210437988d510a921c64208870929b210441c46098de62354468833110de1824792476d8de61db2249c8d50de6124a3c2c8410f091c8e42087229297234446a86f3066221bc3048f2a8aaf1bcc2ab472f91a21cba305c86f0c150fee468886f06620fec724447390de11ca302c8d1066218146d5447590de11d23a7c86f0e9d0fae46883ea929323441b5442386622344211436791a20d9a301c33110de23443018e9488c72344437833108c51c1646883310e0917ce46883310be51836198886f11a21832240c33111a221bc2408e6e8df30cc446886f88d372344198869a928f0cc446886051b4916a646883310b5111c6468833108e1116e468833108b50c9646883310649179646883310bca36023a1c00b0e851cf6005873c8e3f234443783310e3d1ca6420872889e72104279472d90821cb2308c8410c211c9e42087268eef23543bb476f91aa1dba24dc6f3093517de3798ecd0bed251646a8f0492872354783494184d62bc249fc1610d5124f616183b712770a0419c492d82c60862493c62d1abe35a2491c9ff140a2c02490c7370e660b7a06ec0df1626037248fc49902be073248ecae50176042248dc91102760b7248cce530b32395248ac9e313d21aea148c90b052124461a4835115fd243e29b8ae8920f0a8c15482c292072bd4544867e8ce732dc3398cb491e32bac2868163042523be4a887d90d1523b67a08f430b0a3c8479448eb9e6a232479b48e98662234469385a891cf1e2c1c788fa91cb0bd417b8afe91bf24ac47f48dd90823cbc44a87830e5a1c9c46bc5470e56154c46645338a66111239ac35913e1002e468873500162234692400b87d6002a46acefb07c63bf2468ccd911a233640a68cda91a32bcc34a8cda90832104573486f90de2bc2466cfa10711232e2eb8666892f125c23748c99392271c16f44a3894612644fa47c783b61f1a460c39d070d22fe04e85dd067922f6543896314a520364068af29173128c24c89fa916f32dc08c8cb4916b014c4998ae491670a0c1d1834291632aec4ab8a52915f00d435148ad95ea2a2434248ab95e209ac148c5c50b390a2e148828b0d6922a64508b7d0fb900ce019804b0d45229e24c846e8fbb2ba438b87dc91432ba438b86910bbd213e5738163109e214402d84a30399081e216820708610a1e33d82870db1227e01c86a2811b023442d40ed884e10bc13d80ed05b9227673988559d163a7442a489b8a1213b2045c08b10b5226653086d8912f3cbc3c18839112b152c7a047259e523cf20f5cd3903d634ea20bc159087614ea1f4cd8b0e4a3632195cae90dae2e4c36c432586560c941f44331882e010c198489393da27a433648919e6a272479b488f81ba017406c488d9a72078c69d488b9d4a0d54753488985ba1e6401d87fe910f10d420848858a221424342488388562d44217488188ae11f243fc50f0a0e1a1243ecd611ad121ee1d38879821604d425a45839d4a160c75348778502109a43ac4a315cd0abe15a82af058502d604780b490e7212c5d3884c90e33c842a5877b1e5a3d0441c486f9bde09ac6f84435886e10d2435cd8b0e663632434c4b501b51a163378bc70d09219e1d983a70a2a163457248558ed61e1c3b68ec70ede126c42a485d8e2a217236ecaeb0e2e1b72432ca2d160121862de82ca825f14dc2e280d8825332dc65a8129025e0b7242fc2810af107a60f484b68f5b125457f44c785be131c3d688c690bb1c6c580485b81021a9242cc0570f9505b60b68afe90af1eb442848558ef63c1c41c8f191e5a3d02424c7bb14562142420cf6109463d8a41cc7290e4e151c39584570aa611f221ac43515fd20d638c82de906716f43334831886a1254217482f88f21272415c5d90ccd209e2de86d6904b2bac28681630c89208e5398af084e719ec13985de904321ac4338b008fe714543f9481f817e0304161481d84d62bc240dcaeb0126084c40cc0a300fa037a40bca2513fe27ea3cec79d0b6d2056577847b00820b3a409c215167a085a408c0bf01821e82407c7cf03a9203634889c90ce1202e283850f0cfd1b7634f86dc901328b40044541884e0ce40b2809d0a81201e14288c3067120160ed8598900700ec09780da90030a6458047ff83522ce40d7413382721e640d44131826604c457f47fd888a2e6c35e47fb830a0b0a3fcc09d0136197a3cac7950f561b32358c3a701760e1a356c6b10d5a0b2a1e4c3c9078e) (q (ReplayFast.packedGroup 6 0x24343554a558f3a2bc2528ca8f0011250e14382de900b3abc75886351d221c42400cf3d0c2118ee72e863b130d1dde52e866c8e971dd422246c394ca1b0a3a2c74b0e8a362c6c68d831aee2d246ba427395d2297c139476f8566200234ac6930d2a1a4440281aa8c632b941db83a7026a18c22fbc5f70eed11ce2fb876e889f113c23943eb87d6351a1b3c3671a911dde4a18776949f250c78d44918aae3aac762447588ea21bc2488e3c947b11d471c494588ea38da2abc5571289126e764849a9433081451e481d83e228620fbc1f712da168440e86cc816b008405a48ef91de2bca3dbc1f10f6d27be18a89ee8ebf1d6c3af451195122bac288892c923f062448f48a991522ba2433c3a310cd201e28788068f7f1efc5764a4b8b7a199a457caf514ba2544525478f85561e3a312c5090c4913d641184f48ce3014c45746218c422bba224c8630b8221b44ae44439e6a3cdc221844887b70f6c33845f18b6a173c33343c7878e0c4c14085f08ffb1ff45764a4d824e05042144a498b9a16d433347eb8fd62bba136c94104d91bf639786fc8fdb2b940478108890b1fbc3f682ca88ff121423f8afe948f29843374a4587b20f6c1614a439d8e126a28dcaf512de146a51eca3d15e52906246831e915b2bd453088ac947b1f6434886c494771a3434147b783ca1edc50c46858d0a2bd2443caf3063e221a51cc375146f29842e343d387a60f5416146178b7a185a51ac3a9070d28ce57281091636042a3b6c76d0edd22be05c817f115d0c2e50a830b15fd28c623885a90ace22346924a2f95ca042458e8106944f253c51587d094473c2c57987811e861cb42a388cd0aa61cac3088f3d1e7e1614790873094433abc50fc9451d86155a409c81315d52876010801f025123b65798f0b1e2a3cbc3c187290a8e23342a9872b11da1c9a50dc77515c91a1e53486868617394c1858e54943316bc50bc79b0d99285672a8e5306122bba509ce5316b63952390c721092528463f6835889d32bd42718b5f09d1215e4958856941f2b145764a0d95ca24cc32f49678d6e259c4f84a0b9266242c47f4a07835e2c640d6482390462ba24fcc43b02b6220a4f7caf10cd5275609f82dc93632bac6ba8637135335fc6ca49a5893210b45a987f692d7322c4b545fd8bfa2b9a148ca61052126561488af08c5b2bcc52f8688816b12d405a4137884e04dc21746178bb6199a30ac6150c2d101608a8117080a12d220acd9b0c5a35d46bf44138826105419c444988922bfa3cec90b11e91806575850d0b4507d66c589211b1907ce30088f2830b07cc0fa8afe8157025c352409f816e02e41614085897e13440c28aef010a2bcc23b809f028e2bca04fc43d081d02165778185010a14c45768ac509a2132426b84d5134a027c05546478272191a04fc995177e273c5df899505da2bac04f83bb13521e745df899514a629fc4d889af15e22bb427e8ae90b7a1d544c8479d8f3a0b2a4d4c3bb0f1602a440a8ae70fe226a2323c64705b927467598f411d8e3cb424d89c992863c624d2c4d709a219c4573499f85061b824caca5d15e1264e24c84268fef12642174185830a2bba3dac103165a0412338c1890fed187e57986950ce106160c28aed158a134426487b5015625440a38af281572b9c05480ab15da1264217842701d204dc16e803d13261ff412389950c3d264e0558aed0f3211ec574898d13251ed63da818915cd1ed626884d71391171e5448a52855b1f8436687b10f6a1b82127c33f169e0cf20c2c5c7030a093c4a08148849f134426b89c903122b9a0a4c14702921b120c2c4d109ae267c26a808515e206142e382ed0a62093c5768ac50992051c0a48af30d8a2ba43cd82cb15de0e6c04e83bb067e1e2c1568814830b14c45768ac5076623cc47c87f10f16061440a499f93de1aa40c48ae6830b2bb456285c709a2132426b8185133e273c575814502862b9a0c2c53115da2b1440e88f90f1623cc3f885c7030a171c40e826b028e134426b89ef0d520624573418595de0614020847b02720b7432381ab131e051c362499f82aa27540aa86a903122b9a2e3caf114c22ba2127c4d109ae093c5748a5f15e6051c0c2899f0d51093e042853115da2b1426884c909ae13545748185049e171c0a3814502921b14577847b103a01044c683bb0f16205434e87f1055a018c4b082dd13a22b92127caf10d76093c0c285c711ea051c0a489a51321274609386e0934b229436246ad83ca068c3568aec933f057c57345c78d52057c57342718f1623d2135c9d115e5027e0d189a50fce23cc4b083b315ca021e04d833e810b135c268808513920624573404f809e027a042caf10a622bb4562814707761e2c4858aef0082021409d8270810b2ba4577847b008205140558af1002e004c57682dd010a051416e80a9015627e44cf40858d7a1ea44c6806300be1a7406b826b0b8e09b4043808484e304fc4b44087810e09c2501c47b138d2806464800305b927e624c8ae693df057c57346ad8eb21ab435d49ed94c2294a4eac0e9085e126457349d18d8a2e5434449cf950e294a4e6c003069e0b724e4c6150d51271e02081a69377057c21349b991b60b7a4dbca610cf5188609d813f0c4126ae3db86cc935325845298ae5150e19124d3ca5f14a526961dc892b0c031f9c300499f848e) (ReplayFast.packedGroup 6 0x1ac25cacabb07752db6208840d10462db2257c315095d2e4e04e883297232bb456086b30d75295618a8a548f1b16843cd89590f192e3e3cd878c90031dec4e48800971b184446b476f92521dba5c5cb2305b92206308878509e619244404b8991160b7449ccea5069e3a9a004c93900112e1e2ba88fe90033cb478a8f411e52200446b49cd9d4a3a9c44589cd0b0523be5798205041e1a4447747fb95e61e8c3fd4b858f361ecc3664b83890a2dee49788fe93d7279c4f5866c964b2aec55ac7e514152a3e752834b1d4d28c60a681ac944721345bd885092d7218c16f44f995ea13bc27c84ea929b39ec19848818a8e154c440494b92963cf2476c72d1e7a151c30888810e571cac2a948e989de13c457f48d1904629bc20448cd89e229aa438cc7512d521be59288cc90732c94527883910e22ad2317cd4f18ea28c22abcb251445124e7358d4f18ea155a198ce6b18ea353c547849310de0cc4468862f1d7d237659288ec91ab2c9441c489d964a237242ace6b164a2272420cd4f18ea23a2379cb2510a91b56592894c8c1339ac63a8d4f151e1822303ce6b1a9e31d4547884111a22354379886f06621b54303494b9cd6353c63a8a8f12951c3e735870e87f7353c63a8a8f07f5181663a8d4f0c091d8e73587628ab339ac2ac442398ea108a301ce6b18ea353c547860288c731d46a784628e0b31d46a787048be731d46a785f28c1b39ac6a78c75151e183237ccc750df11a6e63a8d4f0d35251e63a8d4f128d16a663a8d4f0b510c9663a83248acf353c2b345e59a9e31d42f247439a9e1d0a005cd4f0016356c6b9471f9cd6353c63a8a8f0e3d151e59285468aa72c942a94b819cd639ca5bfcd4f1ab12df66a78d5696f339ac73a4b778b42207246fc7e511bd2dd649b8b738b1e211a559c32d15651066208841909d5138e57a84eb168e138a01cc039059d20d638b883496e3242c56088f496df051c3544ab38db21b7c4118ab2818b00e40624b6d829a19ea5b2cac10cd5237e4858ac111bd2d8e560875282db10340b68b61881205d4206481595de0e3c40a44819a9e39ac63a84630e1e2c9c24048d7964a1cb446b4b5b87c6229a5abc44b05de232230fc14d0d8a2f0430f4b5594121acc4f94b53891e06a24e3caef091e28244e34b51889610a25a7c50d15492d2e43a849906bd2d266a78c750df222342b347098e12113a5a1c041166d2cf657a8a5f0cd92cee5aa869c966f051c59ac489034d2cce0a98b3181de0b723edc7750fb500ae015805f0ac12cbe052806113a90eb61d6843e84372bac0b1821a82ab05540a286a896572bbc244869c96532bd45234b27942638fa592cf890a1e3e2a39ecd4f1ab21cf220acd8508292c8e38e822b15d52c8650786ba963f060c5734b1d828e1e92493caeb1aee360c4934b1b95ea0c54285867395ea19cc27049b380be0b723f3c9c91e591f863f087e705951fee57989b30d11061e0c387fa962f1c3458ac70b0c152c461a08b2b06851f7e28587de961f362c1138d8c961b28740948799029606aa238cc7515ca328445b847096170b2c3664b098b4221ca583c50b0c89116e63a845b12d52b0e6b58d7f15852c164a28e4a95370b0c4ddc099067119ce5b384e688b7116c192867319411a0e3d082831375165e35b868284cb099437b82b10bc22a542cb8a9a96072b94286809b06762b94142827b050612d4581884c92bb0d3c46d895c9607016c085497f8a1a25fa090caef04ce0a04167812106712bf672985c11ca92bee73085f51ca639545628e3310c607d457cc44f1b2a36a257bce5308923952571c78b06ca0eea075c0eb05b9250e307863a85230a4457846418c82250a570c029035505860b086ee8aaf2a3c2ab88d110de0cc43178ec4889f2a3c227460b951e182a22eca8f08b91d36547874c87272a3c1c94463951e118a240ca8f090121a6071886895bf1434049833c92bb257416e448f891e2bba56ec96315b728ac4fd484b867e0cf41d9828510a11a8e02d8057116a212a062c0c500a61a8a56cc2830c4e03542134ad789561392144c28f05120b7a034c06900da084256ac16308652b4e1a1807906712b46283850f0d01146657a8518959f1d6c3a9495b92b628ea466ce851d3e1dac3b6877b0e52151c46685530e561c9c7a08f2d1392290c566ceb30f0e18d4748487d9b32105431b887c9597000c1f3444b8896113416e4ac98f160e3c47a492192422ba2563c86b15d12b16729886d1ca92b0e6cb8d5f0e052ad67858f1494031134500441f883e3c824cdca5d13352ace0a6840895632ba42de867a955f243c36b4aad8f162052500c44b14012aae06a8430955308dc33d4aa7957e273a552c16313252a8e43a8a2b14e528be0478a2e954312245794a9f8fca0ee254ec57915cd2a662508a72952f026c1d3833895232bd44ab8abb0eed2a3e6db82371b690d9e1b38d271a5d19de5748a610b8a05343ad867a8ceb19d433b82de9517255c5794a878f62163c165438b870e0e441c58afe84eb09d43574a7b95de11dc13382ce94e7142428e4a7195ce06040e64a6b83c2077457f4a6992ae294a2ddc5bb0ccd1c6e580871b14ce1b62532c013001e1e8428481610855298e4fd8b9d13e10e3657283a70719296e1ab84a105062d942144a599a261bf46a18d45111a349437a4a5795e2)))) (q (q (ReplayFast.packedGroup 6 0x1f94560897114de3d2446e8a1f01a21c3c7298e55158a218c41a86951d763d244a785af1e4217c447586f28d2b27ec2478c250d2a177a62ac4a115cd314e1d988f298a3045c62749879a2625241b38b7f1abe35b46ba8d8315d22bac31b8d9915da2d944388a5916fa35a44d88daf08ba36846d4844f147a1cf43a2874d08ea322c5608ebb1d223d247158e330bea39345bc87510ec63144689894906ce1cf45bf8d5f1ada1d146ba8d8315d22bac31b8d990e9a2bb45b2887114b22df46b489b11b5e117423a8da11b52113c51e8e2b1c6639343a885f516f21d8c6458ac11d763a4443a8ae71a4e27dc250888d0e0638fc38589710fca30dc723860b15ca32844c388b71702120474580d11d3a287c3b58787148617dc5278c0b1eee1f945748ac114de255c45886a70c7a1dc43aa86bc98a32bcc786854b12e22b9465088b70c5e1c0c385860b12862e047458e9d0ed61e1c3b68a4313921df45738d27111a12040688a1f1e2a3cbc44e88951eee1c9c01b84f31e42151c79484651e7a2f7c1c44c0b98222b047a488dd0a96302c5ebc77d1e422f5a627caf3078a23a429a4c4d9852365216cc38f05b1312e5738d27111a12024eac9d5068531265218a1f0bee20e2623c9c10d8d31165978c3f0969310e2c382dc9883241c44f4c3f84f61b825eac28317a903fe1d380ff067130f6474841085fb32dc65a82fd025130ee27987230a8e1924232855307111bce7488bd9141e1bca61cc3af17cd2656537879b13292ce65798f0d0a962f62208c41115e510360d4898f081910462088b39081530de480892511f930d62eb8c3386b21d2a618c17d16850e4608f8338863f121c2788391046a0c7a58ec17d163930be08981df00e1175e2eb8a4a973f2e7c35e4c2d8eb625745cfcb9f0a9130ae57a8abd174d273e55e89ce8e371c6c574467395ea0c543394c298c6e35da613c7ff099629bc5794b8b800a19d2265c7ff035e05342cd41c995ca2bac11f809b15d22eec01781bd039206ac4c784cb04261b7c09a80e517153096572823f131a23cc0de83b31775033e5728aeb047e026c571895f019e2eec0e484ca9847306c5724bbb97762b925d6c7af175930866c58d8d183f089c5c5458982fa162260ec1bb04212e863e281fb02451ed6560897115ca1f945738ae910ea253c53786a7174226042de88f30cf60ecc4c681bd0f69306e04d823f0f69306671f8e46982f019c06c4c159486272444e4c138fca2fb2608cac10fca2fb2607caef09122fcc15180410fca2c7c5cf838f0eea1ea459b80e3120e207c16682e9144630363d9835898171f945608ae9129e29bc40b8ba10d4e16f4502898111e6186c36b893110b91d263ba8748979707745e543bf80b60efa604c5bb0dd61af2206c2370cf5101e2068b67080d25ae7298e55158a25aa4a1ce2b12862bba603cae71a4e22342f949f79a262b9c693888d13ed30165c08a13130d300e72385ce9803111405d8a1a97fb36845fe46d5874e1b525ffc3930e9e21521a9cea51d4e0d2e1a5835315fd2cd60208b3497fb35d442a4bf5874e2fd25fdcdad08b92fe6383868497ef3cd42258f3692bb1d6c35e435586aa25725fac50708422f9c3d04bf395de01045d5493b8a0e0b0c255893a97e31b844eacad300c7018c4ea4bef9a862df216dc2db059d2fb64fa8bc113e12fae48387c895370edc54d477795ea255c3bb4be9939a1c82510cf0b1d223a743b5876d15e63a143c38e9914863c2c43789c91e6a3cdc44888dd089a27345104be7863a1b524ddc31d1375232e2de88ca8b9f39745c042fd85fa19d216dc2db0d3916ce2e785b284e32eac13882ce85d70b9c175862293ef1bd42b349b580ee029c12747179d0a3a620c2cea51d4e2e241a9834b03091b5604b83388d4f27dc5cf89fa8d3f057432246918d3e26d434887170d4d0fa61f48e9112322734730876516f21db4744877b1d3a1b525f2c5671ad52e8635b8ba106b12f8e2b3870297c33a94753888b12b92f7e3918bdd8c92154a58bcb170e1d2746385860b0e1a2bdc387495d91c2257242ace911b0621f46d6845d128a35fc6ca87571c9636a4730844f16f238cc3b18e4710a91b564e886d497b33a447458bd897b736a4227497586862b4c4ba427d84fa0ce25ecce9d0ed61e1c3b68a430ef627245ebcf2d1e821abe39388d685af0b5c57744fb84fa1aba0bcc4fb02f20d0a5eacad309512c661b282ce85af0b5c58c82d48d371a6c30540c38186025c0814bd3920e03125e8c28506712f3e24c8ae690af218c42b40d19d0e3a6473d8804819f2b9404d823f0a1628cc4c480d1019e038a5e6c4ef11d229ac5e5c23303512f263aa875d131a2c0418c8a6a8d431a8451d4bc7812228ca3c7c05301721e3a5dfc2cb0b1e0cca518c6d90dae08dc5184bbd847a0e622c4c1f916390ed61da8588917b130c25580ad081100de53088bc806300dc0184bbb81361ed25dccae5076624ac08484b5165e049c19d4bb792561f9447d4a6d975e1c42533ca6d14ce2c025d8c2cb0bb317645254a8592c62af454289ec975f1c343874bad90c6288a5d5caef071e0b3a5d4c7b515c92e9e57a8a610cd92e9627e8b868bff2ba453785fe9747362c5918d8c974316845c24b9d95da2af435986ba86630cc43068e910c6a1c825cdce53104239525ccc315071e) (q (ReplayFast.packedGroup 6 0x104579848915ca02ec1d38601037606ac0a389070daa025c13d85f08c032b941d380bb15e612244c48985012e241c0a38797188517c625a8a3285ab260c16e4273828e06aa0e5cae90eb61aea057caed10ea02bc6084149862a08dc3ad85a5131a03644c180e3165e1e6419e814100ca29944834145829a1b5a057c0cf0c022bb45738145167e154c35c8b1f15d22bbc02085f1071e0c5428388750fca2ad431780af06e20db45f982d7091e1a9c1f189570b5e1f2452487c5113e072c351881b089102be3f2862f15ce154c4998ab50d722c7c5778041071e0c542838ae90292255c2d782e90736292404e8339026a0a1451188470ca61ea44c184490f320b540d78381015e241a0a4c7e50c5e2b9c35c8b1f15de01041c78ae914de0c5428389fb091e2fcc34e838105520a8c0a482370b4a2634071805f0eb608dc1c1836d0b4a260c59782dd024e2c420a4c63b0f3620741e8828515a626ec54d87a103f21e94057814914ca05341398a008c770d64174839b0fa6241c04e81f9042118be18a8811070a03041c18bf30f92123c3e289570d4d18060a28aea8beb1e640d5414595d22bb40678aef00820e3c18a850710ea1f9460886b915ce125459f849f028a304435c8b1f0fca2bbc020838f156a30d43ba8959103a1ea44fd8285091e2fcc34e80e307060db406d8b2f0685051657280bb074e05146088ae90b8a1d6c1968c09132a0d620a2c145046e08cc11a85f512b21e6c40e83d113f60ab4142848f17e61a74154816717ea2bfc0bc842a828b0e9c57386b9163e0c542838aef00aa260c30083a7062a141c174839b013a04d416e8799140e05145e9893c8c030d642d7881d13f60a14247869d01c62fc40d445f595d20d642de839b0d7a1bac19645f189422b9a2a9c507062a2b9454b8281074e026c58381f903f61974328893c883f1ae45bb835885d726044bb86a683932bd41ba8c2a819f3684689894906ce2dfc6af8d6d15d22bb45b2887114b22df46b484151b5a1174645873d0e8a0e4c5608ebb1e922bbc715874f128a17c457984890d2a15fc2a98d770c922b9465088b70c5e1c0c5618da9089e38cc2fa8e4d16f21d443b1863b15d22bb42a9898715de01042f88af309121924572809b0d2a15fc2868ac10fca18045748aed16ca2bbc2f88af309123d246af8ebb1582261c64586950aa601043248ae5194236846bb887114b22df468988b70c5e2b0c6d4844f1c5625241b38b7f1ada35a420a8dad08ba251471985f516f21cf43a283930e9e39343a8876305d638fc3f2854b0a1a2c7c5738d27092a223424f8c25128e182c4a1870d1702107c7bb80cf165607241d988f28c032b24479844516560ecc12381211772027c0fc86008c772bd47ba8c2b12c63c8459c8b810c760bac60c463b9cba18ec48c860b10d61c2a379c90f01b9192656089708aa7261c5768ac115d219245748aed0c6e17c45778af309121a542bf854b1c563684689894906ce2dfc6af8d6d16ca21c452c8b7d1ad210546d6845d128a010439e874507261d3c64589870a1a2b043798e3f12e21f947258ae519421d4404d88b70c5e1bfc57d8d9516f236a43b1844f1c66154c5738d27092a223424f85890be61c2c30589430e1a2e043da8f77006e15ec25a88f30d762b241d98121013e16923dacae5047e2b0475d8f49083e071c5dd8c528c932bd46158b2912da1c1c380839b06b211122a9ce2b1b422ba431b8d5f15da2d944388a5916fa35a46458d131582261c2f88af30d2a1bcc4b88ca115ca22dc31786ff1b2a36a42278e3312920d9c39e8b7f1ada1d141c9874f082a36b422e89451c7e392c3a88afb16f21d8c3f28aef0912152c78680411d763a447a48b1f15ce349c24a888d093e30942f9870b0c16250c3868b811d163a743b587870eda290c4e4877d083e3ddc53080371e423cb47a0872709e6151c23283890aa619243918f3d1e523c5450f80d10e1e394c72a8a15158a218c41a85df029a263c5b088cd0811107e7868e911d163a743c38a4313921dac3b68af317b2227420f8f150822287c27880d1179a285438746f389422b9a34ac3e3078a30aa2f8ce2b1b42344c4a4836716fe357c6b68ae915da2d944388a5916fa35a420a8dad08ba251457780410e7a1d141c9874f1916261c5608ebb1d2221d47a48c551c7e25c46088e4b15ca328458f8751013622dc5738d2713ee223411f86ff0be62bec6cb8b791b521d8c2278e330be235dc4a3860b12861c345c08e8b1d3a1dac3c38a430bee1a540688a1f0de621d45768c550fca2b044b88793130e30445738e3f0be22c7c5778ae9008214344ab89fb091e3094067869d03920ecc47946f3949e3ddc46e854b09121ed45eb46959abe2ba438784811ca63954562886303e917c67158da11abe2ba45b2887114b22df46b48875182227dc37f8ac112e2328457288b71a26322c6938ae7111a17cc6cb8da9089e38cc4a483670e7a2dfc6b6874507261d3c20a8dad08ba2514725875115f62de43b187e5163e30dc5378aef00823aec74886370e16182c4a1870d17023a2c74e876b0f0e290c2fb85f115d221d43f28a6f1582255c45889fb0e0218f43aa86bc8be33ddc2f88489184a2284321896b0e1e034450f8a4f181517c675d8e911d163a743c38a431e1627243b585f715d221d46088ae70d72) (ReplayFast.packedGroup 6 0x2bbc031887501be24dc166806310ea2bb449b85db07362ba2166caeb15d217645728a8715ce2cfc11f82cd17312a1e43a8c1094472bb40318684926f1d3c60948dd8a0e138244cc5cf019e2b1438681f51629037e23080de90e72f743918f3d1e7e152c424cf0b0e611e364a88aa68c5f025c08545d191420b7a2c9ce9f1d6512f602683e686ff0a142bc4369813628ca186caeb018a0b0c0cfc1fb097905be08881150226314206fcaed10ea018c0cf8a0f15de1e340208ae902de1adc58f8ae70942125454f8527071e0c343c68aef141e067c031887515da05bc35b8ae70942125454f838f0a4e2ba402080bb01be283c031887515da05bc57384a1153e2bbc1c78b3f15d21d3c3f2836900c62bb4574816f0e9e176c1cd436995d608fc16682d70bb202ec1b8839b0ba2027451981030222016c224887281bf2bcc1e2848916562fcc3f288dd06d2036c06f85a50466243c5b6843506120c1c43983e700e628cc2ec8a8714450c3657285d906b21d3c2d087b115e6288c1e2848916560c1418683090afe2fcc16e889906fe260c5618410859b2bac284874f0e7a08445c9416f95d22bbc3c6804115da21d40318a0f15420e3c55982cd15da2ba45508aef071e01040cf8a0f02de2bb443a8c1082df2bcc2448b2b02de23741c780bb0b4a164a166cae5126e304c57983c509122cac2bf8bf30fca0dfc4f882cd15de2bcc2448bf306fe01043f283c50afe0e3c507862e859b2bac2848b21046e16944c182cd00c20f9c16e884915392b0e1198434953b049c54e4ab389422b9a550c063141e2a7a46ec11100c205ac08a8c4e903b2a84167478d95da237c031474f8d6e1e341ac44bd95d608fc25e46af9e6a280479b4683949e2374796854b1e821e0c35740138026003c341474d83ca207223ac74d08e90e4e1c984748a8f0e4c3a744658a8e119222bc54708ad1d8e5bc876294d32de47454a5996f23a221f5c3eb16fd0d9e1b38b7e88bb36bc22e4a319a8a2df244cc4f1179914de57486a50a6e22645784a1b957a29a22a9c55315d51d2e3a58aec917b30b457644d989b222f250cc32b1461212e127884a92bb257457640c381862b923a4c74915d926566168aec930f254c5c24981960e2baa3efc7df15d525561078a1883ef079440e41f183e207da05ac01f016916261e1818108f2229a057c0af15d90f561ea8588863f149c18f46a192aa1a824bbcb9f15d900c605c80308c3f187c579491f923e2b9a1e5c14d0795053e0a6814e81a303445784947814e2cca4a1c03b0c17044c0ef804d00e10b5616a860a880f101c57948cd96ea2ec2438cae512f22ef457f404f95ca044c0274129996e32d45c5812890db02ec50d8b9e90d708dc35d47b796562bbc182848913060b343cc814b03491ed643682de818b0aa4062473d83f207ec483470b8bb620ca342cac1153d19de0bf817d058519464a3860a8c931edc1ac40c582fe031231dcac10fca27c2302cda117b50c8e19186048c33084403b82188c0b0c841e985888c03053450345d18ba220ca2b3cd950e11113e6268ac28837181422743ed925621221b5c38316310b6e2b386fe85ab357c4a342b792162e0a139c9c91e2a3cb47948f411e7a1c9c61d423b929e2bca0e5c7a30a85012657289851312043416e809700920b0a0ddc3ed07e206b60d68b13035506861b58b7c829329645be40cf9cbe2e02057c77512b9018e5768ac115de033c5768ae910ea0adc57780cf15da2ba443a8507062a02bc5798695091215fc1c7804117e61a743f8816f03422bbc0578af30912033c1c780410d3a0b6c5f982a90fe22ba457686950afe0f1c18a850710ea2c7c5738b3f0376072c2c4881f120e0ba404c81fb06b2023435285c11446212c14287b300c610ac54d81490356263c1f883690a3e10620e5caed15d22bbc0578af309120104067838f05b62bac5f9869d03962ba458f87f100822bcc24486950afe0c5428385c50eb62db420d8a0b15ca0e9c36a8bf104e6241a0e5c6950afe0f1c283887503962b9c58f8aef00820e3c2448237131a2d0c60781df103e15ec16a41cb8eea1af20d0c9f10c762bac0d08ae90c762bac5778af309122fcc3f8838f00820b6c2bf83c70a0e21d40e58ae7167e162440f89070c0207ec32484b283432b9404d80bb074e2a5c4c486e30836068411d816718790ade57a8c2b14c221fc4b6896307c6255c3428af3091215fc15b838f00822fcc34e87f10c322bcc244857f15d22c7c1ac8ae705d216f42bd89071686051c11b8ab30ca1186630c8aef12ae2bcc2448bf30fe20e3c02082db07c615fc1e3887515ce19dc30086ba8c332b9405d83a70c32026c385873d0d45186605d8aef071e2ba4575861906ee311230cc5a501ba1a8c48786188e7b091c48e470b95ca044459785c116051a8e2d2867c8cef1aec40f82371861146e1428a9a856f2bd45748c2b12ae0f8c57984890afe2984342896312da21fc28d85c50eb619dc559867b050e161c1e582b10d32129c32887530c320adc54a4651963e0d64573879710660b7404e86f716461f4c4784649848e19f231dcaef15e612245f987f1071e010434e82db0afe0c542838875180218bc5728c4515ce06ec0e381c5021918be2838775159e2b9c33e860195de122434e82370b4a260c166806114460b744d1857a8377))) (q (q (ReplayFast.packedGroup 6 0x2584572845514c22b9c0c084d5097e135c5b580270f1a2bcc2088409029a051c5778041098a25a404680ab0106050429c4027941e14c43f88027076623ca013ca0f0a621fc44b08ae508be11545738181000e13542648b6b178e02141dc8ae715da08340e98159004e00ec2fd8247131a1af229cc799131908360ed81df0a9e1e620e8ca0f0a621e2c1dd402783a6059457382dd026a027404b820d0586009c0e882470a72153e13d8b4e82af055c2df446b810a0b0a003c00715e1047657687550ee21af2003cae915de1f244a0804115da099c5798a5d04c6047408d800109aa132426b85250a562dac507862d121224043c4846b15ce06046358ae715da29744cd878d12a226bc5758a530a9e001c3aa87bf0fa62b943708c350136059c5978813014e064c16e8aff009a16042fd4c6b8af22a944e08aeb11622a0c2a2885d0eaa1aec1ac85bd0db111ae0208af314ba11ec235462d8a62283c1dd446b95e6255c30f846b04d618b40d389d7046e1aea3e4c4d5002e00545b58aef098a1f22609cc1315e92f0e5e189f281430284039833e98d3029403a833e98cf1cbc5738d271a5e2e4a43ecd69124e361443e4c6592561f943dd884698c708dc35d4bbf8b422efa630c3a318bf0a0c5694c5d95de01044c18132951725d41f38a8b15a1316e57280910dc602940824b4f92ea15e2227c45b0e5e34bc5f78d6b0bca113c57443d985020f645a74c59850225fa62bcf4118ab1c9c3964c53957a0d6435d4c5195ea2afc3364c4f95ce075409b8798989b3cd479b8891188b11344e64c4383be00ec26548618d1a218261ec7d705bd106e2f9841a978f2b940888bc6987735dc32848d795ca328445b86f88e5b1cb446b872b141e115a4c9caf5157619b20f5c3d71325079e69c8d3b15ce07ac0f34657813a195c08140d581de03541094c3595d6055c322467f8cfe2bd24d9c7ff01c626ca2dccaf5157616e2618c773160130b619f83b3108d15ae0ef80510ad530a62448aee984b0f242bc4c1995d2297c36b4bbd9e423c5c79485571e862ef2341cf210d051a1e484868690933c8478b8f291e861cb422b872b0c22062c4248f3e982714242724c0f87ce09e4218456f95d6058c2b74c0b95d21d645c84bb9848e2ee2604c09917052fd61d18315179d28d61c7832114692fc6122843e92a709e417982f08bff16f42ff43ad84820eb240ac95310292fae57a8abf0a312f6657a8a6116c12f5e0b187f683cf079c16e4bd3827a04942144a47948e2bd20e1c2dd0952014417841c195d607ec0e081c309652f3e40f838f070d2f3611f8520977b235c0c586108e4b1f841dc418b9e42152c3924189831606225dcc16503992e7e575823f17052e4e4468bee95b3141c56c4b7d95ca016411f8b7c971f1dc433e43c1822e0f025c5c1590fed289e5608a26970b2b0424288fe944f1f9451349ad8aa226b21d6c50307592e0e575850902c60842496caeb0a1224b25c0c7590d752dfe6b489a917b5127623d849c86f31dd41bc4ad78a162b5a009c507002528be5728111145d220e0ac843b11052df657283af177509ce74880d10f0e287c24d8272831306241614b798eb21aea37fcd5f1ad21bfc5744b618cde2f143364b0995ca04443f64acf95ca02ec572823f01360e9c4c44acb8eb61aea42bcacf15d11ede6ca845c8477123c244823b0d4d1c2e5f582c288c30c9422d8ca1015e322a01cc03915d61184574403980722d841668af309122bba1dac3b5077d0dae1ac86a1059505be1ac8c1082d701041c780da80732f3c0318aed12562b043f28aef00822df443a8aeb15ce2bb45b08bcf00c60b342508495093e00e446f8aef00822b045748af314c2171c4b6896f153e0e3c1b5870b14720d6443587b701b62c240b78b7880732ba446f8aef00821f9457983c500722bbc02087e515820f143ba856512e21ef43d4878b063e0dac1bb81a901b61a7427c816a80732b940b7868500720e3c1b5836d0d3a169406e8a3310ae243c039864115962db25becbf3059e23f63c588fc82d705ac5354b798b1e2b9242acda110a92dde0f1898c96c32bac5748b6109322b9a5bac79914312d9657a8abf165111c6645847096c322b40314b3f80362ce600c801d11112cce730876296330a144234b13962a18dc5744aa995ea0f1428384e493632ba438289b088c3118406f88ad00c526c631b8b1491a31ffc4c78aa888cb0a9c5cc44199ad226c201ccaf3078a2bbc574848911a210640a3837706ba00e4190438988ca0e22588c75b16c52c1e048810a8e13142c25584ec82c307e40b044199046298420c4087862a021a20dc7091852106a16cc04105b12c0e14287bb152d021e1d3808695733abc24d4a35817628d2528ca3d1c9501fe0fd807e926b2ae449a8a508f1b29743c640878a16021a166cbcf05991a7e575850b03f21a7a57dc8350dbd2b3e2e2875b0cf51bfe37f844e8fbb22843ee8237121e18a22e8c6430ba118be57280b70c5d20563cd89aa88fb2bbc153881488af115c23e4ac3931e19ea4ddc50b13752ace55f8a5d0b8d2a9e4d88bda954332dc33a8cb492b325645c7418f831e158254ec1190b492a1e19286f49447398452c48dd862a237249bc32109fd21ce78b8f291e861c9c279845710e611f2166c2cd15822bb22edc041071e0362166ca2315da) (ReplayFast.packedGroup 6 0x14ec1e28ae917d62bc2091c50d157617fc4ab8ae7071a048c55d85ff12ae2b9c572809b005621d45158163005e028c05982dd0f320214072817d163e0b0c4f986a5091e19a406681a482472f0c58f8ae715ca08fc04d802b071a15bc01780a3024604d45598af082472b9c11f809b0ade0b743cc80e515d2281c4d382370e021552059c27b0852054c1a2407b95ca026c017402980520aa4577402980520a8c577405d90ea28ac286851c80570da4572402998d62b9c1b6836107020ddc1c187f115d22bb45608b39005201ec014837707022ce4573836d0056019c161812315de07e4059890f15da2b04574805d0d72138c57984890c262d844c9866f18da0dd4289882b01420b743cc817b044e286202ec1f901662bb45608c6316f22d0c57984e280572bb41bb8381167200ac174838306c22ba40fd805d06ea2fac578407b95ca026c11f81031466016c02c848b15ce026c59c8aed15d21fc4487806700f60b0c09180b3016202b40fc81a709c62bcc3fe896313b231b4286808507ce127c24a82dd0f3215e434b8285044e089410f884704ee05a457f8487081e208c50c41a780f62bb456080cd01962e2c0d781a70f32123c2f3887912ae31b4579448b89462bb457486b9091602f405881f909c61ff457986b3163e1ae45608ae712c627641ba8c6d0a1a2bc45238a61073616f44038707118a211c1098c6911c603ac447859c89170b0c17481fb0915128e5e384a315da2b0456582e903f6298c1ba833318c62b82251c2c3024602cc0fc8a6312c6255c579850d040e15ec6318b8b094612d424787c695c3010c06c4a6395da2fac578488f9282018a3fecbeb15e1122e1ba8beb15e101765768ac10362079435c8c63159603640218bbe80572bb41bb838116722b04574836107060b0c091802b0d72318c56580d900822bba015caed15820d841c1805d07020ddc0fc84e315e602b40598ac115ce0db41b083830fe21acc245896306ea31b4286856515e2242c2ec8aef01ba1224634802a891707e45f58af080bb318c56580d900822bba015c799035900a61bb8381167231ac573836d06c20e0c1c6802915da2b045748ae70fe2243c03382c3024602cc05880ad03f21f1402e896312ae25b43308af30a1a1ff4499802d005621d43af89770d760d644158667013a194c58c833880bb2bb45608ae709c62bcc3fe802d10ea1a9c531848b00ba077c3af8ae1133100a65768ac115d2223c35d86b900520ba40fd837517d62bc2014caed15822ba444786bb17222c7c57381df0586048c05880ad03f2138c4cc8af3005206ac2448aee96732e8457a488f846e1d6c44747fd8036091c3e987fd046e2ce21c6cae5047e0e32636c50d0af531ae1538aee80bf2b9c02681d700be043a4bfc2850f6225fa607c11101020372103c3e7040e14ec13d815b09692f0e31d8aec871b2b9404d838c969f2bbc01f8b4e89c72bd4271895713252ee64ab8b3c97172bb43ac86ba97032bb43598b80969f0be43f540eb83aa00b40754b0796c22bd2417c007079a20ba555c05b0a4129c603e8073042501e6053807904251dfe2828f2d0efd297602382d0833b06740cd80d8936f2bb43ad86ba935f029c03c821c8a73258c29c402d83aa00b40e6499b896a08944bc4969926623ca43ccbc313e91f265dc87899682073a334c04115dd098614082608c5b197c08c86688bff255c5aa45fd94ba31422fdcabf0cd517a613f82608b7f0f8c4b185168b031e8413cc2791531153e2ff8ae88a732aec51587e514c5138e4118a5f09c5147e1d983a711ed145e55584268a0b3c845278f2d177913862878a8909c1135614287bb0679132657281170742042225fc52103aa00b40764275981e0b72131c26304e911ae57982dd04d214d2204c03d0226036a139ce910f0e290c7908f0d13923cb457987830a9609ca188c44f17b509de1d9892b067d07ce3bd827283a3243c33d417185ba0f9c5c540f7847e28ba07ac9b715d1031e572809f0586014c0864007800e2ba2055cae705ba1e6406381d2800f001c23d8aee810b2b9c3cc82dd02b2074a017c163047e0872013c02f05b9001e2358531141e02ac573846b15ca102400384d509922bb42988a0f004e1d6c11b8ae7093204441dd878b15de01042d280d7013e02840af80f501ee29c2013c085013e0eec57684d708d62b944128027097e1324292852b16d61e2c3ac823703022bbc0208af10b4a038c0e8878d062102ae1dd85310f162b9c0c08499141e1af412385fd0d76102426b8ae5000e13542648af112162bbc020878f02e202ac573849903020f6c0af899103a6243c0cd86288157027c161898905d202ac1d9851f04ee07ca235c531141e25c222fc05b108d11563bc85168823141416585b6881314c4507892b0fca23ca188c4b5080a049409c845f08610746579857d04d212d2044c08910b505c6048809708d502a643c8ae4811b2b940888b068107028406b40278a62283c0138aad0775009e507853115e21fc44b08ae5186e117c22a866b15ce060400384d5097e132426b85250a562dac0e88027013e23cc1dc83bb010a2bbc1d98931121202440508041067e18a44b4816706a2029c1198a6b10262bfc0e9831102e202a442e84110bd206b2013ca0f0a621fc44b08ae515ce135c41281d1141e14c45788aed0fe2)) (q (ReplayFast.packedGroup 6 0x2c9c2e745ed8bda2bc2309ce47093b173c24e8e5488c311844fb41f5974607d22f6caef0bda2bb455f85ff09ae1374573847b089d17b65768abf0bda24cc5748bd9148e143c5d383e314c22b9c0c08aa5050a27a44ed89eb0f822aac42345ff8fe20a9c4b045ed95d22bb455f8aef0bda135c26e81bd15cd17b65d3895715e60a7c5768abf15ce20bc5d38bd907c619822f4cf2d0efa315a25fcae702c612641ec8093031212fa2edc50d127913ee05d88f287a70f4c16184ab04ce13ea2e6cae7050201722e3caf3078a10d420741f58c6e07d45758003161e0b722dac5d5119e231a2d4caed15821d222cec9830c961faa20ccae91abe10622bfc2cb0f622c2a2b5c9570ad515b65748a610b8a1b620ccc0f302ee066457f449788f60a7c24b456b94be19b22a6ca25145a217229fc04d021914f623d84c5089d01c60ef804d022600ec29e8070879f0b0c1e78b6e8a3b2b9406382c3096a2b9c0bf823f00a6196a289c509078a27e2015c02b123101d603a88128a23258c51589f085f72bbc423885306660bec52e44e383ca068c251c96314561cd224ec5cf1132218c7294495848e1112245c7e312b111fe0a581db035911562da85cd0ccd113e0c088a6841f088410788b715422b921f5c3eb1a720d9c4a48d13168a34ea210cae703c61b4a1dec50f1529011e57780470779081e088820682472844091441b8eea1ef2203c41b15d10ede14e8a34871b0a745fa4379876e1c2a1b4c8a90fb90d7e1ac8bbe868b16a422743118b520c42164cc5315d90ad656b8af485532bec574429b979a2b9a14ac56b15cd03de07b8ae484772af44b8422d96f22bb210fc37915c9086e5658aec837b0a7c24e41ab88f608ea0d3c7791269069646e8af483370f840fc893e82d30a6c2f44089816e02220a2c2470cad03f615a88588167283c35d407b941e1112015c023003e079a014caed15e22bbc154838106ee0a8c03d87c507c600a458d8af315ea142c635836d0fe22b040a287f100520e0403d8b1b15e62bbc154837705461f146358af115ea0db41c1848f02d231ac24787f100520e0403d8b1b15e62bbc154837705461f141f18ac116aa2bc457a850b15ce0db41c1804103360ba404c86a510b61d3c31d88751456058c05980fd15ca0e34015802f05ba0334072879e83372bbc15482a3070201ec1bb87c50f422bd20b4c7a107c62b045aa82e901321a944dd828502462b9c28580a1026a243c0b48163015611120b4cae5071a00bc16e822701ca0cb411b8130828b27cc3d082e901321d3c5e88122826301043cf412386b2285a07ec4450157091c3ba821080f714346358abb00f62bbc3f8802915ce0e0c055853912c628ac1af8b1f15da259c35c856515ba123c15182a906da0ddc0208ae901fa31ac55d807b0fe22ba44b18aed0f7e159422a8817134e29d427e8af081fb2bcc07e83d517d62bc207ec2c305d20264352885b0822243c57888a311a22a1409a879881572bbc14e807b126631ac55d802915ce0db41b0837707061fc457680ab15e617fc4ab881715d2297c0918ae914be255c0b18abb05d20264352890f01fa1d543ae8af10aca2cf44d389010a8a201c259874d06b21f02091c90702fa051404e809b012604c4573895715762ba43ad817d14be24cc2b28b3d134e241448983e10f4a05344c885df0a9a0ac409141318f7e264c2b289a707c2055409882470fa619943d4875d10060a5416e853f04f62a2c532413195ce05f43d2814d15d21efc52f895702c6313c43a88b9093e12542478a0502d208dc11a819b0ada26442ef89990436243c116805b01ba04c4331416980822ba42ed81a9121e083460c8a771502230c28887370e6617b20a2cae9157605143ad87d30ada15ba0a2cabb0bfe05f45748a5f12ae01040b487750b8e1ea409a85db13061e6448789a7140e1bec0a2416995762ba42ff87bf008205f452f8957102e058c1088813048e1f4c3d4875d0bb6260c4c9890f0aca269c1f087a5029a306439c8af11576240427e853f145a08345a989fa82471de461840fd95d2058c09140ab95da02ac4b6807b15762bbc0148ae701fa0ba404c83590f821d2c2b740ab95de0e0c5738aed157612241b080ab048e2ba422287d3046e1d6c58f8af100821a544c6898318da1e62091c7d30db215bc38e821c81fb0aa448383c9163902ae5778ae700520aa40558099120e0f2458e40ab95de0e0c1bb8ae7005201ec5768abb0912058c1b6856f043a1dd405586a501fa184c57440fd921e01f457485c70e3a1ef409a8b7481570aa448383c9163901ee576838306da2b9c572823f0136040c02d802b071a2bbc14e82a3055200a4635838106ee1fc40918af30a1a01ec05180fd01560e0c1b68ae700560ddc635802915de0a743f882a90546048c579838d15ca08fc286807b0146026c081805b157628ac4b1853918ca0d7c244833f026a2c7c4a382dd0f32052c61a81ab0cfe0b2420340ab82c60f9c05583e318da14ec2bc82dd10ea06f40e3849f050a0894072822715d2211c3d28277058605a4352847f121e184c50c40ab95ce2bcc015807b01460e341f38163091206945738ae5047e026c2b7816300562bcc03d80a3071a2aec58f86ef05860ba41ac897f03e202ac2e3890310460f1438440ab95ca0ce409a8631015610842bf41a59696) (ReplayFast.packedGroup 6 0xd9c005470390821c0a37ec8411ad5116e22d86fc864b116c3974217864a1bf2103c113040d072e10483550395005600a8216897f026425f464b93c624122bfc75115e9035657580d50c95101e3f0857e87a70a841e94345868a101a4b2c965134109161d8824491872ed44c24879857221e2252c8c315d90eb625283ac8bfb17f457a46578eb6195a3f7c38f0fdd273e4b189ce84cb143c132478993ee2bd22f9c17d0be51d5e3ab8aec8bf31e2457645d58baa17e2080c05b048e04042284937926e2b9a004cab7001123b610288ec94832bd4191875093cf0ba42b4442388c21d6435986ba8727368422d872f06ce319c211839317f629044f34a5b95ca328445b85e488cb14c42324a419a4e2b9c5728ca1116e2d22514ca29146b2bb455e846093ef2af45dc44619a4e0fac0d084231b420e4c5fd89f708c2279a514c78915d9285e1d38c1a816b01e405a44018e8a10024fccbfb07251006200839293ef35bc49345478a8e349c1f545478016357c6b687451b42151a262c4c514f527ae192872e93cf35bc6b5841493872af44ab861c937f0f5c22749bb82c6296a4d9caeb1aea18dc42847db95821f6a311c2690c45108e0058d6f0e8907be5728ca1116e108a0f6c775132906160c281ed03de0d4a4d5c2ed02be05f41f085a111c6313a082cae5012231a408246ef949a2f4c34e444d846e1aea0f9ce910f0e290c4e48f2d0f0603440f98711143e3cd479b889110e611345f445f382be1bba07acae90b8a03d2281c5f30a0526a671f8e4712b11d5e3ac8b9c8deb2b9411f87568bc73cbc37a455f8bc6157c1df49a18fc626aa3e4cae7048e05943e44503962630ea122c2450a0614b421f499d88fe12d24c9c79908190f3e3898804830f061c1e74991862a2b3a360c0db0263052c3cf410f846e05343608130802f2bac04d823f186a005c25a810f05b926164f3851892ff2a8c57347898d662af4116460595ce12840b18605047e01643c44667928211f2282ca4f1e423cb42828a0f1091194658a8651158e199a4b0cae9131e2682417c755105d1cce39988468bf3170c38c88cf0bf1256660285ce8e1b2b940488c691465153e5738a6b0302074a276c54f0b5d1396272800707ae13b2067c5cf019e2c9c386493f872e08d4520460595ce0164250860484ff09fc54c493d854e2bba237c2a70a6211ba49bc1810046007c00d8499010924d657a8beb178a2d92490c15b087610aa489ccb7196a0462482c9e711e9240e57283a7021123e657283a718022f1a476c22312411f561f184dd0fa9238e43a849917d9237606282c291531e240e6488f84d20b722f4c9c90bd1209e3f28ada8b472bac28485a2821f01340874243848610fa365c18116b611e44ab8af28b93255c2f3440190fa2fea144c2890b910ff61fe8401175507565748a6f03a9139e0148b9889cb139c5b584e483cb07940d186ca8eaf2b94454845f175112f65728439087612d41d3810d130a12f23a8c7c309fd1bd65798f0d0a9622543c088ec88670ecc4998ba8842f126452282810865005e575809300ee085a008c01700222bd41ef84ac83ab209c57441498ea21d5c5938e4a80bf017c64f8325029227dc0ea427d9abe21f20fec2c3095609f202fc05f15d22bb457381a1030607544fb845b1186322a05ec45b0de9017e5748aef00be238c1928ca115da199202fc9031732238c22d80bb120623e45758da117b6322c576875b1abe07e405e84d311ba0dc41238ae70342058c6b4888f061a07f45878ba304c6017c16e490391c623e45758aed064a32840fc81fb15de241c33248f991c6116c645832519422bb43ba899491c705244fb81d490f7141c18a887a81a7034c08648dd941e1af2463c5270a5a2bfa462c2a505561062461cac1043522a602c83a91751229e18a8a9687df0fbc1fa81ac91332b9c2b0820d02220244087460595ce058c4ce40bd817a18140d08aed03aa27dc1928ca1193e2bbc57386710fe200344838ac112d1223e6bb8d5f1b422dfa302c3df0342106620c860490af049409d834288331f0c20c46ff9b422fea0fec20b03fa35dc6c589a88d1f1a3c57941d58dfe36845ed40ed9eee13747ba402d805a03b40ea459d931e2ba4537885681b7036c09c859c875b14b41d6487995de0e3c53d485b81b6260c4d941d18ebe074406e485981a2196a429caed0eea25da009c4a10025029e30780a690a3360c6cc4631937e270c58040a78c62226203bc077014e0cfa417c7710ea50f961f281bc90571f942b9480383b625d23fec90b0c73171431c47ef8f1623e23eecac115691f1e51587e50d4d1dde18a8af115ea2af43bb46818a1e142c34047c5829a1e7a257c4af15e91c2e334848f0e162bba3d2c05103be076201fc03f03be06a2135c61f04d61a24247879e8e670964428470b96761a82384c93715e91b4e14e8aee8d970d6434146a1891e19a4167468f8d122e5c34746938d261b2a34bc6b70d410846108821900ee1e62004ca8d0ef228a4004456b8ad62bd2341ca2b0c7519fe3f285108ccf2c3c094459195d6058c2c8466595821f944b44663848e1ba2199c7ef0665125e1eb84968a9f2ba43ac854e8cb7290c50f84418bee1a0a202c4050882111c4bc4305860a2bba0e7cc0915d506360e7818d0399195e11b804101b1192e0ad842e8c63))))) (q (q (q (ReplayFast.packedGroup 6 0x1f943c980a50f262bb40fd81f90fca2b9404783b312562b9c01283150956199447988b5028100963868105004a24ea052c7c515d22bb4010801f11e6021c46f88ff15de1e2c25a85a50d761d3c30b89f8810f2b940478087014a240a3e2c8f3017508ae3f28ae5011e26bc10e8a91014601f41158ae90f8a0ecc49582770fda0cec571828514aa07dc577804115da18a411b886b0dbe0cb435c88608f8b2bb45488ae5011e1f9447987e515ca021c46f84fb123a257c06e432b95d229bc196832b0f8a1b5a1e7c3cf0cb5114e1f18453091e179a402c48915dd1ff63818b151c562bbc5d7802b09011aa65878ba3072904fe7528ea7111604fc47088db152d17a60fa8b16823304643fe45479afe2a72266cf0b08831c4c1e78eb5093611cc2f443eb9d6a3abc248849b08810fa67868af3079e1c4c50f8eb51e2a30521a1c47908fd0d0616187a10d520b360e3853a82a728ac63241418766308a00ec3c50af5002e5788c1115ce1ae43f2834102a61a9c334848f15e21f94560800b07a20d6413886db06c21a7409f8127067602741cd8ae88017349c3598d13158227bc645831512e22b9c44681a108e22f9452d8ae519423aec5af8af1059a09ec005878b0775002e79083eb082a22dc7158aef0a8e19a42478e7b15e2002c3a2888d004200745fb8023072a3d24385869d1c7e050452687610af2058c2ac84db078a13345758d751eee3c2c3828da108ba0fa45ff434186862b0457783410f160eec1c7434198222bc41e8835904f62bc44a78ac1104e123c3f28ac10cd209c434e86db027e0d0404e839b15d10d0e283827b068609ec2838c1115ce060c3f28ac1004600743c58ae312be15944ba813515ca15e404b87a100a62bbc44f836086872b9c3f282d70af20f8c353848f15de1f94560804104e21a7409f83428dc31b5406287a087d32c141f441538fca2b041f1894f0b5e141c13d857902a60b5c18a88f307660cec04e883315d10b5e0a9813d02821f945608023003a0d0c4ba895f05ad0d0e56083430dc20db44b88ae480eb028c03a47638d6e27ca36dc7f107660db447943618fe21e2c1b088f48da319dc57346398eb618e219dc33b16be0d022f8cae5074e17c20a1c9130901003e00787c30285188e51f86ba879f0f3c578455b9d0e2ebc715442d88522da421644e589322b52264c4a100b20ea44a944bb8da21f2436d44b19e6a271479b446d88f611ba233ce9101a10e5e2838c5e872b2bf4577432f96660aac3b1403d871e00f2169ca2313420aae5938e46809f2b941d4804e812b2b9404a8059096a02dc2ad41b395de0bcc311419995de0bcc13482d283132e8c24040e18e263ad44028c4880bb01740708aec80bb2bac02e8aec81c303845744173850a07da070c0e10eb205ca070c9dd054e277c23480e113b62fac61b84670a0e12c44b48ae513c22b9c5128a2d08da2d6443a8041043605cc11b875d0f3e053442e86d7121e18a41cb895f17e20e545e4417393ba278435d40e1854e27744ed82a50556277c5168a2515ce2ba45158beb0a0e25a4572846d08ce2d6443a8c3701c208dc3ac87550eba280c533885d008224dc0a680ad131a1b5c255809f097604bc09b890d12be06d40d98bb7113103864ee89e10d7501be09b857b02ca28ec579405d854a0aac4ed805d0f862fac574405d945614344ed89dd054e2b9c2338bd710ea277c4b48ae508da058c0e98173047e00b423482430136017401789af0cd6028c03e8ae917d603844ed8beb013614344ee8ae713be13ec13b831515de01bc18d818907ae14340b1897115c619ac572809b047e027c3c78b2d14d207e4354821d029a1c7436f82370eb22d0c579804114de2abc06b40e1978e0384264832f03321392559c87515ce08fc0b1804d115114fe57281130a7d2aae4cb8b509463091c222445b88b628c469380bc90df08dc4c6848f184d15f673d8af11e4221ba235c57d08d522a64548ae6953b357c5558ae88bab2ba43218a9d0ba92aae57c88410c6e35dc5f147ad893e1eb2551c98d15852a8624488d0952f07d44e847c5846e1f1254ac06517051ece4a08a2b13e20d643d986cc807b00f43f541e783ce2f8a546c88d17dd2a2e4468be2869b1e6461f83478f320d1c1a68a6a950b2bc453786b494bb074c52e83510f312a0604f8a3294d32bac3e18b9e94cb028431447df95d61f0c3ef47e18a0e0a0c61c45a383f2168a0d1c1a30fc22dca531c1410781090e1d88242884b057c2128be70585297657381d30a9e0d1c1a4879894b314c450788f2947b24ac479440f876624ea205c40f169a102a29ac3c50a69286e6bf87b691772b9c5758789117607e441248bb95ce03143c48aeb05d20b0c1908a3d0f122bac52f8509143616f446f88bb073528f61d38c5891772b9c55e8aeb153e031404e88bb173e1cf43e18a3d0b4e0b3251ecaeb05d22b9c11f81630ce21e8454f8c4f071e02ec08889f994e203723a1c06d182d108e5608422842f085c5188d27150d10063a1840093ef1cbc3a88745136627e24f1c72f0ea21d1449389f883a30744574451d8a3a2b9a4d0ce6314b126167318a688ec7398c3b1470f9cc229a2231c4630e1d052651e8148928b28f47264905928a052222ecd9708b921066cb8bda87d70fac6b7400b87d6002a1b3c3671ad91d461b38d6e8e5f) (q (ReplayFast.packedGroup 6 0x72c57741e395de1f940eacaeb15ca2b0402d8c2309ce27820e5c697158228ac1e881cb0c2e1c94108816e83972b041e8811d0fca28ac0d5878d0082141c00881d5144e28ac3f28ac114de0ba42de839b0b6619dc04e87d9081a077c0f1869105be1e8c3d7828b051a072c2a188d311b22424425877711e624c42ba89230d8d07561ac816f0422034a054c17715ca20940ea8aef15e205dc05480d30fca2b041ac81f7106e23ca069c7e515ca2b0402d88f3088a0ecc41f82471822247c5d483d701a5075602d8aef15e205dc5728e2b1cf6322c560888d194222dc19281ef17de165c6d08751082a2fec0548ebb084624142ac87e51e4229bc1748617073616cc5c08e910776027408e88f31a4e23ac6898909076620a4421893108660c446118e551c7e091c71982d31aea178422287a91c8e3a744d885cf0ed6156c5d7878701a21c445218a1f0bee293c3bd8f2d08ba118c1eb89d7140614f40a685f303a9118e7908f49102e21cc2d5872088bb27a44ab8f491eee0382054ce7b15de108c715817715ca36846458325111a07bc5f78751194222dc2cb841517f624142ac8af100b6084444b8b990a0e0c541d38d75154e38cc16980a905ae3d2405d838f0fca18dc79088b7158229bc645863512a6122c3b38f77034a19cc0b783e31e1620b422e8d2716aa357c2ea8e551d0a344c23188eb0dbd0b5e02d8aef15e22b945cc8507062a0e9c05480bb011a0e3c5608a6f0bb609342d78123050a1b8436a857905ae1fd22edcae5074e141c22282471356030c48340a985462b9406280bb05d2185c1cd87a10cee241c04e81550151165e5f28d270df112be4a0894f00822b0453782e907361f5c32987d90bc21ea43d3826a86d7232c1b5428980fa035a0bbc59715de2bc428386650b1e084418a87ab0512016c57886650b2e141c5778211062a1eac57580290f960e3c0208ac114de0ba41cd87d70f422e0404e8653095e226c409856f0bc21ea44ab83fd02ee176c1b9839d18ba120c24687ce8bb70ba418a85070bb601dc0cd8133029a123c0ea42898b5e038e57782111582187402d8aeb00521f2c0b18315071e1f94283804113be060c1ac812300021e6c142883b0d4e123c09c81cf048e1f4c3d4886f01c620f462e41d5851207523d5caef0cca0e3c2c787e500822b04465877508361f6c2d787a90b520d6409187ab050a20ec41a86a7091e06a4071883d025e0caa41ec38306e62754168468d8fca211441e816f03ed192650886488b2f2bc42ec8aef15821f94332858f0d9a1d3c10885af0d1a165c0b289de93c30ecc47947f595ca03143d081d08d27022c3cc465194121a4a0eccc8b017a2f8c32841bd87ae06f20a0c1d902822fb20ecc499030207620e8c50715ca02ec1d38b990e1a0a8c483867702be1fd40aa814d05ba12d40e849df8f8222d44f84211893226ba0e7c507039e08424eec79506b126be1eb846c934302f45f2472d8c221cb428f8f76931735d45f18d270df11b3e3aa87710e2a1b3a3a9c24d0ea51a4e3ac86b30d25257e0e882dc92a72af44ab8a368d9b122c366446d830211b247bcc410f4122d602d8875115111be24c847708dd227e56085e0814f2c540534899808e1d6c4bb4897942e2b9236ecaf512c62af45d342db85b62a7231fcaeb15261b722b5cabd0ad517860c184448a8f35dc2a3455f911a2f9201ecaef053a0be401e445d905a211422e425f84a618fc12f855f0bc120761da86370f6d0ed65f283b48f671adc588415795de12245758b4f05a20b7417a82f702ad148e57280bb0249084657582c30cee057410881d6845308a42914521910609d222ece550a410ed66bb8d7f076a1172280c50107562fc2169ce3305a500ae7158aef1c8e184c2e7802b17c51b362c78bb08a8f2f942a346c983061aea35fc00106b11ac628689ba8cb32bbc0148bf30f9619644f387a68cb31f2c3d382e90b421eca31cc163094222a2290ce3f1805147e55e80368857141c1e284ea883b217c33b42d3928a0b4a1dacd5f17c5092e7158ca1042e2b941698e3312261bf45534119841a1582064ca2b12cd011e3f2804715e22bbc020890b15822dc452a835d06ee2bd43c988971039011e5778af1008e032432c87e5071e242c56088f68193016c12380c9008f2bc402386590fca1b22023c7e515ca14845608af1121618e4123805b0856147c1c1810d0232092c1da83bf0b2a23fc20e883f008e1afc4fa451f95822bc444c442b95e2242c5728ac10a3e10ac3ad8aef0082091c02d889f018a030c3588b21070a0934359898b028a191c1cd813b15e623fc2d7879b106e1b32358cae50d61227e5788ac111311b26560890b11fd0ed612586c9076904663ad81188c8f2bbc2448139059e099c16181470be914865608181048e016c32387750a422baa31cc25304a218e2323c7e515e2242c572851f15de11ec0c08041048e016c2b0893711320a9c32388df18b5226648588f4904f1e2457940d3812e14f2064c0c901a51fb657a850707ae13aa3e2c7750c311b7e74f84408b77060c10d442b963e086a1dac3b5008d056e435879e8283060c2b0413b8b760d62093c43b078a056c284842a824b2b940478111020d03c6574871d0dbd039e28387a10861029607384b501e2029434e8105824a04ec19d40a5965e049c19d402595ca) (ReplayFast.packedGroup 6 0x29c30789851d3a1dac566865b08ce12045d78d7516fa38fa054c7e5158202a461b81b681632b940588b991c5602c410887e5158203840f18b5481c30044572804101620e3c53783690b060a7471f80c51942322c19281ef151a0a8c20c8e331c8e18dc3a8827d0dfe29444468ac10422349c46b8d5f0e7a35d45f18da10c2626140378b15175e3a1c74f8423120a0cbc3b38f49116e016c68980e10e3e255c7bb83eb0c06042c74840e180222b9402080b1071e29bc1b48583084618dc6458325194207bc546875104fa1bfc482829d1c7e0314151841914a238cc1978e47111a2b041088d2711ae357c39e8d7517c6368430989850ece01bc58a8baf1d0e3a7c45b8d130e3e3d2402d810b1d22038430180ed07d503861b68ae501762f1c28387e51582084440b8d131b420a7471f804100de0ddc6938a6f071e0da42c18d5f1e9222dc6508637111a322c748820d0c060fac7bb88b1150629e4070883f01d1042e1b68ae501762f1c56086170e9e176a074c8ff023a13f2070ca6f17da1a9c0c1848f131a263c55889dd055102c67158ae51d76004431b8c8b064a32840f78a8d0ea209f437f88b70fca108c560888d120a02c41f180ed07ae2d547a481a51a26017c6938d751c661c144a2832f1b42357c58a8c4b07f6033c74389851d3e1dac73d80e0816302c4074847b137d03a621180110c6e322c19281ef151a1d4413e86ff120a3aec3f28ac11e9203a40b981a51eee344c02f8d751abe38cc4a2832f07723a4457288b7194222346458d270d36183c06789851d3a1dac566865b08ce368424040b18fca2b04008810b00ba02c40f187d081631f9456083b91a263284645832503de2a34008810b118a38cc0de8e3f1c8e18dc3a8827d0dfe2514572878f054a368444687c3116e357c4c58613130a108c482832f162a01040378baf1d0e3a7c3b58acd1d76290c2fb8d7515823c8474880d308ce27a450f8d2703d60044572805d0302116428387e514de2b0426f88b1150630dc0e589fd049a075412683bf0b2a092453788b114f22a0c572805d0302116428387e50082016c00e899d11e62e54564811d0db618bc414836909fa108429e86c7016207420eac1d50d0e190c45082df0f461e54147868f10c226f408e871a83d7293c4a68f770efd078e35684ec80df29bc729806f057e0da20eac041046e263456486db14ca08320e8c43d1349072e56089d7036e1d543b8854882171f945608173034a35d41dc80e91eee18dc75d8f491582349c08541a58fca2b0402d8203041610cc47941738fca2b043598c11107e23ca085c42319160c9465081ef151a1d4413e86ff120a017c7198945065e344c7488ae5116e22346af869b0c1e033c4c28e9d0ed62b3432d84671b421202074c7e514de2b044ab88b1150630dc40b80a9140a06dc42e87550ee21d4c2ef86d90c862284430879505bd02a64ab87e5158227ec41f8572814b08dc321406f9232007c7298af70582170c38c832a802302a42c6806f01522bc400880e915de1f940ea401195de05cc054806f15e21a5c12b878d129e09443288ac115de0104572825914de016c2c587e514560f443e388170c7606ac1658a05030616f430b839b154602740ed801115ca2bbc1c7886701762ea4052810a802323cc1dd83b308661e2c00881a5014a0f8454041a5834a30dc479893110ba0caa0b9c7e503a903a6577847b15ca010434b825304ae1b3c4a78ac10b161f9451583d1059616f41cd8465186e0eec479832b121220dc49886f10dee26b2037c1d115de02a412982570d9e0964578806f0b1611ec4df83d70fca0844572878f0a0e01740b98ac104220f5c3f28c370a0e11ec0208a6f05d216f429e80d311e60eec1ed815f0be6275c4f4893112120cac0a687f701d221720b9c5af02ca12b4176815f059605cc0f5406f80de0f145b483e31e922bbc2118e2b15ca3684645832503de328454687510152095c69d8253196e2b042cb841517f6241412886511a261b3c7908201040a25ac57887e51a4e0c447198945065e072c3468e3f1c8e173c4c281e3091607dc142883b1cf61a9c1458b6907c6136c0db86e1186d0a2e7bb8a211d760c5437041e38152072c56087e50b16016c1ac82cb12b6238c3e4844483a320945724165958230dc4f68a83036e29e44fe8123050a20dc2bc88fb188e13f2074c9c10d1501be7a48aef084638ac6d08c8b064a07bc6508a8d0ea202a412b8d3b04a632dc5608597082a2fec48282510ca2344c02086cf1e420804102896b04b2000c5788a6f0fca141c2c58d27062238cc4a2832f03961a342d78e3f1c8e01bc2e7848b0f3607dc4c28285107620dc73d85790d4e03a42838ae5186e24041c783150daa0c3c156834f03a103a60db8f7709d206941f98ebb144101be2d78ae50fca2b0402d8359059605bc4ad88e305da1d8c41f816500de21dc3e4809f091e14ec33e82370f3e03a416e88f911fa260a0e5caef084638ac6d08c8b064a07bc6508a8d0ea202a412b8d3b04a632dc5608597082a2fec48282510ca2344c69383111c66251419787e51e921b3c100820512d62bc402d86171d220b5c30d8e7b1d76034c47982d30766210c41f8e9d184638fc3b58d751c8e26c42e78baf0ab6038422e8f770d4e06de31e89ec82ef06dc60e40a982ee078c054817715e2))) (q (ReplayFast.packedGroup 6 0x12f40e281bf10ed080e57283a70176025c06185f1038a105a0f5c79901760e3c0208489131e11fc4ce895e83c702ec1c78489008223444ce86f283a32af44b881d1040607440f181ea84072af40c1867e83d71d642d68abd0d75078e5788aef014e2bcc34a81d1157a016c579848900822b94530887f0af62d040c187e50bc223cc4358ac9048e0ecc219879f0c522eec0488097029a052c4878aeb0cee1b5c16e84b504ce217c38e8c2f060e095403183f1087e221a0eac2470d45074655e897103a21d645c841d1957a075433f8af1014e2bcc2a58ae50fca3c840ea88b71942322c19281ef1726344c37e81d11eea1d4475d8abd1e923c3402d8a610d2a21fc2bd8aef1c5621ac479842300821ffc1d9884310521e646118e3f1caa2e8c5fe8aea83ab322c19281ef17261d4457288b71942344c37e841508e222340e8872f0e8a029c7868af31a4e179440e847515e209347ba8ebb1e92016c5308c51126a2d940e489e51e4215cc1cd854b07660acc1328e2b184636345758d75108620a471f8e5510a907460e8875917210746053805b15e62bbc71584891abe2bc455e8a6103a2273c0e58aea83a3322c19281ef17261d4457288b71942344c37e84150e5e1d14238888d1a4e179440e8475120a0d147198945065e3aec7488abd1e1a2bcc3f28507003a26746d085030c1e033c4c28e9d0ed61db40db8c23047e0ecc27d810c8397308c1d987e511e506de6898abd1e922bac6ba86370a3e312c13941a595ea19bc1ee850f026d05ce71582d2828315ac57a40a78022029a056caf512ae17f2053ca9115e101b646583d1059501ae57586371aea2f946bf85671abe2f8a033c63f028a0ca2008c0ad00d6019c00881fb00da03f41f28aee80db02b4033866516f901ae578801100ce029c0358aef015a07e40fd82a102c901ae0568b7d00cf2bbc57580ad0022050403580fd071e05cc1f2806d00ce195c4294173815a05045788aeb11961a32035caeb00d62bc20a0c0ad15ca050414e8b9882832bac0358af0815b2bc457780a7002202b402d81410cca00a43e587c30cca0594333818100b61f2c1c7858d14561f940d5804107a229bc5138ac1129e11f41688879095e2eb44aa835905be11341778132828302b402d88970281059602d86650f96163451587e503560f440b784af17e505063f28ac100b6308c1d988f2825304e43cc40ad95e22bac03580a715de2bac02d8a2b0fca06ac02083d1144e29bc4a7821103ca1a0c0b7836b030616f41cd861715ca2a8c04e80bb03b621ea035c0a71456253c008805b0cca2b0451387e501d22bbc1e88ae50356010447983b3106e24944988129024605bc5188c6303021e3c50180ad028201ac5d44141948a14f2094c5bd07360cac37b86f10e2a26b2085cb0f158e04a437c40ed957a1722070cd27191602f46258be3143a083c4e840d39282010455e895714a6188c22684450f7e179c135875d0ef227fc46485c30c9a169a058cc8b0b9e12747298e5517c60c1443182fd0df1029e5788aef0022029c57580b103f207ec5a3804114de016c2c6858f0cca084401487cb0f421f0c19080d31782255c2d784eb0b7a0e6c22a83fd06f20a0442f8941150a1f3440689b881a70004332858d0fca058c0208a6f1582277c1ac839b08aa194c1bc83c710be1ea44a088c904d502c6575816315ca08fc45a81f903f6016c3f28aeb15ca08fc0b18ac10282076c0ef80b1018a148c1908029061a1e8413182dc81632b043f28c23076623ca018c17f0061029e06980a70b1e232c2d740a781a60f8c0538ac10022016c57280b10176095c128858b0ca216bc18a8b990a0e0e9c174839b0c2e0a8c4838bc70cee0514056820d0f52281a069c0a70152029c5728b990022029c10887e515822d5402f8e2b1c660a7471f8e470c6e322c192888d1a4e34bc5f7875104fa1bfc4a28ae51b42344c45b8ca11abe1cf46ba869b135226142118149065e02c45628baf1d0e3a7c3b5871f04a6095c3678f4901a61f94560881701d229bc4588a8314f213f45c340d39eee034c31a83eb1cf61832069cf770d362ebc7438e9f0e3e3ad47488467093617dc41c8e7b092502a62c68211062a141c2d487ab0d6e1b32053c665002218dc6458325194207bc546875104fa1bfc21180b104a2095c328805f029238ac7198945065e344c6938ac515ca22dc020888d00b6029c0de847b03020f5c71f844f0536391c6af8d750b9e1a6c4c28da1175e3a1c74f876b015227a406940a980b6060414d8d75037a38fc6af8ebb04a2095c3288d131a4e2b1431b888d0e3e3ad452185f700b6060414d8d75037a38fc49b83d708f6357c75d825104ae19446898d27158a081431b8f21111a141c02e89cd1d5e287c5278f2d0f0603847bb88491cf60cc2053cebb002218dc645832503de2a343a8827d0dfe108c058825104ae194402f81491c5638cc4a2832f1a262b141048ac11e9202a44ab8f77153e357c05340a9802202c412982570d9e322c19281ef151a1d4413e86ff08460944328805f029238ac7198945065e344c562820901523ddc7a48ebb0fca18dc5608d5f014e28f2074cac10eba281434340a795ca22dc6458ca1180e349c4468da1014d038612982570d9e09643f28a6f116205942de839b0dee0caa053ce9115ca22dc6508c8b162a) (q (ReplayFast.packedGroup 6 0x328445b8c8b064a07bc5468d130dfa2a9c7158e331c8e173c748875113662fec52889851d3a1e1c514814916661d944468a6112ae2b447908aeb0c6e35d47a487e50f262d2c69389b1175e034424d85f704b22b9405d83a7178e06fc34a801d0495096678589c91e5a1e0c7a0872709e60e245ee87231e7a3ca478a84911abe180a12bc75715e62984572807b01760e9c5e3838f157a02cc0c18317012e07545308ae501760e9c5e3887f0d2a06fc09a8209838e08220eacae50a7e044c0ea424b809a0822107ca6100f62af41078aeb157a29844ab8a53150629e43f280e9102e082a107c75715e62b9405d83a7178e02cc18b81fd0a1e141c5944209882e0b720fec0c503d609ec21c86d51849008e1d3802310ae09ec01c89750dc210c20dbc01d03d501ee0db807b15d62bc455e8a6114a62a0c53c87e5102e03a410541b79d763a4473d8c8b064a07bc6508a8d0ea226cc6d08bfb14522b9445b8d2711ae157c55381490ab238fc0b98e9d0ed23c343b68af11aea1d5c7158d131c6622343828d5f0c2606da071c755171d01ee5788e7b19160c940f78ca1151a1d444d98da117f63aec5148ae5116e38fc6ba8aeb1d22255c7868e2b0eae24145828d131a4e1564125888d062226c46af8e9d1c6626a41074047957a01ec023875b0d7901ee071853900f62bba0e6c09d03f906365758093136a07f40fd881280f72bc403d8abd039a113435c86b7046e1b2410480e3031a258c02d8ba704c60d6455e8a2b0b42261c0d5865915e508563f28510839b038c55e867f15e21adc55e80e317b208240e68af3014e149c296807b031a258c53083150d02060c020838f0b1a0854014822d835207845e5813318ba024c488836f067d08565158a6112c6123c0d588ef0ff630f42d041cd81c6063424482090d6e2af435c80e317b2060c02d8658831b2bac28f8af081c72af407186b30459038e02d8abd039a2bcc4ab80e3089a179c24786690f3e08540c688750c7506360b186630319085603d8abd0e922baa071c0e315e1074600d820105f9038e55e81cd15e6255c053820900f62e9c26b825903a2098c07141d195de322c6898d27017a1ae410481cd15e6029c4ab8da108b6223412c8547064a1d445f2841517f62bac0e88e3f14a201ec55e8ba709ae209464f8a35029235dc268818314be2b447858f491d22095c525825f196e0b5471a89a91cf60cbc72389851d3a1da47158e91064a344c22d8751111a349c05e8be5082a2fec2a382d31d3a38cc2c68825193e2bac0b18d770a4e14b418a8f211496292404e825f11d62e0c10a8cb704721c1416a86131d0a1e1c74c84730ef609941a98be1090600fa132ce911d5e126c4e48f2d1e821c9c279838917ba1c8c79e8f291e2a12443888371175e01dc57b425783061adc12b835884c7292c32987a884b3073457980a7157a1adc4ab8ba709a2297c0c18ad100f6175c1ac8aef04ae16342d082370f2a174212bcaf30f36255c020826b04ae00fc2478c4284af16342d08b5706fe1d320e6c1cd15e10956577838f008200a4360422382c620c42bd8a73124215e424f806307de077c0ee879912362b7a0e6ca61041201ec02d8abd0d2a21fc2bd81cd089a088c03d8abd00b608240e6844d14c221fc34a857b0836094c577422395d61f040b188b504462bbc17483c70da2094e1e3824c839b298443f86950af62af40c1825115d600a40b1883112661f9447f8aef0f160f1c0208489049a09c423f8bcb046e08d43e98999039a077c3cc849f1236206c049837306fa1b8a128c18314c221fc34a857b157a1dd446587a906b20004577824d871e01042448b43103e216a124c1df052a00fc031848f1282309a111c58f06ea18ea104c07b157a25c20e8c50d0cc226ec268882683970f1c46e40b3878e0314244867705860f240f581470b0d00de55e803715d6072a03dc07b008e1d6c2aa407b95ca01ec55e81d115e2258c01b851909ae209203dc07b0eb21acc059804716c502ce03d81d10eb21acc059407b841201ea110caf30912102c3cb83e68413011c3ad855480f72bc4104807b15e62b944ab8abd134e2cf426b882514f22a0c3f280e9102e082e08e8ba4820706b44b08a010c3d01ee578807b15ca298443f86950af6016c0df83a7017602340f58aee80f72af43f2807b076623ca03dcae50fca3aec530887f0d2a32844f58d13042e1d4445b8c8b0dfa1054104872f0e8a223402d8abd1d22308c5758d750c6e35fc3db84750416060c0be8da1154e05240818b2d09f601ec04f8e2b0c66217c6938e33012210ec4d8883f1086357c4a2832f072a2fb471f89a90ab63c343878e9f041d082e57287e514c221fc02d8abd04160244088808d175218bc05c824711ea1ea4577890d1686122402081210585082e02d8a6110fe1a542bd87990ac2091c1058aee841f1da43b681b68207298443f869515ca023444f82470a7e040c1f380970839082e3cc8abd091201044c686bc841307443ad80470aa908166c688ed1b15080601180210729078e100820512d5006e110822312d5006600c801b072907460e8805b112e2bac0f1851f15e1078e3ab805b03a2029c57981e3037e2bc20f1caf103a22b9405d805b074e02340538af314c221fc34a857b0f32078c57741bf95ca02ec530869510fe15ec101867710be) (ReplayFast.packedGroup 6 0xf1c57740b386b21f042b787c300970f1c577403b810e06dc006895712de01ec57886950cca298455e803b05ca05fc1ba8a4b04ba012c523816718da094c577403b810e06dc00689571e1a25b44b7807b0a1a058c5788695106231b43328047157a00ec52381c51eea01ec578869518da344c4a48c8b08b61d440db89271aee02cc64f80870cca152c4468e7b1e4238fc7a48e91062e0c4c33b8d5f1b4235a44f18bfb1a4e35fc05e81d9153a00a41ae8be31c6a0524528817315de38ac19786131d3a01042448e850ed2191c58681890881071619c88070502071417485a106be0d64021844d0f8215bc3a1890d0ac907163328abd0cee1f94499884715de27641124167846e1ea436c82870cf61de415883cb077a129c34c400d80f614340b18af10d2a20c4636866514c22af45d38315063e00341d2839d02ce05fc01a822303d60c9c525825d03ba2a8457741678cca06fc18f831507aa058c3e182c30ade0ba411c81eb086a071429d400d95e2199455e8ba7062a01ec1ea8a6114a614340b18695106231b4403803b001a05fc01a804b00f211340b341dd8f320774535843511d208a20dfc3c715dd01e61ac81f115de0e3c2448907059d012e0bf83150dc62bc434a8c6d0a1a058c525825d02ce08dc36c87d30aee01e416e820d009615820b3c25315dd00ee1ea83150a1a0ce4140881f0dc60c7c5788a6112761f0c2b786a5102608e4120890f03260d2c35a8aff037e295c4a08167183e00ec59541b7810e06dc57841eb957a07f4332831f18da1434111828503d6168457786b7044907ae2868163106207ac3128437040d0896226824c840f29ac40741fd850217ac00085cd0e6907ae55e887500c627c40f88358837f14dc11b8aef091209520dbc1fd0cc902ce5788087016601ea090c09b0a1a29a414088a681cf14340b1883118da12d44cd849f082d02ce33280bb013608fc530850d02c62af43f2893300521a5457788e70ce231b41e3804103fa2094534881b0f2607ac05986c9046e1d0a05cc0cd01961e7c0d784530599021e03d8ae5013608fc578869518da021c47880b90eb617ec2b680bb044e17c205cc0871aee344c650821715ca01ec11f8d5f1ad235fc45b882512921d444938af10d2a31b43f2809b111a39ec2868e3f157a3d247488c8b08e21c0c1da8da1072621040a4855902e63a743b480e7017602e457184fb1d762bbc71583b3086601042448e33009a04843098c210f863a143c380e11eea0f3a073cae5047e026c47888250a1a058c34a883118da039c0df89030be226741038225090e127c4bc408795e2298403d8abd010e1d6c13285550e02294a043c07b047a0f543f28ae501362af404380b704a1021e03d823d0d2a31b4572823f14c2143412b81bf010e06dc577425795ca026c07342518172103c27d40e78fca2b9455e88f304a208dc5ca8aef0f161694020848901cd094657783b30d7612245198183133908f65308abd17f21464594839b12da1c041ac844482630f5425540e7826212d203dc75715d601ec28f8af080f7039c03d8aeb047a2bc4128896d04c509465788a6110fe0a4455e83a305061d6c12c8ad3067202742e5825115e2298443f890b0b8a0a34250875b0d2a105c13a80030c810946579879b059108f607385fb15e1039e57580e70a3e2bc207dc3c50c4d039e578825715e62bac13e877700f60e8c4ab8283008e09cc12b8af315d609f43bb807b01fa2af44ab8a5f15a205e4073825101f505e64ab8abd0a31039e14186d5017601641d184a1002609143d080e7055e145c0bc897505e214fc17f8301047a231c1c5427d84ae2bcc11d8ae515e201ec1d78abd12ae1f9440b8a5f15a20a0c2508aeb0f2603a45298aef002630e45418c37006221742a287a109561dc42a0427395ca1dd455e8a0d013a202c19c425795d62af4578827d053609f403d8af104e62bac55e82570bae0a3c145425780f602ec02c83a3011a095a14dcae50bae2e9c55e828f92da30ca145cabd174d095e530828309422af428c869510fe06fc2df825704e909f603d8af104e60e8c14184a1062a0f142838ad90c4e25d401e427394c2128455e86650fca2b9434a887f00b20ebc1ab857b082e057c25a862f15de00c4244804105420b0c133827084bf00c41e9407b95d601ec28f8af080f72bac03d825f04cb25b457882638eb6265416485cb0dd615b212fcaf100f62bac55e8a6114a625743ad86ed0ad9082601c808480f72bc403d8aeb0fb6082212cc3150cd9094655e841a841301ec575825115d62af403d820915e6255c35b85d70b42205c08c4251957a1dd4222420f96a6132a08ccabd14c2255c5298a8314f203a410540fb95de19941d38abd14c22bcc4ab8a5315a22bac3bb820f0bae046407f828515a603ea08cc0410cca0e3c05d8777157a11340768055091e008c43440ff8d6e107a07dc3a7050a201c07f86e101f60462104c07b0cca2bac0fecabd04a21d22050c0bb074e0e3c0fe81110142037203dc07b15dd06fe57280bb074e2f1c530887f0d2a06fc2bd804d0411095e57280bb157a2cfc29f8237048e1af2125ce351c8e2562107c95717d501ee578820f04ae083c5308da115d62af44ab8a53030629e454180e301da28144ff85ab17362b9403d80bb074e2f1c55e838f1386060c0ea8bf71c7e)))) (q (q (ReplayFast.packedGroup 6 0xfc4b18a610d0200dc023809d00960852021caf30085012e5258c0d01fd011e5778041071e0e8c4b1833905c60b4424787c680872bbc020838f01fa0e8c61487eb17e606cc17382e304ce2b4c0e18a9b02fa11fa01bc07b001a2df4332829d15dd0086578800d00f61ac457981630942143414184290cc22af45be8665074603f4010841301321e840bc4021862a1e4a006c00d0a722af401085bb006d00fe18a8bd8806f1f940068963157a2bc45308a5314ea29fc03d8681004217ec2e2875b008e144456e86dd091e27bc35e803715e619a44c38aa30276076c56787bf0caa248c28a8917052e167a01bc07b157a008400686dd0bf627bc56e848f1456259c4b18a6114a629d434085c50a3e1d6c23f8043159e0bbc3df86d9050e03d4591873b05d60f2c2b8873e8043003455e8021030619fa012c4d5185900863f2800d12c62af40108af314be2bc45298a7514fe2bbc020807b0a1a28ac0238add0dba205c0d58a05130e128c2de8aa303b600944c887bf160224a428a82970526167a012cabd001a28ac36e802115e6261c2518833013a2bbc0208a5f035616f455182e915ba28144b1881714a629d428f807b0a1a199441580370aea2b2457283b300a606d40dc87550d3e12ac1618645004a0e4401a402195e2003455e8021030619fa010c03f00f62af4006896314c21a04614804b0042024c03a87f10fd22fcc5778267049a113435b8bd900bd01d603d804b0126003455e803f12c629843408a2b12ce138c36e805e80c72b9405d85f080bf0f540108a61157a147c6148aef0cb200a41c7804117e62504133824d103e08dc40c87d3042606d455085bd0821012e55e8c2908fe00fc53080430fe21f8c5f98aef04d201044448799089a2a842de83588087003455e807b185228ac4b384e30dba009e577865900520e3c02087eb0272009a01fc07b157a00344b18a610d0230a4332867f0fca2fac572818307aa23cc01b823f0136014c23f83b315de12ac4c483390082027c08d811f04e100ce4ec89e5108d003600686b3157a1d6435d400d80f60034579803315e217ec3ad8abd14c2255c5298789164a058c2a986fb0ad900d60948ac280672bc401a800d15e601ec3c48033013a026c04c809300862bc4577807b0cca2bcc3c48abd0f7e255c52586b70b42205c07f828506b21e6c0008183062a2984529804700820e3c01f82370eba1d04135876f0cbd00fe3e986bd0ef200fc40884d107c213040148bcf127e23042b283a509fa0c6414c8a6b0d121b14247898e808719945798aef071e03b4334848f157a11344ab8a610a1a00a43508133128205fc33b826b0f42217c0698003089500ce03d80350cca00345798789008600cc0768669157a1134247879f15de0e3c4ab87c10b4615bc47880290faa03943508139029e0544137826d0b9a18ea01fcaf30a1a058c4bf8c4f0af227ec031848f027a1e640814033801a2bcc35b804b0b422bc407f828506b21e6c0008043006a1994577807b0a1a2bcc3c48315067a060c55e8033071e010403d850d15e61e244538183062a2af4530895714a6058c02382370e8221bc135803f03be204426e898302ee2aaa019c7d30b4615bc4788029103e1f543e185790066251a025caf1006a010c00687e500f62bcc55e87bf149609743eb818312ae29842868163008e01e455e8af312ae205c0c1866515de22ec1c7807b0f121efc525825d0fae0ba418a82370eba012c40884d107c21374260802911ee16942b7893f1266317446081010cf2123c24187cf13f60c64432404b8e8208dc1c7804103062bcc3c4831512ae298403d850d02c6011c55e803f050a0a0413d805f0306123c4e58aa3108e1e641d9804a80bf22e4217807500bd01e63e986bd0ade23c43bc86550faa1b6414387f30e722c8c2e9802d124622e203ac98301821f0c3ef80750511017e5798a010f321804345404b98d2020a01fc23715e614340b1833912fe15e421383b313f6018c22887f3091e043c4a0825b007e2d5c3624043806a010c578800d15e600d42eb86b70b422af44ab88170231010e55e8775088900d657288b71a2611c46458af1001a2bcc3c480351a26252422d875119421bf420a807b15ca026c11f872f0e8a00345798f0b111a39ec57881631e4238fc55e8f491d2235dc2a9856f076a3aec26b805f1abe11d47158da1029205cc5f18d271c660b542ac8e9d0c261da43b681f3175e1aa4240403b8fca30da01acabd14c22bcc4ab8a53150629e43f280e9102e082a006c087001a2c94578400d95e2021c03d800d013a0264049807b0a1a058c55e8695149631b43cc803512de25b41af8359008611343ff867710ee217c402806307ea1e7a01ac6950cca01ec2868abd174e0f5418a831f037e0b0c33b803504461ffc1428079089900360db8af1010e1994530807b157a1a54636800d12de255c01d804b05ca05fc01a837514960974059839d16ba0e942868163106231b418f8223064e07745508aee8167291c0b3825315dd012e01d8087036e00344b6896f0cca2af40258abd15e202cc52380870cca06dc006895712de29841748a4b04ba059c0c483c715dd012e1af8359008611343e0856f009619940c4835b0e850626161867716862bba059c0870cca06dc006896d00f62af405980870cca01ec1ea82e90586) (q (ReplayFast.packedGroup 6 0x60c126847f04460b4411b82850fa6213c40d85c080eb21ac3e0825302fe19dc3e181c1039d01b6560877508361ea4126406180862b943324043801a2bd41e2800b02c612241ea850b047e026c0218315078e072c062830d0cba07ec37382b5043a243c411871d0dae1b640a682370eb605ac3cf80ca808719940058163001a2bd4021898107aa142c00e823f00c22bc40fd83c50a16147413380df10ed010e33287e515e22dc473d8af11b42344c4a4800d00162bd4285801d00c2283c6af83671942085c43e8bfb080235a475d854b111a38fc7bb8f491d22322c23888b705b605240b985591d3a01b40718d270a06092c021406d9d2239ec68989491abe0d9c10b887d17f610040a485590ed201045788489111a00347bb8f490306349c281824b1d0a1e1c74c865b1d5e000e445800280c3003457a83c5001601841e380c514810186006800b013608fc57a83c502c6142c00e848907aa1994030842b09fe07ec03a800d15ea0f1427f81fb085613c4285801d07aa07fc0bd806c80eb084c278823f078a142c00e83d500da039c0938281018d01b611f81630912010425a80c710be3164133887707e60fc41d083b102da08cc3cf406186360c7433b899d018d002e0058759172100fe44e8a0f11a9008e34b894f03ca01b2005caef0fca002a00ccd7515d638fc12589131361002e0118a2b03562bac00c81ed007e2bc42e2875b001a2bd456085bb1216010445e824700162bcc57283a715e22bac436838f178e14fc18f847f05ba09a401c82450a6a208c5b384ef0d5610345b6834f14c629aa00cc01915dd017e151802080071e640014047830a000a00cc0411b422bc401f802314562bac56087e5019206ac693800b15e600640d3874910a624cc465841b0d7208dc3ae85ef059615a459a85650b6e053445188a50dad00667488e7b1a262524645845b0ea226cc5fd89f7111a02f45f28aa7029215640b98e9d0ed22bac011803f008228ac3f281ab00163c3471f86371aea2bcc6af8be3162a092c3c38473158200347bb8f4915ca328445b80191c55000e7528ea711b611fc4c7898d1712000c15440199cf62bc471f8e9102860344388849b1392227478a849109263a94753801903c60d52005caf11456003457a894f18220f4453781e503060dac0b78ae50b7a0e6c1d380bb081a02745e38799020a002a01fc03f0eb22e4201fcaeb0046349c6d08d13129222343f28ebb1aea00347bb8e9115e239ec3328ae51942085c3a889f713662fec5438be5154e05240b985591d3a1da45b88c8b116e26c471a89a90f0e290c2fb8aef0fca2b045b8866519422b946d08ebb0c6e3d2401d8d27111a344c71f8c8b116e26c46af824b1d0a00fc1f4403b8fca28ac0d58ac1129e0f44074881702de00ec2de88f31262010442e832a8047008c01bc7591721008e5778aeb008e003457a80370eb62b04436850700c2011c01b875b15d621b40068af515e2017c50780af15ca0e9c5e38a6f062a141c2dd895d1216091c29f88ab00460822030caf3003a12240578ae5074e2f1c2dd895d08fe091c29f82dc80bf01043ad8aeb10da003457a83150a0e214c4bb8ae5048e0e9c5cc853f178e2b042dd80230f3202142ce82c70071011e5608aef006e2bac0238c01001a2bd418a8507071e010402f8af3003a0f1424483c700ea1dd422686a31306094c3cf867702961d0c16e8673155204b4030812b0a5a0fc41ff88e903d200e45784075878e12241c78c0111f2075416e847f082e19dc0e3820280bf011c03a8af114de39ec0208423006e0e3c0238d131292322c22d8751136600344468aeb1eee3a4445b8da117f6357c1b48d69154e05240b985591d3a1da47488e7b1292116c3a889b31b422fec6b48aa702e63a7457580e315e218dc6ba8e3f1e9230440748749145a289469385ab1942017c4d8871104961c5c1f5407595ca1d24575405597ee1abc052805480bf38fc3fe404795de060c0068af5006e0c542838aeb00be1ae45788041006e0e3c6938183001a2bd418a850715d629bc0238f0b00ea1dd446587a906b216bc07f80a90f36083c1428079062a141c1d386e115a6083203cca0d013a22fc19c83a506da0dcc62e8983091a0d1a03acaf114de010401b838f1cf6344c4a48c8b08b61d444d98d7515d618dc3978747111a02f45f28d7f0f6e11d40068e3f1eee3d247488ae5194222dc6d08af9136205240b9824b0ab23a7474287691d223a6473d8af11e4238fc6af83690ffa11043888f351e6e31141f5405f95e600741e28489008e094c23f8823046e10ac436885306e21c3457285f10442025c0a381ca80971abc2204047862a141c00e80a104a62b9411b8852808715f402180e91e19010e7488e9d0ed239ec5788ac11d763d242be8e850f0e3c3474c865b18223abc5168a250b5500fe71580e0806f344c4a481a10ea226cc6938ac11aea2bac31b872f0e8e22340068f771e923a445788e7b0cca2b94650866b150e322c5f28a5b116e1c143db856708ea05240b985591d3a1da40d0888d1a26349c3328ca1150e2f94560866b1916296c57288b70e0a159c75d8e3f1d2236845778e2b162a092c6af878701c22162010c0410912099c5d5400d95e2008429c807b001a00845be8665006e2af401f896314c21a04021802100f600345be8665157a) (ReplayFast.packedGroup 6 0xd8c47287ea804700ec0068af5005e002c560803b119616a4508806d0d6e214c11b80750836003457a801d0a1600c401d8665007607b44658ac10b520d640008853046e106c005806100462bca018c6b109420a0c0b18af3052a10b4401803080db0ecc1d188f28077002c5be801d95e200ec332806d0016003457a803b15d6232c00e80130b520d64000838d15dd007600e86650075007601d8aeb0eea2b040068af500161ea43de801d15e6141c1d183151166149c2968533072e0d1c03a86b715e200c64658a6f059616bc3cd820f00822bba00ece2b15de2bac01d877515821ef4005800d15ea01b428383c51106007425080fb0a963c8431b8d751a2625244468f771e923a443d4803108462cfc4448b351cf6327c6af8b8907f2085c1b3887d1ad23c346938d7f150e1edc5f189050ace156416987651d3a3acc239877b18aa3d0479689c914863aec18a8c6080db2b0403640858f0e01e474e407b9d221da474e8e7b05a501e638782ab130901b6578803b15d601b40118af280eb1ae43a5406d80762bac0f68775001616a444f87a915e2232c1ac80010cca018657780410912093414e838f027100ee560803a807f0be44a1403b95e22bbc575803b00861d6c030800b001a2bd457283af00b221b4036808d007e2bca01dcaf11a26328410b8da1111a11c45f28aa700c2322c57288b70076003457a800b00c22b9402c83af0176023401f8af315de01b65728059075e02ec046829d00821224036818308fe12a4305888f05b101b6244804115ca0ebc02c886b092a1e7c061814704bd00fe5158a6f0da62bbc1c780410fca30441e881ab03060d6409c85bd132500ee6898949042e1d444d98da117f627dc0a4800b14262bac31b8d75111a00347bb8d27136238d44a28b33007e00ec577403f95e63c3475d8a13111a344c7a48e911abe0fec2e789851d3a1da43c3876d1486272401f8f15143e03442408e2a80c3002c572800d15ea00c457740438fca2dc2018c7e10a0e0a0c2508013075e0164150803105e21e842558ad917a900be18a86648017002c3598ac11715002e5608af100c21f7400540179c562bbc71f8ea51d4e24e409f88db1ca617a2005c01715e601842e28aef0eb6003457a80430016058c18a850b15ca154c04d83a7018a31643e1802f0e3a0cb2030caf1002e2bcc030804300da003457a800b15e629bc5778041071e253c51587e5005224cc60887c707a206ac350835905a225040b287d7175a25543da851480db2bbc020838f001a2bd418a800b0a162b9444b89911606016c00f81db14de2bbc51587e5005230440d5884d03060b444b0844880c32bbc0308d131916116c4468da100f2349c05e854680c33a4473d8da11a26223400b8c8b001a2bd4005804300c201b45fd89490e5e116c3a8874508ea05242ac81731d3a1da403a8c9f1eee3d2403c8e2b1aee349c73d8e3f1c66391c03d8e85010a357c04140859d223a6473d8af11e423c2c5798711088231341f540839a4e38fc0ec8baf0402006e71f8baf01c2006c0fa407b9916092c2e781d105a901e60068af50016010c0308933002e2bcc57880e90fca010403a8a6f062a142c3ba88cb0b5204743d480a90d720d644be87f9141a16bc3cd87950e0e048c2b2826b10120a144808631067219d41b9816a80eb2bbc0068af50016142c02188a7050a005c5798af100c2031409088cb126602a42d48033024501b64a4845b0ea2105469389a080c3058c18a850b15ca225c4c8823f01360e9c02981db18b224743e1802f01de03941a0807f0196033405c8183035d010e332801715e6010c5728aef0fca28ac5f6800b013608fc0068af515e20f4401d835911e61a7c17480608087010c03c8af08087368468989491942085c3a8888d002e349c5438be5082a2fec5728461191622dc1888149111a349c75d800d1eee3d2473d85591c5639ec57889491942085c3a8847117ca10545fd8ae5116e322c7908e3f062238cc0b98e47144225646af8502802f005c57740278d6e129200bcac10fca005c0138af11415009e013800d15ea01d40058ae5018a0482013c00d15ea002c03a80170eb607b4285831515ca026c1d3813515ca026c244804110da01ea00bcac115e2010c03a800d15ea002c01483150a1601b400b8ae50fca032402083d5071e12240b183c7103e020c12a8237004e060c35d402784aa08dc23f87e50192142c01387d31035020e4998a2b03ca268c0d1401780520c54285809b01760e9c0628135002e1f0c010406d80820e3c244806d15ca214c20d8237004204e4126406d8082122404d80bb074e04d403d85a900da232c35f407b8be211fc0a5818302b501d603a8af100f31f945b8407580ea3a4473d8da11a262524645845b0ea2357c43e8bfb084622346b48af10cca11c416d81490ab205cc74e876915ca22dc6508ac11d76010c71f800d1eee3d2401d8f0d1a4e1db4281824b1d0a1e1c74c83e91486272401f8f15143e3abc7528ea71116238457b8baf1c5501d6005866515ca026c11f87e51582003457a83d5170607ec4798061876610cc029893a8087010c572806115e22b043f28a0a80c32bc40068af5001601841e3804315ca142c00e806d15820f1c285801d00ea24cc3f28ac107aa0f1c40f802900820c7c1c78315078a058c285801d0912))) (q (q (ReplayFast.packedGroup 6 0x3a6400a8a1f1e2a062c30884f308ae2f743c2873100361c440018720803738ac6ba8da1003500960008aeb001a001c01287750dd22bc401dca61112500965788a0f001a0004003803b001a2b9400b8aef004a17ec000818108f6283c0038b290a1e0f742bd899d0a32298402084691126192c3c5886b092a035c53d8b3702660204063403b8f262bca012c00d141e00040038b290a1e29840c0837b0142224c10d401795e2003428f8aea802b3a440688eaf111624e40f38016801b0034605400f91ae2a2a006c00115ea2bbc24c89af0cca2bc40008af50a0e0f5c5778ae50f1e003404d823f02c611ec5608041001e00045778ae515ea12643c7800d013608fc0b185070a56149400a800115de0034572818115ea141c0128af308f612644d787e5013608fc0b18ac1008211a401d84d3043a08ac479827107660414075403b80022bbc0068ae50f1e2bd40c0804108f62f2c560850707ae00945798525013608fc0b18043000212644d787e5158200ec043404387b22f5c3e18c13043a08ac0ba84f50e3a03bc0214015904a29a447884d318b200541d081910a9d003e4df82a50f8615fc534862b043a04c44f7800f0e3a2bcc0a6832b01e2243c11b83610c51010e117823109ed00ee47983b318b1009657a85250a561e3c23d83d7030204c401282a504c1009657a813102c2026c11f81630a0e1f0c1618c13043a01fc04488230e3a243c1a68a18801b2bd4577802315d618dc6ba8af500020604577847b093226bc5608ebb0846344c4a4888d1eee36847488ae51942003403b82171e162f943a88415154e2fec0a48d5f17c62c5471a8945065e009424b89bf1c7e26a4005807914863a744e487690eda38ac5788d5f1e162bcc45b8aeb0c6e35d475d8041111a344c6d08e91008601bc6458baf01a2287c78a8f2f0f06155c693894c804b2bc40008af509322bbc4d78ebb1b4222346898ca1042e2bac0c0847b158201dc5f28aa70c6e35d45728d5f17c62c5471a89490ea210545fd89451c56183c067800b14860034785842302920cbc03d876d0a4a14ac0208bcb1eee3a440128e3f1cf63a1474c80471cf62bd457780010302010423d8bcb15d62b940068af3004a38fc24c89af0086322c5378ebb1b4222346898ca1042e01dc5f28aa70c6e35d46af8be3162a38d44a48751082a2fec4a28e2b0c1e033c0058a431e16108c0a4832f00f61db445b8e910b0a00ec49b8c4b139a034450f8084808f3c840238a8f002e110c0688074808f27247908f2d0f063abc50f8801177a110c3908a1514d9009600084690a4a14ac24c828300b20ebc17882f305f2239449b82dd06a2024419d4023800212644d78664801b3684689894915de357c1b389b317f6152c57586371aea000457a8499135e3aec23d80410846141c0c0888d1eee3a445728ca1116e1e3c10b8d69154e05240128da115de357c6898ca1042e35a45538aeb0c6e22346ba800115ea12644d7807717c62c5471a894906ce26cc5fd800d1c7e29444d4800b1d76290c748842302920cbc03c8e9d0ed217dc71581810a4a11ec2958ae515e2008c3c7806d0a9601045e58f7708d2010c1308e7b1d0a3a647578a1f149e1df404385050e4203843884025892e26fc71f8af11cf601dc528804302e615645f18c8b1d3a2c543b48e351352002c7428a431d3217dc7158047011a00440378baf01a21c4450f8a4f0efa00942558b43046a008c39085051e2e3cbc7a08d2712961cb2012c00109322bd42838047030211ec4df8af100ba125c4d787e500822f2c75d8f770fda13c42018023035a1c840f0834d0a0a24440488024811b000424c8af50a0e011c23d89bf0f1e152c0c0804117960f5c78689c90efa023425585f31686051c26184d9046a08842e382c5057a0d24049408d9e1a39ec578800103022bd424b8e3f008211ec5e58499135e3aec1eb8f771d221fb427c84f10616008c5d78eaf0119024e1d083c0811b1c4450f87211e2a178a043c0010a4a14ac0c084990fca1e3c2838a59076610940e981e1069a02444888276810b293c3be8a0f15d618dc6ba888d1eee368478a8f2f1e822e3479e87810e42038438840779942349c543400d80020604572852b0a4a1e3c036847b0a0e12640068169053e267c1d784250c42297203aca1f100101b626985f30955011e1d88bf080771a445bb88a080631dd43d4402f860612da011c041008d007648a8ba6801b0f5c24c8ad900b20ebc00640138002126455f83d708da1f943ce8af0801b0a7c2838bd50ac500060008ac1170100060008af080173a4404240018076003457a802f0076003457a801d0a16002c009803b00021992009c66100260a0c1ef8665074603f454d40018062253c00081830d050006018894f001603f41d1800d15ea007428580010062253c341801d001a2bd4285802300160e8c0fc806d02ba00ec0188aef0082253c56080750736027409a80ab0f321ea450382490f2101d61768031090a261c1ac400180ea1a0c1ac81230002146a018cac1003a00340058af3004600c203ac2e9039a0e6a018caf50a160e8c07e83d5031a0c7c01483ad15de0084020838f09121f0c01881b30bc2091c0ab406d812601dc409403180522bbc244819915ea0f541d683a30a160f4c0c6809903f61e6412788130ce606a407981930a4e) (ReplayFast.packedGroup 6 0x322c00080570282009c01583931b420c9444681ef17de1d44001892717f638fc284816315ca02ec11f838f008200dc6af805d1c56241458280c500861e846bb88b719422bc4245863514de3d2469388d7001e151c719832f0c2601e43b3806903061acc1ac8c4f1a2616f406f801912821e9c785804b09ae2e7c04e883280973c847bb8e7b1d0a3a7c35a88cf009501a629685270a12058c05d823f071e010401b80c500861e844718a730c4a313c1c084050cee05ac08d806880bb00ac0a0802709ce2b9202ac0c500861e841c7823f0176058c28488e317da22a409b8c4f15660b740be80d500520c8407c8386806f29c440c80b480071f9457880010916000c30b8358800738ac446802b15ca009c000805702822bc44a98d5f19160c940f78bef116e328456085971b42349c46b82db1c661d4420a8bfb1c7e2c140208a6f071e0da405d85d512d6391c2e7807900ba39ec7428e9f0c6a0e4c3b08b330ece14b42938f771e423d2447183a7178e00dc00180551a26189428183c5175e1332034c19517e5017657280270282139c015caf10002122c575802b0bb20d642d4404586b216a2015caef1aea2bac31b8c8b064a22340f78bef0ea2214469388d717ca007421180270002015c0228da1154e052471f8a511c5638cc1978041071e2b9405d88b719422bc44a98f77158218d45378f491abe17541b4800f005625ac58a8079175e1d9c7438e9f00ba344c38f83eb1cf61832022cd2700ae2bc40008aeb0916185c0b78057176600045788aeb0c2e38fc64588d7111a0c940f78bef15ca01a47158e331c8e35d431b875110a22f9400e84230292294419780a7004e01041c780bb116e32844a98ac10c6a29bc7a48d5f0baa0da4007896b0b9e01e43b380450b5e2d546898da11abe3ddc6458b15175e3a1c74f871f07d639ec3064045944a28b430b874f125603a453781b106662e14417886b120213f42d880450a9a29f436186d712e625ec2f3406b95f2042c54e4069911a01aa031c3df04fd017635987591641002e191800a80af009c5778211028101460c0823f00e1012657a8a89148d004644c8010808f2b9449788b5043e1864598821880872bac0b1819e80772bac284863900ae00ec0348743152a036201dc7a104fe0b0a016c941080d009e0008684804b185c32440238bb22b043d982b6803b2bac6ba86371435006e57581f90c3226aa00ccd2718960b546c58d8d040a2ebc39b896a802f128402882950c72091c2f040158bb2009c15b400d9c7e3284572861312261c0a003c60515c9000600680010ead000e572823f013602ec1d38405021100060068abd001a000400180170bda2bbc0038015093226bc11d4015802a1f0401d8af0802b00541f185fd15e1005602080010302005400181630a1a126425f802d01560874051807d126625743d487ef01ad005e0038017015a2bc200bcae515de00043c78003047e001c0c0801507b2058c24c83d70f861434016822b15e1001e0068abd000d002e1e1818102c61f0c44d81870d2606ea003c00315e6000423c850d001a002c4998aef00821fbc57885ff0b121994003837b002e0072005c01500062bcc00084990786105c286857b15ca026c0318aef15e2002c0068a61002a000c000850d07862f5c0c0800708d22fac449864b155a318c1fa8b34801700040c0847900822f2c572878f002a000c28683c30af6267411f81631062126420b83d90486002c09887c311360f54474809f0742012200ac015001a1d5a00ac0150cca006c0068abf0032000c0008ae501362bbc23d878f15e222bc3c689bf054a29a200dc00d157e00640008007115e2bc200ac00d157a000400c8667002a0604006895114be294c4cb86c50d1e05344eb844d138d00560068abd002a2bc200cc019001a1d5a00cc00d157a2bcc5788015800200345778015003208444b18c2a802b00040c083430006006c2868ae5047e026c0318bd907aa005200dc3c30a1a09ec21c84e4802f0004294852f0302005a00ccabf0fca25a200bc2370eb608b200ac3bb0f162b94577878f095601040c083430fca23cc1d98989016e131404f4003800600342fc40138a1e141c5b24003801a2af4578800d15d6000c3ba800115de1ba4011803a80072bbc012801700062bc4005c00115ca010423d8181001a2ca428c83dd0a1e255c36589e915e60a9c152864b0af626743c5801d10d612542d28b37016e031a001caf100022bac0128aef15ca357c6d08d131292328410b875113662fec446800d00ee2f9455381bd1c7e294400b8013191612644d78ebb08f626fc2118149116e010479086371aea3a447158e33065e01ec0018d27126e00640058a430bee39ec7428e9900363a447428e991c56298424c89af1d7606f471f847b137e1f9445b80411e42223468986370a961dec6af806f159200544a68369143e27345278f170c123cb444a818b1101006e78589c91e5a1e0c0378015129a287c3988f171e523d0c79f861109e6115c5ee87850c0e22444e640038002003400b8aef0302009428383d7093226bc23d8e2b1b4222346898ca1042e01dc5f28aa712921d444d98bfb084605240de8e3f14a238cc197807b1d76004c0208f2115d618dc6ba8e9115e63c342a5857b0eda1dec6af8be3162a184c0058a4313923cb47a08e7b1d0a)) (q (ReplayFast.packedGroup 6 0x2bbc020803f008e13c4277868515de1284572805907520e3c010829d0fd60bd417b8870803700340008ac10fca032454f8af100022a4c49587bb0b6a1f941f68aef089201040018af30912054c02d8617008a006c1c7802f0d3a15a4016400d95ca2bc40018af30d2a003411f81630a12007425080630a2609e413a80950cee1e9200ec00115e22b940018af31582003449587e50d2a13ec01d400d95de000c579800115ca2b0449587e509f6003401f8036801b00043428e3f194227ac0258d13042e1d444d9800315e6357c6b4801d084635d46bf8aeb0c6e2b9445b800115e2237c64587030ace05244958ac10fca13ec34a854b1e4222347a486351e1a0e3c006804d008e208c73d85d50ab205cc57b87671c5638cc7238da10b9e2c547428baf0b261c4c2398ab90ef61f9c7a0872709e60e245ef80350315003665089eb0096344c10b87511366000c5798d5f1ad200746ba8d7f15d618dc57288b700022bc446f8c8b0e06159c71f8a510846052430b854b1e422b047a486351e1a38ac7198e47065e006c6d0800d1cf6261474287670b2611cc3bd802f147200ac1c480270e4e3d043f38ab918961c4a01acf151a4e183401a402f95821ae424a401b80062bcc02f838f15ca031418f800112562bc456087e509f6237c0208695009e044c02384ef003600840018af3063e00044958af115821f9427d88df0d2a011c277802e809f0e6408380dd06da019433b8646805f000c57983e7071e01042448af11152056416e804f046e1694327802f12f1013e0208af309120f9c16e858704d22db4487812f033a063a017ca6b005d012e3ac8b90808f2bcc244846a808b2b043ac86b30d75010e57280bb009d00ee572823f18da14fc16e8127082e0a1419a887508be308a01bc4a115ca03ec1d78bc707cd00d6757849080573ddc39440279eee1caa012cb070349006651780188013002457640218a5a140200dc115022e1eb200ccb09024a0ecc22f401595ea2af452386950a1e0052009c00915de0e3c0018af30052122402082cf1282004c00085d912ca0d644db844d04a9002e28483c517ae162415d82b90872002a00bc00315e602fc436881f0cee08dc3ac8b42802b1284290401195d62a4c03340038002000c46f8af0801f2bbc1ea8021058500263ac86b30d75000e3f2800100ae0504013800f0006253c5788a6f00222b04074801701760d941c18ae5002617640048b7b15de192448080410029005e02b8003129e2b045aa801100022bc440a8a6f001e009c577838f00820a7400b81ab12ce2fb40c186b906b231745d885bd046e03dc01a40179456000a00ac9f3088a1c2c3b989410aa21134135401395de0f54010881e8023000c0008af1102a003c02b8141004e28ac3dd8153158224ac0b78011019223341cd8371013a1bd2007caf100ae000c575894f00020094341400795820052001c00315e2237c000400395de000c250802701fa2bc4537800102820e3c020829d1582003c284816300c61f0c00385d90026005c00c81830d661ae41ac8a110b5e1e6c0fb82850f7210a41f083c50f420c84045844b0c3e1a2424781390be90066001800f00ae009c000814100820a745608605002e03f403187c302c614241c784a1088a091c31c8019004e00040a080030082003c0038ac1088a1dd41238af10bb2058c1c7848505da113401d401997da00641f18279008e189200cc4a117da27cc247813905a2011c17084288027000457885d9004e03f40a080630f86058c2848a6f017e204440f85810cee005c54c83d503360554142814d05ba004c22286b906b216bc3cd81f713a6166a009c2470f89003e013800115d6003c497801301760e14053821e80272bac0078ac100621dd400085dd000624bc57885d9004e015c0b5868d0c59003e5788aeb1582009c001829d02822b9405d83a9007e132400785270a5a2b9402c84a10506004c5e382f105ba0bd417b815910e2111c214400f80022bc40a08617004e03f41db817d0c2a1d3c222400395de1f946af800f15e2000424580030bb20d6456088e3028200ac0208027071e00640b1850907021114123801b07be133c2298619125a1bbc07584b30ced006e578805701d2000424580030bb20d645608bed144a28b40a08027005611143b982470aca240458088e300820e3c00c8a6f12fe18944e280370b5e0b9400d40378bce1a844a083f718c609aa00dc33705021f0c2b7400f8002015c0a08af109162b0401580030bb2009c00c835917da058c284800f10221114123801b0b9a207a007c05715e2000424580030bb20d645608bed144a28b4537800f12ae294c53b86bb0eaa13f42b2400f80022bc431a842300ae05042458ac10056000c2ec8e2b004e36846458325111a349c6978bef0ea200644938bfb120a38fc582800f193e35dc6b48d7f00d638cc1978e47016201e43b3835917da289451688e3071e058c2848f211e923ddc0748565088a240412387731602006c258803707c60f145aa8f0b1a26020c7438e9f1cf6110201bc1630a1200dc0bf8043189e29c432b404395821aea01bc7090b9a1f0a00cc001091617641ac874a801f2bbc578800109162b040a080270056000c2ec8045047e02ec1ac81630a120e3c0208037001e1f94034400f80ae050401387e500a9000e57787e51582) (ReplayFast.packedGroup 5 0x2ba45738aed15e2000400485d9125e00140018af30016000c57980050012001c332400b95ea2fac0058abf07c62bac5ec8a4715de143c23b85ff0fde2a9414287e5039227a44ed858f05f5001e1e6800680172bd455f8048801300240008ac1153d002600480010b7200140018af308f214c44df893c801300240008684801300245728005001a01440b1823f09322bc40018af300021a5456080bb001e14c4005400f95ea2fac4618a4714c2221437289db004a05c41428018801b00340008684801b2bc40008aeb115a00140018af30d2a001a004c6b30eb22b0435d4007830211bc5774005801a19940028af10002003400385b91582004a003c00915e2000c57980010d2a0034577805f000a17645608011007a03f4250800f15e20004003800c801f003c58f86b900c2072411b80310a121f0c3e9859080230024002816315e200040068aef00062bcc02f804109120e3c2ec892f15821f9455a85651212003c35b8b1f0d720d6423f81c90f620f5418f8029103e1efc5f987eb01b6250411b87a9080e1f4c3bc8033109e016c18488211152075c18c849f14d5003e004800500062bcc577805f00821224560844d0f3e051c40f825480132b04004400595e200040068aef071e24bc560800315e62bac3ed87750bba106c01187a90912010402f8b37002e05ac62e885b0c5a0e041bb8907000a09a402d858d0e8600e434a883509c212ea006c00d00021a12006cae5001a003c05d83a9178d003e56080010fca0ee457287e500022bc4560892b09f6237c006811100062bcc008808f047e1574519805306da0d6c60780dd02c6143453888ad001d004657287e500022b0449584fb001a044400f801502a61eec51583ed00b61ccc086801115de091c31f8598802b000c5798af100022bac456831f15ca1f94560892b09f6237c00681110d2a2bbc02f838f091205ac0628c0f01ba08cc1618073028e057c2f98a33073e0eac2e388e9097220c2006cac100022bc40018af3001a22b45ec8aeb003600540218a9e80372bc4000800d115a2bac560816315ca08fc0018af312561f9446f868509f623fc577890d00be0314020801b03be013408984090ebe013c0cb899880372b045788001001a2fac45687e512561a140018af307c6291c2878bd915d6058c1f3842f0af221d4142884700b6225a006c001001a006c5be815300b6225c342401180022bc4577804100062bcc2448aeb152624ac3dd85b50fca2b0427d8617071e1fac34e836d128200444b284c706b20514222401b95e20004575800315e61a5400d8ae515822bcc49587e509f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008049000000440000400000000000080009000000410200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008049000000440000400000000000080009000000410200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008049000000440000400000000000080009000000410200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 52, 58, 84, 87, 103, 154, 174, 178, 204, 207, 210, 219, 235] 0x80008049000000440000400000000000080009000000410200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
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
