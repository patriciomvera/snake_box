import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14fe9828c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c698c7)) (.fork (leaf 0x16224446889) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1518f2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde19c31827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63d479873)) (.fork (leaf 0x1622b44682d) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x161ebc576)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3282d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1962ac45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x159eac292)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfa1742a84d) (leaf 0x7))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x181efc2a8)) (leaf 0x10e1bd)) (.fork (leaf 0xe21a433829) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x18628c41803) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14e86c)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619c31843) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e2444788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1546a128e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234467891)) (.fork (leaf 0x2022043e841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x165ec4298)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15e6b5294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16fed829e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xca18c22825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1478de)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1021c43786d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1776e75cc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14c8e8)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bd)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1da1b43584d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c63867)) (.fork (leaf 0x1be2844f81f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14a864)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1111a5) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1857032aa)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16ced229c)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x156ea6290)) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023fc7d8ef))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0x124898))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x168eca29a)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762bc568ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1f43684d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2744680d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14b866)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10115f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x172ede2a0)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4581b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2b45582d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14224447889) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150e9a28c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c63847)) (.fork (leaf 0x108a0f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x176ee65ca)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1626bd578)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10d1cb)) (.fork (leaf 0xf21d432835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b9)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4781f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2444688b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15aeae292)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ba1742a84d) (leaf 0x5b036))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1558fa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16bed029c)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3544a855)) (.fork (leaf 0x15e27c4888f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1488e0)) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d855) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b234464889)) (.fork (leaf 0xee1d439863) (leaf 0x11b806))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e234467891)) (.fork (leaf 0x20220430841) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619431823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19631c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e25c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c457831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15eeb6294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d439835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15787e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6354698c3)) (.fork (leaf 0x19623445883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17627c4d88b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e434839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4780f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15369f28e)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d855) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d232463889)) (.fork (leaf 0x1021c437851) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1528f4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2344678c9)) (.fork (leaf 0x2022043f879) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1656c3298)) (leaf 0x1722dc4c839)) (.fork (leaf 0xce19431843) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x63e)) (leaf 0x202304588a1)) (.fork (leaf 0xe21b42682d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e27c4d897) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13a2344580d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(finish h)⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15deb4294)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15687c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39462865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1922a444809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f8ee)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021e43b875) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4e899) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x157ea8290)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1548f8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1696cb29a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619c31843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235462855)) (.fork (leaf 0x10e18d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1616bb574)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x15626c45883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x173ee02a0)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1a433863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c63897)) (.fork (leaf 0x1a224447889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2d459835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15069928c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x176ee62a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1626bd296)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1ea1d439835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b7)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a6ad292)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xba1542681d) (leaf 0x87))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa25449815) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15587a)) (leaf 0x1121bd)) (.fork (leaf 0x1d21c434867) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239462865)) (.fork (leaf 0x13a2544681d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x13224444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14e8ec)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d81b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2444788b) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x148860)) (leaf 0x1722dc598a7)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2844e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234467851)) (.fork (leaf 0x2022043c841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x165ec4586)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d22e454889) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19631461883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc48831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15e6b5568)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1706d929e)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0x1021c437869) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16629451883) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x152874)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043f87d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x164ec2298)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c32863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2bf)) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43284d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc54831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 51 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x79072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x185703604)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0x19226444809) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x14f86e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x107163) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x102159) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1576a7290)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2681d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x154878)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x168eca592)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3446684d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4781f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1616bb296)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10915f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14227c4d897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12681c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1736df2a0)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45282d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16224447889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14785e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a228448889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10a16f) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227448821) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1776e72a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15a2944682d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14c868)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2bb)) (leaf 0x2023045e8b9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15b6af292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x6704e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x184f022aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c153) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16c6d129c)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x104177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c72869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 48 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1566a5290)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17def42a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234467851)) (.fork (leaf 0x12622c41803) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1686c929a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619431843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x102139) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b42682d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15a2744680d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15eeb656a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e635469893)) (.fork (leaf 0x13623c45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1508f0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0x122814))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x12223c46889) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153ea028e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d84d) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437831) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1662ac51883) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043f861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1656c3584)) (leaf 0x1f22e45b839)) (.fork (leaf 0xce19431823) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1942a835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 46 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15deb4566)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d63346584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16f6d729e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62744d81b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1498e2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0x85))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1816fb2a8)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xe21a433849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e234466891)) (.fork (leaf 0x18624c41803) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1696cb594)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17627c4e89b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 59 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x161ebc296)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1cc32835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17e2844f897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69853)) (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x151872)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed64808a0e8767285c6748a148763261c4c281f8875f309c49d8b5512ed0eb61ca8c2a8757116c1d4c5590a4d0e9e2ae8be518490e1e50f8386874b106c200839d873e0e840f9438f868a27b41c3ca2303f10e166128559012e089a1c1c7b919961eca1c0c451177e0d7a1bac103020a07da1b5cc83101d0d965e0852c86bf23a45718ab286b3269c4d581f486af10d450f8a1886a725f46134345985227a40da89ec86870e5c1c981f2866b0c74167432d873a0e6c0f9432786ee0df40fb4325a17a433215ec2bd1e310c4615e8f16861f0af478a430d857a3c4a185c2bd1e21097e12f8e2e8613097c716430784be38aa182c25f1c510c0e12f8e2684cb0994710430184ca387a17fc2651c390bf61328e1a85f7099470c4287850e380a17cc2871c010bde1438dfe85e30a1c6fe42ef850e37ea176c00b1be50b061608da085d70b046cf42e985823672171c2c11b350a361468d7e85730ae46b742dd857235b215dc2bb1ac10b0e15d8d5e8503354416182811a850b5e1618d3e85ab307c2ed414b9842052a168c90315a10b3e2098400859b1ee465a87b685971ccc3db42c98df61bf461b42c791ce2b8c55a42c59e5a241479742bd9e1a000478742b1984a0ac439e882a856701e40374029869200a41a842959aee35e4042c62d010a30a2143cdf703fe37e2132ce150e7e385a131ce0518de381a0b8ce3102e238ca12fce23043e389212ecde51bc631a46dd400b9b4a002c15f82c11bbe09746c88da11b66002c160828d1bbe09746f08dc71b9236ec6d78d9f058a363a12ecdcf1b0e31746c4400b858e098c1608da3057e365415e8d85057235d4159825f04ca0a1c14a825d0016432c8648d048017002c689425d84ba348214ac2951a550a1e1438d3884cb09946a4425f84be3562159c2b31acd098e16082bf051a0ae415d8db71b72369c6d08d911b2636246c08d6f1ac20b2414082631a82350c69e8d31019e34ba164cd510d963532163c2c1057e0a346e58dcd1b7636946d98da11b260b166bf8d7718ae35e2161c2c31a5a07ec69742c384c634c2160cd970426366215fc28d057a360a146c2bf05820a3414082631aa635546a68d411a8634f469880cd1a5d0b0615d8d62857f0ae46b842bd857a0aec1598d64857b0ae46b942bb9ab6000c6ae42b99ad207f46b542b384be0a346ab425f84ca097c6a34265850e099469b4287852a0a1c6944295852a0acc86490c71a050ace0058d10852b097468f428d84be0a046a2425f84ca097c69a4265850e09946934287850e0a3486390c51a010a360058d0e850f097468e428184be098c699425f84ca097c692426584ca0a0486290c319fd0a060058d0c84cb097468d426384be348c1318265218242fc67d426580163422131c25d1a2d097e12f82632186430467e42638016342a12fcd1904bb308468a400b983a341a004c0091956002a12cc0091952002a12bc009194e002a12ac009194a002a112c009193a002a003c0091912002a002c005188e001a10fc005188a001a109c0051886001a001c0051882001a000c001187e000a0ffc001187a000a0fec0011876000a0fdc0011872000a0fccc23183e30ca0fbcc21183a30c20facc1f184630ba0f9cc1d184230b20f8cc13001507be608800a83db303400541eb97d6002a0f2cb71001507865b7800a83b32db400541cd9526002a0e1c919000d06fe48b8006837b245400341bb9226001a0dac911000d06c64878006835f2434003419d9216001a0cdc909000d06664838006832f2354001419391a6000a0c8c8cd0015063e465800a831b1d4c00341878ea2001a0c2c74f000d060e3a6800682bf1d2c003415d8e92001a0adc747000d05663a1800682af1d0400341558e1a000a0a9c70b000505463848002829f195c00341498caa001a09ec653000d04de32880068257193c00341238c9a001a08fc64b000d047632480068237191c00341198c8a001a08bc6150005045630780028227183400141118c12001a087c607000d043630280068217180c00340ff8c02001a07ac5ff000d03c62fe800681df17ec00340ed8bf2001a071c5f7000d035e2e0800281ab16ec00140d38b72000a068c5b50005033e2d88002819b16bc00140cb800e16b400240c9800e16ac00240c7800e16a400240c5800e169c00240c3800e169400240c1800e168c00240bf8006168400040bd8006167c00040bb8006167400040b98006166c00040b78006166400040b58006165c00040b18012165400540af8012164c00540ad8012164400540ab8012163c00540a98012163400540a78012162c00540a58b0e0022051c583001102862bf8008813f15c4004409d8a1a002204dc443001102662208008811f0c24002408d860e0012045c305000902261658000810f0b24000406d85860022035c2bf001101a60ad800480cf0564002406582ae0012031c1550009017e08d800080bb02c4002405b815a001202cc0ab0009015e054800480ab029c002405381460012028c09f000900f602f80048053016c002402780b20012012c0530009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8a4612422b84563092116c22d1849198e12c8c1686e70dcc613465786d2309a004c009183514a62948c2a8b1307f430b42f780121622174c233049a117a15dc2f7057637b46f186f51bc90aee174865705d2369415d8dc11b520b8c2d2829505ba0b0c2da82d71a76313469e46579b7636fc6d282ba8cab0a941394653911a18ac35946519cc61f14732464f80121622326c7bd0595192e1c181590f8207e2324cb570c8f2c946768b1e8b6b16d46a745a98b524242322c5a9211d0ba61748dd8852b0a546bd45a58b4a362a319cb47164900f601c803d069517de18e8321062a17dc58f462d89ee138c61a4619a0d62d6483646159f020dfc7c145a183fa0e5c2d046139d6620fc75a46119fa628947ea460f9d66211475a408d869202341a5460d8fa6079c0fc800503ed182677982a91de1181e7608ec31d663ad47538c851d3d18167c089891f05180e4148c2489eb13d45b38c268c030d44625834c8bff2cd42ca45fd828a22bc61245fb880a324c1ff4043984e0c5421880428bf32d7c24e8b1e8bef2d7c61345ef9442287461b45dd935a0ea61d48c2a881b103421584088bb705bc13d826e8baf13cc0b384b68b9f1d843b281f48b9b302c2ee42a98552230461245c7850609a22e1c28304d110ce21884330b83190436f45bf8a4e30aa2dec73d0f5d16ee0b782688b732d5c1db45b7826a14521b7c135051e068a176c5f30bea0afe1b78c26851b1dd43bb81f4850f07ec2e142658ee21da40fa4263984a1cd441c882c84bf26cc4d781f48017098c2db825f04ca0ae47098287001636941468daf05da09746e1400b85da097415f8dc71bba002c6fa45b782e238f2131ce4f1c9a16dc1318e3e8b6f0ae4707830106120be60b88e3a85730be42db82e91bba0ae415f8dc88b6f37c41748dd71b9e37bc6f28c6b1bc50ba615c8dc51b4a0aee1408daa85730a041468db085030ba42db85b905720aec2da82808b730a546be45b78b4a36322dacd4d0bea352a2d9ceff000e3c022d8cf3b000a3cf22d7cf4906423d2a2d6d007151640222d5d06109b6418a2d4d08d0a86422a175d0ad04b242ba160d0b5001242da15fc28d1b6a0b042d282bf1b210a3617585a9052a0a322d4c5a51b1d089e1138c248b4f309439e88af1061094e75982531d6916966c386431b11168e7bd8f8f1f223e047c18f75192e3daa2d0c07b00dd167e2e486ae8b3b07e410981f68b371ccc3da4599932a30da2cbcc2712ee26042f3859303f2263461b45939316164a2cacb2519de2c8226cc41d082613643594593932207e22c8cb351645163e20d857e8b1b19742e485c28b171cfc3218827044d161e32d865d03e916164908b331645160e6138b5f076e160c47f85808b0712744bb4581876e07d22bfc935127610022bdc7b302b2044608881f88af32ad46718ab68293047c0a486e08aef279c614457583d230d20acc7af02b21eca2b9c391071a07da0a5c8bb0e6e1eba031cc250456089c031814a845f08bc61245719642334c593452b8a5630aa2b7c8b50dbd010e613832703ee010c1e4456d82de131c0d245438a8630aa2b5c6e30236159e37781f88acb10c4201408b811607da2b1c4bb098630d2150cc35054208c41154561920628622adc41b083a1ad22aacc5904191536119812d041d0dd61ba81f7006e038224ec933127207d224dc49b093a07da2a5c46708ca07ca262c4bd098a30d22a4cc2913da338c4f7411b8dc6046c36f4547864e0d2a2a2c26904e6321c443452593d230a21e9ca1907a6283a291c2270456018c290c23503ed147e3818705186d14765728ae115be2b8c0fc86ff0e0230da28dd04715ce412228ccc2903f2186c1c389ee8a2f1f3461b451584123154106426b8556058c13545118f06069c63d81a084873acc1218eb48a1f187c357450d984e10c41e4450b95de2bac61b45098e7207d2282c847108230da278c7b719621ed2276cae915da30da26cc62718510db61b68c2689a339a473e44cf9d6608e475a44cb8eae0eda259ccb30dd112ae48084a9943232f450944a793e230a2251c11302a607d21e5c45107950f3e4818b65079d127e50c8cbf142d126609e812b0d59125e56a8ce715b1124e38d871089231ce4568448da0ea095483b43d3823e0f4a245c2a304cd0f7644783dc890b29fc1d94475880632641ff446d9f4a3eea235d013044a4052229d09708a511a622d852688bf20cc612445d88a214a222ac8ff15ad10fe61384f306d910e6343868f087e10e21f7c3ef2141114e1f7909e889b2b8456f8c3688931984358444588960fda221c8b5118a099a220c6e5087f32c437344398d0e1a3c3724435951e17cc1f544298cb6185a1fec72103f10fee3f0871087f3150429543f7985615641e543ed97be0fb21f9c7bf0f8630da1f8c981196a25fa1f7d09b04ae42721f4c5f307d10fb639e882887d71b7c66086e087d322d432f86de87cb223c32f86ae87c71d8c59243df8eba2ca21eec89d04d10f6e09e815f03f10f663d78ccf0f610f5e3578cc10d590f560a481f887970f2c61543d3838607e211eceb3047a3ad21e7cc2712f233ac4bb438f871e30a21e5c53f0a590f266138371191e0db21b8c371184d0f162188c2687870aac13843bf86320c4c0f943bd89d613b43d743bb941e067450a43b984fa09b21dbc7390f5d) (ReplayFast.packedGroup 6 0x172c14348238ed61d9c0fa481b82d607ca40cc2a304e5204635d8687033615ea406c63510861b32403c12702861a12402c76d16be2c7a401c34b191a0d3a3afc75f09251ffe31386ed0d651ff655c8ab711ce1fee39181f88fef2adc0dd8ab08feb222c3b188868fe7117c66686d08fe309f413947ef824207ca3f4cae315ca07e2317c62f0c2d1f9e3b18b3516510ad602981f6853f0a7c15a8c348fcb00bc0b286788fbf30ac2a0852a8faf30ac2a0852a8283050434247cd88c611840f941cf839e074c0fb47a785460a0c0b182728bff1d8c2ff47a5851e049c0d144278ce21622198c42714d630a2197c32f066207ca3d1c8fd0d851e7e0cb8ad08f3b40ac81e4307a0423ffc18347999fb23faa393cfaf1f911c667d78fc28e233e1c7ce42c5858a3dc2387cf5b1ee116ce7ad8f768b5f16cc2d7470d9d723b32384ceb91da51c1e2b48ea28c1b3a3475145b59d1a3aa2181c3031cf905c60b88e5a8b57390c72d45a582e23952185ce431ca90bc616b870f1f110b5e162870d1ee50b1616282d705e20c2c79142c5858a3d7216bc59d05ae1c24772459d8b321c1c76745998b2e16d475d45978ad216ac75245698ad2169474745698606166473f42a18a76309429a82a086070bec1818e6a85f705c417d8e56856707f4009832d056505c617781711c8900ae007800d03f601241df802a886f2a2c21b43918722263c4cc838d0b3910f63e581df0c190fee3b381ff0e721c741fd443b98162282192c43d087505362b4814c85030a0439342c38502374c16185971bd50bbe14082ef064a37522d4c7110b51123624687188f2f1c4438c4795a08a414a3c9d04320a51e4682290508f1f410c8284789a04e40da3c3d02720691e167fb830e8ef33f3c7f347579fa23f923aacfcf1fc91d4e7d28fbc8ea33df47c9474f9efe3e4a3a6cf7f1f291d2e1828f668b6316c47b342bd9db20af23a4cedb05791c2e76d870a8e8f3ac476247459d5e3b123a1ceb11d8d1d067428e988e573a1c74d400b801639da394c00b1ce91c9e6e982ee85031c9c1408dac8e4f36a46e042c1a14a0b02184d0a305810c0685290a885f3428c85442b98572397a169c2b91cb9002e15c800b1cc10aee1698e4685731c9c17c830906020aec15c8e108e4f0b4c725471f85a63922160d0a705810fbe84c83ee8b5342242d44719a10e16a2322d0850c891c4e8418644891b417c2464711a0ba12322c6d05b0b1916b682c858c8623415c188430fa00a0c3a186d003061911ae800846b0b5a4032235c46b20311c3e7b7870d858a3d62182cf29060916c6795830485ff3c9c17f42fd9e4a0bf22d7cf2105e10b1618585af0b623c7c1628f308b6316c479f45af8b5e3d3215eceed05791c2e77782bc85c73bac17146099dd20b8a16ecee705b916ce77182d686171c2418585b31dc2182477a45b38b663c0a384cecb0e0f3adc2dacea10b573a2c2d2ce7b0b33399c181ce5305f705c472042ef9bd20b0a0b8c59702e20c0c17d8e091bce0bba0b8c1711c69165e6e883259b5236f214acd3d05290bae69d829485830c9416082eb21650b0616090ba864b0c942cb82eb2161165e16090b8891b123483985ab20d11236246907c8b1b163483885ab20cd1636246907a86230c4483785ab20c90c462469078861f0c3c2d69010861f11ac80e430d861a16b4807430d88d6406a183c3070b5a402a183c46b202d0c161828307058a3ce2183c5b11e8d0c162d78f5485ff0bfc18282c51e6d0c162d88f4485ff16bc7a942fd85fa0bfc1628f3485ff16c47a142fd8b5e3d42178c2f105fa0b1479942fd8b623d02178c5af1e9d0af615e82f10c123bf2178c5b31e150b8e18882e30c123bea171c5b31e110b7618782dd0c123be216ec5b31e0d0b5e18682d70c123bda16bc5b31e090b4e16983070576383417f42d382e238e2161c2c3060a0bf41788e0a858705c471b429585c6169414a82dd05860b5c2da408b906e309c41d883d1072165c47c81f90bce25ec2c98598800300041a8802901160b4a2b0c5cf093a07d42f6858c8a2f288450e8517070d0f16494892f12420f141ff455d8aba1582291c523184901be0fe809700dd04860ff817702820482382c27b02660832380c001126223fc46b461783fa186c30b462383fa188c30b459b8f7a166a37fc1fd00ee01ba2caca8b147a101227dc595164a13ec613444f83fe113c09481208aab07f404b806e8a9b08cc09685550a99147e0fd858c892707fc249451d95be2b8428f851c8097011c024804b184e2d7c3d7450f8cca143a1e7c3cf184d10a60fe842885630a94158427184fa09c21d5c3ab185515f63588cb90d6d130e1348c7d04d9096620c8259098615f237ec1a518da069a32cc6290426215c51c86588a5b14b461543f187e2309a059c21301651b762968c2a8a4f149c61546d990623092369c82d18491b464178c248d9b20ac61246c7800e233a1e6c3cd18511b0e00088d684ab09545bb425784ae2fb235fc00512351aee4bb8c268d5709642be46a784261962350c9ef18511a664f58c288d270004169460b93da30a2001c0030c1508961128a948d1f2604613468b92f2309a343c97b184d1a160ff812087a30f446144447844a111a33fc21f0ea919f60fe806e8cf307ec015451384aa144a030c00300c119be0ff87108453))) (q (q (ReplayFast.packedGroup 6 0x224a0f3ce631cca077c0f381f68acf1bb42b34af1834601940d24aef8dc632ec3734aed840e019c105413b85be0d42084c5f30dc5041e083810918690496092813b0d0920b645a882c93d304cc478c03302da068a3ebc32d0fad0f362a083cc8f0b30a44d986988c3318648208795145a23c238fc61911e116a630c85a88b5f27a43c24307a03e27a418343118c320c42235c9e908d50bae175871e8b3324642d742fd92320bf214ac2eb052a166476942ff92320bfa3a5c9190e950b4e17582d285770bac15d4171852a0bac0b842b985d60ae216bc2eb12320a5416b42c5852a0bac48c82c48e0f0bac14a87068b2f0bac14a859685e30a54175891905e23e722d2c29505d616922cec2eb052a1672575c29505d61664766430385d60a5418142fb85d60a5417d42ef85d60a54177425d85d60a5412e456985d60a542b48ea88e83002c3a0472b80161caa3cbc6190f2d123630c848c8b1b18642c645ad8c3216b23c4d01f0f111e1e80f8786861b27a4186430f93d23fe41874acba03e408a55ed01f20492abe332866903e92a860a28684952b223453540278346009c0d44a9382ea05e40f94a918cba1dc44124a8f82fe06040f94a8d899e3b0253acb2b166230da538c0c50bca15aa537c1f90fd223e456b479f8fd61fb4457873d0f3e07d441180d50b79111e5138447186929ae45a876d110d299e34c8ce10c15297e7c083911f0526d652e89b48e17309c2f98b650d7516c675982511d690b8e48c89e9203e18646128e9f099e183475e87091dae0b8c38582ff0b623d8c3a88f7908da3e3c3aa8fa30f0a3edc3c38fcb0f1e3f843cb8ff307de0c344f3902508a640c4389903f209a16b252dcb571649295e18d831f03e528ee31c8a129473309c5af891b11a128de13e84c2946b05a42e34a339bca1bd46f14a3182f628be151826e945b146c8264a2b91d207e2514c2a504d9289e1bc837b1869283653d8a5494170c9c179837281070204041852493ef309c30a8f8e93eb18547c549f187de1c4c22989e693df1b3466b860293db09f426149eb92422c8a394cb33164d11762a78c2b072a1172005c2eb0e52002c0eb8e5080170b4c00542eb9c0a04d4703429585d600fc14a49e99ffa10947fd49e7a1560b02451c8a3185127960b689ce93c705bc4f0c4e9096d277e3288e3e93bb04cc0d149db8e621f2c3db49d982da2722020c19b037a285a016c041005a19e24ebc1f504ca19de33b85eb050d06be0d78ad893ab105c20546738ce619dc0fa48ef97fa23ba368c6d11849273e02489c9805e19e24e3c0ef021a1b82067c0cf019a1b7a4e2c6e501da1b7a4e1c6ef02161ad24e0c6ef0ba6229c4ddccb70d6126de37886f3186d23b661488ed136b18ac29249b39972129a4d8c1bd03621a624d4c1f90bce15aa4d1cc2716be17cc132881093431bb431a86e4932f13ac25b463b8c7610a24cac90315b9264e15582669323309c5af85f30d751a4e17a8692884b10945378c288df300cc33c46ad821e042c35646f78c820faa0d7c1af15a1052637c86f7186d048e091814893131ef439882cc930f190441a49858ab214ba038c09300e126062a186ff00ee0854105497f8f7a07e2488ca0f1222286408f81f891b3190450742c391b21b0a091c12302321b82140ceb310923ad212ec28104ba0b0a4becf8b12f73d7c7ba41d79cc6075c7324907920e309a4bcc38709520ecc47d863703f125de31e81f492e31ccc56c81870f6d257651186371429256e816903a909b21340fc483d8b7a1cf441e49599cc61f4c73249539d123a424a3cc250e621edc0c2845e8db3309439886d9030a1eda08ec11d03f124ee0998206925f3acc4268eb48d0f047c08c860a826f129c09b852486a7309c3438ce506a524ae73187cb1cc9249639e8b570b7a20f607787b6906f20dc41e41498292182a491c72315ca2aba418cc25107220c248fc66f03e920f641e8c36923b3f2c7f0407180e219f248dc0c5018203c42bd49199e360b9c78e4917960a2bf43d94915809a1f92489c0f501c61b82488cc2711ee28640de868e9197232c1c38a14921f0a9413348cb997e18e4465490d882e1002467c8cf184d242e5ab85bc921340fc826490792062d5434748f18f2e16b41f7871305f2114c18448ef96ba0022471c0f1021e1b82135c28304d5237e47e88df0d85235e41d81f8855b0ab461a48d5880a325420048d39d223a9a467c8cf19ca234661385e916be0d4a467cc270bd22d7c34348cd8c4216221e7c5f3079d0eee3208a1507760f5437246d1907618e436848c9950e2322465c38703f223dc50c48c98c8217cc36f48c79562060c55c48c584ce31ec13648c1984a1cc441c86d891571ba465e86e2914f174c37786b491470e1c0fc88e50d411ff659987fc91431bb431b86e4913b30ac44dc5410a51226626085d6912b30a44758bbf0a49224e26f84b687b71bbc1ed48838c56225c35748758ee6171a439c5e50f660434371487184f20a641364861984a1cf43208bdf0c0520ae447882a90b7043c08586b090af1bb431286b28ffb1fa43fe44d988361bb426c42e791da0b9c614484b94ae298c226470191c61c02422c4c700760d22420c22918e608aa419c1f510460a1a418c7350db120be5ad8008905b222c415c759110d20a62a1852a904f18d437686ea904b) (ReplayFast.packedGroup 6 0x24641784c8b8eda22d43d94c8996aa2c9a643ca5308011e5681c846b207e1e5438f851b209932161ca84130afd320e1518266808f011c33c4c81874e0b4263ecc271502204263dc5390d5531e613d881898ef29a42ea86ae8b473dec2d14c758cbe22344434c73817e02ec2f98c1492a73b04303861312a531c62f588248f6b17a43da4ad3874e15645694c6f8e661f1c3db4947984a251c65f86d898d723dc50f849e98d317cc45a815893333e044cc8f8298cf133c75e48c991762322632c53b0d55318e49b8c618be21aea62fc5e913321a2a62ec8bb0e7a20d2451c0c50192228a62dc5e90f821eca2dbc2310b6d2c6e58d8c2898671ef461487c1186625fa62cc07d01c1315e1c38a190c720eca62ac2330419314e31e86de96372c6c1c74bf99852287c5fc4c518fd223ec56d4b8384f6015a11bc095170508c611b82311869313600b80110739312e3b9827b04d104fe6128233027e2bda1b9cc2706e6314415f4c47855222bc1dc4c459236233a621c73b0cdd31065ab84a5164930fe5f48cad0ffd246676f82931db90ae648c82b9187a396215cc2b91ce130f67318e6519023942412c669104930ee1ca890c98732b9461487e91867189c1c74c3184f605bc32a4c2f855209ca616c641138911a63ec8c25185615641ca8468984724a45ab8b331651293e615832d11350f2e1e58c2a942319c433a81f483ab309c02784310cad07460ea81d11869162630f85888167283c6798a1080ab293c190840080a307dc290807f00aa016402880b298432c9c6688b1e983f3edc8268fcb207e3f845e28b36983b38fc2d58e6d1cde075c728830a98370a0c1344c19883a182a5f6c31517d92f6e5ed8008982f09ec13444bd897a224a60ac2650f5d304e2f98bea982322c432f86e4981f197c4434c0d96ae25fc3ae87ba98172d5c1ec4c0794fe2a2c2014c058e7a2d5c5684c03807e0a1a5fdc081040d2fe6474878494330e1c0fc88fb1431147e05c851e95ab1fa439a8ad497ef106461a4bef84fa09a25f6c41308112fae45d85bc97d3189c37686b497cf412c2c64be5950e1bda28fc5cf0a3d2ede759824d1d690f7e5ab83de8e8f2edc12b47438e8e1d0c7598eb51d563a7c6428e9c958b152c2934abf927e2c8255ec27d04e525062a1884e89972d94265480d9b9e369412e4789957e309422687e9158a20323c3c92912810c3e187878885fb0c3c3c342dd85ba0bf2169c2d31ce1246615c8e728f132af43c4446b957a40ca182c46b1fb23fc217fc2ff12320c147b44b6985fe3d92565c2ff1ec511ae2358aca861b3fd418644f5879213d21b4c497184e2b6456a8b69120a0da25d3c0c3174d2f5e05c80b5127e2daa54ac65f15292f5613e817b10312f1e5348bc694e3030c53848df924e237a43ac76d10e92e3632f88a90de21b8a310c7e30c42109a403c161100d0ace00682b2952324b45484b49808e2e32189c4610625299e2f58b489367299c61449b1836230a40de89b3136116ae17585aa8c1f1f743074bd385520a944f7c9ef18492f4649f893d03e92f3e04e8c34979b30ac2a58528978f18ac4758bbf13e52f167f9830c978712746134bc18be61eba5d9cb5702b12ec64d5863d07652ebe0268678975b24a461a84cd128109fe13f827518692eae0fa82650e6e1f6c5d24ba9915e20425d3c7e90e462aca5d2c71d0cdd2a462f58a90974706bc0fc4ba1934e24045bd4b9f944e0d424d1cc2713462642214c61f0851268e47e89a28f6b1f043da4b9d91f624940fc4b9b855223125ccc83d12e207e25cbc27d0415115e22b845903e52e562e282868c1f18843074b938862102a5c8c27b041516be2d78786971f3d5c7af4b8d82ca27225c5c2fb060613440eb8e5087cf0f9c3088c2897132974614405180a2014c1054b87927e24f45164b859fba21065658fef08d50176226857880b72104612405980b20174105405580aa016c1054b838042006461282a50a452e063598cad0d6925fe3e0897e96ff1d8c4478a2d110d25064a0893506a2289c6134a2d8fda1fac0fa43e79fa60f9c7ea49e7a05240b482087950f2e0fbc4f384530e2628b42d64b7d9776198a5bdc8e10d852de607781f88f333e0464b8f82860f1e641834b7792ae3d5a5bac93d05192dce52e8a54875f309c48183ae835706ac62781a896e31da45ab8b2485a32d541684b6f8cce18743ee860e96db05a40b681f296d72d5c1328b1e96cf1c9459a8ab080af081c02b820c96c3309474e861316b73a9c75e45a38b4627da0e9c1d3035926d64da8c288a4308cc2904b59872a15042974b518f7a1cc43db484f9856156429643ed87da3092349c9b9137a07d2307c9bd0c7e16221cdceb31d6a183c4278c3686270e6c16c83130d25181e76186071d3a3a9a5a7c7e915b12d360f986788eb717c43ad85c9050d0a06140892f03f12d263ad851e9687049c0d64b3f8506069259cc34d19160d2a01ec08d007a07da59bcabd2061037e06f80dd040d2cb604282089637189c0fc46838d061a040fa4b158f8a0e0a588c8b10c052c3e56d8ccb15a92c36446862b0d5d2c2e2638afa89eb0db41b884f5120a2b4257fcab3198a2ae257ec32706a12bee01d81a28a8f0c5c2a34af992021b0a57bcc25045a316c1144af5824e0a3c1034af39ed6309c7c58f8d0c0a3d5c38744b98972)) (q (ReplayFast.packedGroup 6 0x2fe46698b1b1ae7159c53885e517c732f43744b9997c6336c6878b989a572ccc4758d2b19762e8447c85e103e935c65e88c3994fe29523f7c39f07420e7409387ee972b30e41d382d102aa12745d081f50bc7178c47cc28d172a07d224bc7e915b6125c47c873503f135be6138a870be61b7c08a8d63893a358a6b6c73f0d0b049c3424d6b97be0b426b4c10d0d6a038c07f87b2821b03b408687b29acf1cd424b4c3992060e9c61c8ada913730ac1ca889a9acb1f140d64d3f8afa00fc69f4d63984e17cc543811b134534fe41f8d3f0d6535861ad8402979f26344db4b8b9a16102225ec4bd09de2e2c5e74d5f858a1c426aec7d104a91ab635681f487ef0fdc2dd463b8fba18ea4dac8e11369356e4c781f89a2b240c68a4361806619e41b0834c9a2b2a1c468c64117be02ca087c10f11a1300e2f88c028e271c4c2294bcf97ee0d4204dc349069a026c5e74b8b89de289a298cc2b0a62154c36e47959a2a1e521ccce791b4a2e2a15ec3991a2a0af24f3cd1513cd0b8e1cc8d1505c5186668a86188e3f345438f471187321c4214acda51cf20a523a9c3990ea511b61cc846c82e336940b842c59b4a39e416247079b4a39e438345979b4a39e42cb45a59b4a16922cecda51cf21672575cda51cf22baa181cda51cf20c0a17dcda505f509766d2825c89a339e426845699cf236942b447419cf21d02005ce7900163a1474d43ef9a2a0fba229cd1508a535661cc8fa09aaf39e47414d559cf23a026a9c3991f4533fe2ec8cff06a1176653485d90d5d225653488949a83309c45a8ca31321283649a8a0c88f704cc29f847a99472c7458c888696f722343298d410af91ab639d8ad087ef0fdc61583a3095a14fc294445d984e2a1c2f686ba87ef1ab41fb8b7b08b90fde1fb8c268d5b328c61241b18d5a0e1c0fc81b10d410e466138033069a0e4437c85f506a535461c3849e994730ac25684a516ae04cc29f847b1946352c6138d4f095a11fc36e4d4f97be240c56d4d4d8e6e012a6a5c4ad094a12bc2588b5713c21cf46534d3797c202ca1fbcc2b095a12945ab83f7079604cc29f8be108f6240c69b45098a12329a6a4c8b50bd6305222ec4b1095a12bc25289e108b933fe2128cfe9a8f10c41ff4d398e6606346534cd38e662b946534b9f9a760e7228ccbf7173d117625784ad094a30ac2588b57079604cc22e853f17c211ec2948ae7194e2c3c39f87390e6623ec3428aaf073a07ec0fa85190526223c01981a28a33187c6698a6911d614642e985670d71334e17880330692159c6694b7b96f6309c69c8ba091af20e446b4d45806600aa6a1c62b111a197c2b386b70ca6350601f8d3f884a0d22094c1290d0934e60cb84af095a129425889e116ae34e269ecbdf180934ee019802a9a7330ac1e581330a7e2f8423d8d3795ce2b6a69ac033008d2dee49988fd16f5264654389909a6731a44224a0d94ba30243368a0c9a6330243368886908b197c54388a113510bc620d884485af39e41cc8da505ae1c4468b82f093e3345424689f09a5f133c74e4d2d825a06ac034820c9a57054c5584d298bca1f4c6454d279d7e3a243064d25966a1d8c5904afb89b62cd457d4d238be6046c4084249849230d2690c5f316be1eca384c70905b9324664883469a3f13540d14d1d9502042268dc32710053466034820e995723ac6554d179ed61e647b64d15a1262f8484a43999f2e0e647cb89ad1f310e6661483991f311cae73c8e830e5532be7568606907f1acc65786b684a320fc1208c24849b094412681f6828304a40a04d139852269452e860a951b309474f8eab1519344620d84009a1f032406288fb0fd22c3a686c0b7184e17c45e14c9f9856327c2934c1f9fba307a685c35b06a1342601c837d1671151e01c8546926f2cdc81f4931926224dc0fa46498eda1922683cae31571206e0b9881a999723ec6654d0594ba27ca681c70d0b3134060aa81f499ff00fc3574cfd95c62bfa0cdc19b037e2c3a67dceb3047e3ad267cce89099e3a445ad4cf7854a231267ac53f041933be152816f050609ca0e1c8fb161e070c2544ceb82ea05e41ce4ce78862100a361c1f50d261b0a5e1cbc306a533961d183fe99c3309c27983290cad337e6d28dcf14660bea66ec521045d0bbe6d282ee99b33a4c7538c6699af06640dd8b0e99a7109435949838be62a1c4c14cd195963de2667cc2914d218ac2bb4ccb822e04545094cc590fe3b2265dc927125a07d265bc085040d32d65998ab8993f327c2954cad8fc21f8c0fa4247864e091c51342ef94660bba655cc2914b2129a4ffc17b103127ee1c389fb13fe2712654cb2519e22c8a4a8cb5716450fc6613839107e1253e4a789510d5d19be3ba866e994f2b5c6748ad8994b17942dc838303ea18f44e34c9d826a04cc558417d825615220bbc17702fa0e72208c42b0822100a64dc17302d60e7264cc7210af1218661288bb10c116ee13d85ba992f1ad43598b81007e0a4c0d14bf7881e2fda2b9cf810ae63e0a64ac2dd1d7a3b4260fc841205924665788125006607ca304c73d15b9113e3e587b0828b051422742dd92320b7215ec9190e863ab415e8ec10e963b543a8860908da2b2c3aa8f790b5e3e3c3c78fa3183e1c7a2ccc9190b31324e48c86088e9324643a44c8d92320af216bc91905ad0b1648c82c485e3) (ReplayFast.packedGroup 6 0x2ca325c64d03f21794325475b870e0eca34fc8fb09510fc647e83f08bc3159c2be45a791d615da2adca23147504e63f6813889d318f402044b1981222bc44344af8c3e2f42252cccd1b050f060fc87e902ba15e21d8ce510eb50e4607a86b2833710b4207840282a73db46138f570c2a25f2025c153009616ea050c42514ba100204dc7690e6e2e92025c3c101420fdc615809b0782156c3b680a1115e23241d1813904f612c42d383dd09d613a41d1839f074212b425284af09622d5c02584ad096207fc1de819a80970e740fd804b11be0ec2025c0330df21bf402589db0e6e127401986f9072217d409689191aca1eca2d3c3a302722324457876d095a12bc2588ca31b2a066c1ce81fb07610fde4818d3c877b12743d143b18df235340fa419b83fe1a140fa873f0be20ef209cc63f0b11028661583c10ab61db41d1839516ae28146698139112222240508a69166623ac49085a717fe17842a486270d3e0ec2050c13910be04e461584b107ba0a4c5ab8a050782156c3b68c250fa60e8c1ca84ad094a12bc1fb8c2b033600cc37c854306920d3437e85f50dba0964207809d0f6602842a981e318690fde1ce83f717f230c43f743b18762257a09cc8b50ab60f044818c2501361db409c8d40940b30945ab84b118560f042ad876d0fa60e541d184ad12822fe461887ef888634ca3e9c4ad095e12c40e586f90fdd156e2ad87d3078121f61558272904b0ce437e47d39a2a30922adc4ad0a4e0f0461583ab12060e9c5ab8adb15ca2b8c61888448783026c613855b184e1db41e088b50271156e25784ad094a175c3b68b57184a352c39e8bdf115e20f430186390fd110e639c8ca7153e19ba09ccb57096212b425784a513c2175c6158cd307460e5409c8543177e338c36e827b07ee0e741b0855b010a082c10b8272827330ac1d18395096212b425784a513c2175c5ab813914d230c46ba43f7824e36343424139872a2fe4669813887830fdc25884ad095e129461389e10eda026c5ab8cd30fa6269467983ff08022a2c2188425088614a453888a10a860f040fc87e911d2341c47d8577160e2b6c4438a0908711f4e61584ad0b7e0e9c5ab84b1095e129461389e10bae334c3b6809b0a52226c2a1887d0e7a30144578b9d0fa6209243ec4ad184e226c2948543184a22d43e948258c72180a3e9c4b1095a12bc25289e116ae30c46c3409b8b7621f404d475b8b4a362a25ec3870c4e1522251c5e91af5054e32f85ba82272694465409b8b7621b45ab8c2b013612c42568b950b76044c6138153184a30c46b7419b97f21be401985f506921ecc2128c331afa1f4c37e415387461fb466d8117017207ec2f88c151ada0e7208bc7eb0fda12746ca8a2c822730ac04d83a3172a16ec3b684ad1136129425784b116ae27846698a05022e16ec45a8c2b01360e9c5ab84b1095a12bc25289e1172a0fdc66983a30b761db444d875b19c612f45348b330ab6044c31384a31742066c0a98824897b026c61584b1095a12bc2528361073a049c342827b1b19045e25884ad095e12944f08c2b01360e8c44d85bb07ee2d5c29685430a7614d408b84b1095a12bc25284bd05160452502cc2519b6352c5ef892518ae0e1c3f48a8b0c4e15244cfc42514ba100a2f0ca1d070e17bc226899f1ab9066e0fa85e10b9607e40cd895e8947044c599892d124e32ec251882582aa0edc1638b790f6d156e5998a690a920e1c48d810d0ba6257c2ad8929125a249c6738d7e8eb72d5c66983a30eda2fe408b813986c20e74342873f02721edc3d780ef1afa07e4212821315f9045e53488eb1afa14940898d2a822b0a64139409b972a30ac2dd84ad095e2d5c2938115013612b42938c2b094a12bc2588b5713c2281204dcc2718c2045c2568527014230ac29485350a761db425284af09622d5c1d58c250fd6336c24e83590be21d6c60187b3104a026a08acb950b7612b444d84af16ae2e6408a84ad0a52150c2578b57075630943f587ed141a2fe424e8401084a1e8c3f687eb093a336c3b68a2d0be217846cb4b99896212b425784a5184e278429485430a4e2e542dd876d11362d5c5cc8c2716ae12c425684af094a278429485431136110c6188d869733309466d8b991b0e189c5118c19172531866138117120626941d382d107fe0554545849d18c20d6204dc6fd03c6026a502c9a5074e334c4d383ff1a1e10c450247a391c21e8a6cbc1591635365647087a29b0f35d46c38425080122563158894972b12c42798c2718f2345461241159206283461583ff080214a42938a8b084a150c1d38b95022a02ca6c9c231041d3646042820e9ac7358c6134d8f8db2309a2edc8b50bb536362a18bbf0dba086c10646d99a2a3092213c61f0c7a109a2d3cb3312422ca208ec6d90b4e06bc08e86029b1713444ef839893eb3db46138f611eea27d26c4ca890011361e52e89a51ae928364d28a0c9b0b113456d4d83818a032424b4d81934226a25f3d04d20762f9c4f84d7f8bca2f8c6524d0791d2341a6beccd31af72fe458d48f991c214922f0c5e111f135e63e587d303f135be6138d6f02aa31ca422c8b5108935de36d89789a0317ac0fa4a05822e22d42b38a0503f218dc45086e9140217ac6808ad0940b29c42f28a050dd132ce06480c70ace1ba465989a0849b3acc1268eb49aeb)))) (q (q (ReplayFast.packedGroup 6 0x210c53a436799ee30946b58c27086217ec1d0839f16da3302161c2a51189054e38384cf0e1904467ab8ec91c7e0aec15c872b1aae36ec1778c1d1aaa3a5c3a18c8d0e9630ac7df861116ae41540b08e93195e3b546498acb1bfe231415481110e661ce439e8e9f19b23b4416e8f5f0b463dec6a9874d0ea61d5448b81530be62a1c1f5863d1bea0d9c2fd83a1073e2db413d8268822330ac5ab8dff118a0aa47ab8ec91c7e0aec15c8d571b760bbc60e8d551d2e05847498caf1daa324c565872b0e8632343a58fbf0c224154653811116ae329c46282a914fe19844508a710fd104466cd8bdf19d23a7c66c8ed105ba3d7c2d18f7b1aa61d343a9875502a617cc5438c730f5e1ec41f581870c7a18dc24e826513060b0c0884d9b9eae38fc15d82b91aae36ec1778c1d1aaa3a5c0b08e93195e3b546498acb0e561d0c646874b18563efc728861116ae41540e182d1184e3db430a8e031ef21d447c78fa908da354c3aa815305ba3b4466c8e9f0c8208647598ebd0b6a2ab47448e631cca24ac4ac862b11ae35e41c38d9a922f29fc3308a3b1c0229c431e897903f235c45e88bd917920b0c5f8826503ea32a42f589170dc607944db4d9b8ace1a9a0a9cfe9210230ac7df8c2702a6380c6ac8fa91f723ecc7e58fc71b35380e18a839508262fb4192c32506a1380653f84850882287c2b34dff984a2f7c39e88bb0c821b3413d8d3904d21dcc0b4816d17d6249454f839d0a020eec51d8dfd951617ea6fdc39517d937e62f587ae9bef2f7c39e88bb0c8206bc28586e49b373f847ee8bc51b35142e37885670de61ccc2858ca69beb309c24e89909ae329743308d709be7309c49a899095332a5c54c4df189b631026f7c93d174137b619089909bd72f7c4808c049bd318f42204de791f623a435f4991984e240c4c84c49984e240c4c88933093a099439c8ba493df30945ef864111761cf44f741a7835231240d34de5983a35526f1cf8d1ab137865b686549bbf3d7c6e444b18eda12c26ebcdd71d79101e20984069bbb295c37c4ddb8ace161c35a4dc39176370a269c5e50dd10a5e2698537052d37661558272852f107c14b86aa8b1316240fa411d984a1db4457873d0239375e3098e9e9bab2ccc6544dcb9b961662579cb3312a11fee5b682688487361c579858282c336ec71f8dcf14660e620a0c161028108fe3fd8578847b0c5411e8243047e36726e9c0330699319e06580c5019229ba120cc67184908fe7598eb5048208fc1934dab964a36ac58f4dd19812373649a8b1e931f11ac81f427784ee09ca1c6c98f071a16646938dcb99661c32651c7db19452de67ab8c271eda18545bc4af395e6309a4cccf811f0626646ad4af384ca23fc3854aef8bce2bba1c8c3910d5d203618a8c2684d72034177826b1b751e666ac879915e537267ba86309b8f0a741394dc596c2133c75e4dc38e6e31ca68fc03b1a3d273e40682ef139e36ea6c0c2650c8d2ea624e8ba889673b54649449b9b02159c259429188320a4223dc44b093611ea67ac13319e9370601d89da9b7f0a345924dbd84f620626dcce6d1aa90d1e1a383489b6f0994592414582d2051209dc377027536d60938aa09b6710f47324db189aa11ea6d7c32113b518c67c58d5886ab00ec59f434786aa0d1a30bc6310c2d36b616487e89b570c8426d89da9b4b3af46d24da9871208c26d3cc09163d0d8618c83609b4b3dd476882dd1ebd368e2e987ee9b432c8c66a8b268e532ccc3948cd51645338e4908ce284130824636820a83a3103c20c8bf703a20a2c0d54d9f89a23a4a6cecbf706a12ab66e78a330ad12aa65568aa90a49366e18788410f29366645a8bc09967134430646458f3e2c7a229c63519650c46188864508a5365e7b08f749b1b187c6c5c5e50b0309942c04d879266127439c8c149b0721047af8fdd1eea3f1c6b6cf8b1ab23eca343c6ed0d0e1ba26b2c8eb1969357641e89089a9b09ec0b181aa850300141404d279cc639940f382131af12d867498b6093d309ec4f44b619d3a2d847538d269a973b4416e407380e619f26a0c03906fa0d32699cdbb1b9e28cc3834d2b89b632a21a7c31517ee289c1a74519862a1462687c90506e10a461488c649a17054c6ac435186a2313c1a74bcb966229d42268bcb15b12e8e29a8a268b3b16742cc490992e22e8a38fc78f166e242438f4a999532129a43ec27b10f9338e6718b5519aa1ca2671cb550b09330613d826899471cec5d24287942207d42f68286957723ac5998aba96932d241ce47158e2a1cbc3374c61977e1ff2629c637076500ae018802a986700c433c4c0384fa195252cca59125229525cccbbd177230da3adc431139e0e741ff46db8bca1b5436d875a8c4307d4283c63d0c4114062f286cb0d9e1d6a162c2c50c2a1c4221bcc271ac617cc5438c52864b028c04e835b0132140421b83250a0d2e5629a86dc95771c8c55d4b798e1e1c4246ec8dd15f12bf661283ed0c722a7e5ef8b9d180928ee06083870c6e1212502ca231365276e20d834892fb23a455d4475880611d460c445d893a1172128ceb304a23ad2035c26700d609a245bc8b70011257e2128a691a16267a370cc270be6330454386e10cb6268a370c6370dc12466002856691eb02540fb48df8ba21fbe377857c858723d4161456183ea07ec2b047d38c86) (q (ReplayFast.packedGroup 6 0x1e54322c8410bf33f74284cfbf1f8d140e586865301ea21b227fc3151715096e6f88291062a350420985411b360d4401f809d06f20ddc1188a9f052631b459686ae829b152454c861f0a11043e1c387e91bce07e2031c1110cbe018a085c10f119e042c35b413d916a10da031c13d02222d5c322816904c205b41ce85f904b6018c088813d0c8a17e412d816d02d20e743b68b57062a10c45c980a10bf6104c6048bd71b4e37c449e8d410eda22d449d895e80c7309c50685fb014613fc281814d10be21dc6138a0d0bf62a2c481876d19a6216c1908a57075e28e45d081fd012e17c41c381f50aba127c39c806290b717ec5458c27120602846c3885b1721217e0888c27141a17ec5458903027a1db45ab8b1f0bee32140508b9110b7309c06080c50bd21a2c2bd885f10b52e466698d7d070e2dee2ae882892bf334c5c8493b9b1a35a212dcb57116a257c45a816d02d20e7412d8b7b116a1db45ab8c0914ba283453f8df10bee309c4508a711a8224ea5bdc5fb151629c4450876d16ae0c5470180a116f6136c26a8df110d22f2a5bdcd411275257e6b784271a0124ee6698b9103f2001454f45f98c8a05b40b4839d02222d5c2fc8d6302222d5c54a88b50a0e30245f98bff12763404701841d0ca63124285486d977e35f2322c13d02221db45ab864510da219443f8df10bee17e413d86551ade257c088876d0c8a21fc6f88b5710da04f42fc827b0caa35bc2fb8d4110ca297453f8e050a1e29c401f8d9b19a6104c5c8495f9c061e266a08cd31ae60e1c5c88cb9083a34fc1a886ed0ace0dfc3f48de68bf304443b6887f0bee37c45ab8b1f10da18ac3f187e116f62f442fc810d184e1e244af8d87161a03440fa81930d420e1c36281588f13380c6698c491a85191609e811116ae191409e87890221191613d8655116a109c68083151c0a380c32282e3862a044445a816104f62d5c6698d7305c621a45c88d4109b613545e542e3a1020b8a5e5ccd31ae60e1c3ff8d750a921fa42a180850af204d410342e396ae334c7d483151d1236ec1778c1d1aaa3a442da8111116a38fc15d82b91aae3a5c657872b0e861db46f88a5b14d635044448b91062a3504744841d05c60d4481483770a7e148438242e38a363fa418a86151eae40e43088b5720aa1074532835106c63db47df82e317be1cf46c48bca9ae703146b94b91870e15246bd80850c4e150c5c881f9000a1482702cb57116a302453f8d71114229c439c87e9194d361e1ca82ce9ac72a5445a850718122fcc5ff8d630ca610742b28c27132217cc6c34d638d921b042858a1f076534066138d6318e71ce46394c49977e2fe214ac29505b927ee15282728f1309ec54a8c0910ee19543c485070c562d5c1fd8bbf1892334c4fd8e0317f21a640f788e11a011e265ab827b152a21dc3b68971181219543c481c30ace194c322c41d064904f65ab8111184a2f7c322411d8eda30944578925121637ac39e8bdf023a24243f5879f145a18e43138aaf163e03343668863027a1ada322c76d184a22bc492811d10fe1912700cb3311d62ac2088c11102c609ec0e4826e9bff14fc22b85289bdb09ec137445d984e240c22e4d9b96ae2c7c6f88321069133d63208bdf13421b944e287e9194e2b6c39a8be391f6159a5c5c39508262e2a54fc54d0a820142335c6670cd607d252cc639143528ee13d826e93eb2a2c652493b91aa01544c8491794fe29623c4c321062a2642192c3250805170e4b88a9e8a0318dc35344298c7a10a2158cadf089a17bc532854883df159c5f1856a8223044415881ee86cf14fc49d42b198562d5c43a8dd50b8507be0888c2b16ae07bc660877302d205b41ce83c515e507be1588fe91d9238fc15d82b90e56355c6dd82ef183a355474b8743191a4204308905502c23a4c6578ed519260bfc280836703de29a44e08a3a83df3a2426785b51d7a3b4416e8b69178e334c0f790291fd242047df8a8b150e3db47bc874d13ee354c3a98cf5184e30ac7db8fa9072a2fb20f7c78911d62ccc5dd8d07196a159c220863d0c6e245c3f486470ba607ba3c4c78917b2230c6cd4789a0523efc30890551bee1e2474f89170b0a18347b6870d1ef216643a689f713ea354c6ac87531f7233d26cdca7112f107be0f7857c99eb1d547e585af1fc22f145484bc784f630ac67a8bc69a7305a41ce4a91a07240a428d871e86cf2a4432d88c5122e30141548739076e0d9c6534c05997623740fa49f99186362248bc7691976237413247898c7a2ec42208a1f0a1514065488c2517be1cf46f58c05117619040e18ca70d9a34e43c4865b0a0216023c4c567184a22ec3208a690dca1ba45448a7913f217940fc862711d61e245dd89f28563245c67b8661125223746698dd5056238025e3c8c504d2085c0b4816d073a327a524c4570a5128ee6698387178d245e6128bdf198223143b982a90c8e25c44928a4918ad210e26885b4822330ac08885c3022200ec5ab841b10ea32a426d8dc1068e37b22b2c3150ac91c1e0b6839c8b87106c60d8a3502da0e741d288d51bd9168e1d0839f16da170a1b3c7b7030e1402158c63d04c907ae0638a3a822304440f5873d19ee30920f5c11118560d9c5ab8111058630945ef82c3184a329c13d826904da1dcc1548ca9124a25c44848c570c7229cc53e82b103d6) (ReplayFast.packedGroup 6 0x1b6c2c0425b81de03c412a423196ae191c2138154845f309409c822f0fd632ec394422f984a2f7c117873b012d08be612813919761ca20abc395082e23520aac7750eee3012023c00702222d5c02386650cd230143ba88850c8d011e003804719c604420a0c27b16da1952023c00716ae04440238728812f30943208b10808f04441178c091fd2001c5ff8bf31eda309c71f82bb05721cac6ab8dbb05de30746aa8e970e8618445ab9055124e24b404b8141195a28b466288631d12309474f8a8d191a3b5467c8c931da20bfc16e8b691ef21d344fb8d530ea6055c7df875502aa133c1908a6903fa187c28782310bb218545bb81651ebe011c7ba81611f1618346ac870d1f7216641a781b882ab07d40aa8ca714d21ffc6d187e882af33b4534825b11d632ec30f850f107e174c4a5851d194e15e455c8157176a0e1c145414196ae0444003822f012e24b44938ced17fe33545f9842703ea0b8c0a0811110d208ba0a0c25b087229a43ff8da318560e1c0fc88fb09522f8464f814102ca36f221ccced125a249c0fa825b184a310c39d8aa5194d0d3e38787111f690c964a786a084b7054428e825b0ba615f2171c72f194e060c3374151994e05442bc42bd94d2113450e8a79133a1474112844c851726dc2b388fb15d21afa118cc2b028237fa08ec53f0a51025e496892718123fa45ff8cd517e63db46138e3f05760ae43958d571b760bbc60e8d551d2e1d0c82a811d012e32b45168cc510c621ac74f8a8d191a3b5467c8c931da20bfc16e8b691ef21d344fb8d530ea608c46158a690c22187c287883f1ad218545bb8f5f1eea3e2c6ac8fb90eae06e47d98fa9072a1f7c1d38971070e332c285423183ea160439c8ca70f6e03bc12d4097925a249c5ff8bf30462109c0fa8739194e19bc09a818318562ffc5f98a6911d610e428e8adf0f2a174c2be86b5012e0a4c04284a70a82081a12dc51d0fd2189c41f4231925a249c53486530a0e07d439c8ca70de61bc4276850a845f001c3248110800f001c6154029863e00a2037c07b00dd07b639d8d6a812318fc4664073812201ca0e8c5f91081072e5368b7c8383329c56d8be10b1506e684086ae829b058c63c40a395d6166204ec3150836339a031cba1051900a60b28d34800f018c0888b570eda07040e581b9000e00ec0148099051e1bf40d584db024e368419087e5074902666048935163d00a66138063000e06e40e08111005200ec3b68c091be22cfa014c41b062a0d441ad8402800f018c088876d16ae00a45918b1f03da2ffc04c899107ee309448184db038a07245ab84fd09ca0c541b183510832103c118822d045e0e9c2a9864315b6146450981d9000e17ba04cc11100522d5c3b68b1f18122c8c26d8c2709fe018c0dc81cb038202640148ba10222309c18a8b570eda2c7c60483fb155e0c9204cc65f184e136c18a8c09013221dc434887d0f11026626d86fd184e0c5461288af104a096c19c84028053053461383f7184a044450689030642018c0e281c916ae334c0148111029a309c5ab806319a6070420e841310b6031443e884480530d4404e8029013a30946138903038a07245ab84d708062a2c051809918be08c40e8402980520a442018a8b0146317c29081d1870e1574116414d80c60534190836306a225b427284fd038a0724207841907ee30944818231045a1f4c117414d8222197c54c8f6d0a0605347f4806309ca13f419081c5037207240e581c102222d5c20e84130832103c4f88bf317fe2c0c3818825184a08c41168fbf0aa6074409a8a5b00c6139427e823d21023ea47f48dbb05de30746aa8e891d22146c30a8e3f05760ae46ab8e9703823d5c81c86110e56415426a8c4f20520af41a78cc5051619541714a5b826615e437e851d007e21a42be49f19eda18547ab8e3f05760ae43958d571b760bbc60e8d551d2e1d0c7448e91195e1d243a5875108263ea4236840f083210745ab851b00c6139427e81c5037207240e581c102221db481c861120aa37c452d86fd067227c4457873d1a7a329c4828a9706e210c46ba49f1984a3a7c67c82311dae08b46498fbf0aa62b2c3aa81d11ef204cc7c790291aa616bc7db878f1f963f845e28b37207e41342d689f121012a6619083510a060d6c0a684028fa70e9c3e941418742050245bc8af10bf1f644434053844e014c1164825915e34f412d8d0e8e070cdc412425b951610c467a414d96ae334c03184fd03720704088876d181228fc49e893f1952291c6f88b2b16621bf401f86b1012e053412d8c2510fa37da358cbd9116d140e19081110d6204443b68b571812294451f8503161a104c01f8d9a8d63197c192c11116ae0c941a8835b080505061ce845702810c9620e84130a05025e1c385ef11121c0c35840639856044454c888500c6044454c8b57064a217c604876d10fe21dc5c5831f06360a0c6698afd0caa05a45b6839d012e1bfa5c5c283083610041d0839f16da334c4fd8afc965b356c087432580c6044454c8c0908362d5c18a8ce706492a66088876d1be2018c01d8b571b5e2c7a031c063185528e667f834c92bf3af4384493b9bae3362436c41d069200cc1ce80a090bf309c09e88b518e51abe7e686ae90b7334c1c385490c4e187c537873909391e561c387e90c4e27ca290cda90a411abe7f08bc5061e))) (q (q (ReplayFast.packedGroup 6 0x1c242cb8e89087107466128e9f0ab225045fc81c51eda3efc30a8f571c7e0aec15c8dbb05de16ac27c8e510616155474b81611d263ab430382dd0aba2b2c7bc8f8f0b163f2c7f0800b0e8617e43a7846d0eaa2f1418784f709c608f423f82472052078c59b8d3303a21c246ef8fb28d7f0c546fd84130d7d154629a862c82a70554604815289f7001c27d855108c61d222d1cbbf1af5154627184f70e9205a413d8dc7048d13ee0aa8c090db5128e0b18a2e89371fa44ca4347969210020aac155068e2d5c3b6864682ab2d5c0aa834717de1dcc32343bd8a82020410543638836126a1a3c36302aa0ef40aa8363000e1db401d841b068e136c27d43bd984e00ec5ab8dab077a21e4214436382aa2d5c251815508362fbc18a835102d205b41ad83628947309c5f7877302d205b458f839d0b1d126e18a835106b6168c2054363873a102a129c551172905560aa825304f60d8c3b9826886c72d5c323425396ae1db432341c984f61dcc1344155800e120c36d84a316ae001c0e484a30db6197c5ab8007062a13e43b688b5113605541b18a870e1a31a41a88a71184a10744a08d7a82ab18440038fbf09f2226c7d48f571c7e0aec15c800b1b760bbc2d584a319be155474b874302c23a4c75686070bf2185472884f709c6091c0f18aad052202c41248ebd0aba2b2c3a7846d0eaa11fc8148b570db61db458f88b51466373c84090551eda3de47c7858b1f963f8417e82530c22001c7df84f911363ea47ab8e3f05760ae40058dbb05de16ac2518cdf0aaa3a5c3a181611d263ab430385f90c2a394427b84e3048e078c55682910162092475e855d15961d3c236875508fe40a47bc8f8f0b163f2c7f082fd0db622d43b68a331b9e420482a81551fd22f1459b89e710823f747e38fb30c623dd47af87090b2e0d8474442539d3e34cc3848f5f1eea18c47d98fc71fba0c3459b89e703a20c147f48719127a24fc5bc859d0fae3a220e4cc2704a630944a087db0ab22fe40e2ca8716ae1db41f488450c8631a40e481c5044d094e543865f0272094c458864118d6127424d872d8fd61c5c396866e8faf32b463a43618fb231d20aacb57116a20943b68b1f127a216c1b081548e1b17cc45d8be48947001c431885d08c212045ab886b0eda2c7c27d870d184e32142518385984a0a941c281408e1b1db458f84630e921c3449e8a47115e1f5c5ee88ee90c721740038863184e2d5c44d886b10da128c612486d84f627ec1d4870782d21c1a251c76d163e24e44998321027222bc08b849d1b7e07fc39b866f09b6305438b8aa710da128a435c16310f9218e42e800716ae138c27b81110eda2c7c13d82471b8e05a43a4839d127a291c2df83a9074e309445788ef10b521760038483000e33040b4816d073a123c2df4247862a0a441238a271b391f5e5958b3108c632843b6893f14ba04443e6870d03fa22bc5168bd11a621cdc444866f0bde2aac55387d7094d216e3b6893f027222bc5168bd11b6e34c40ff873716622cac4448a4f0cde17bc5558aa70f09213e5ef890315a120fe7448e910b6a3712417cfcd1fc120965ee8d8883c7398c0f18e648fcb112c29f884e81473a242cb8d031a5e028a3efcbdd105d1f6e2a0884e8fa7288c50b42478aa214d42964245848e09145134795812a148a1dec775077a0a323c4c0c701822c6a09cc6650271094e58f87750f460a34557813884933acc75a8253049111fe2258db10a7e11fc296475f864e0f223adcdb31cc51d4e0b48db48e97411c57390488e57398c6bc8e6488732efc5ab862b0e561494470809b087209945d585870bd635a40ac8d7a8e930444218872f873a17ea395c41d0d7e267a38ac7230cfd1c462f287b28e1b309415281110e070e143e646db8db630aa37ecd6106a11b6e0038483091e1abc0b68169073a149a35fc35b06a10746840861903a240b2357c27b04d11a960fc83870d4d054e00384831856123c0a945e38cd202d42f14671817202d46a4463b8fc21c5217fc74905fd187664682fe8bf31d243a543ef991a1d2a180c3ef06010be61f782f88b87354c3a945999aa63ee22c5cd531f6d0b4e1698d5685730ae46ab455d9dae324a2aace6f1aa906c60d88c288a432b14615451f97a2275a28cc9a71b29143e05a8d0c8a171564640450398c6309a27fc0b50a3d13f60638ba689db0a4c44f44e58642250a148c4d70521026e3ed809a8873187431d4427912a30a21b0c4db18810d3e3f5873b0ebd0b8e49d8b6085bb33645b042bd830e0f4a0aac16d06c1054e13d852707420e7c3fd411182da3512023c1530b31001e0888047110a2d5c0888007008e19c40aa8646808f04440038ce3008d0ac661287ed0c7e22bc1f6428b85063782023c0471855096e2f286e2846301dc103422f80ee15520b2cbdf0b85011e088804710fe011c5ab8111000e21e4323404796ae04440038047184e08bc1188c0919aa109c16e81ff05c60a2c0ff80bf016e04440038bff17e630245ab804710ba096c0b2872884b71a944448b3314d2055c45181ef0a920ac41c3825b0bdd0a2e0ab828b0e520c841e2875b07420e7c5b6428b84622ffc66a8bf316ae0b8c05f80b7069e2b8c28e828b0c4e07e415e88a90f4e35fa1a7c739194d0b7665d8c7118090a2e53486b90a92174c1c3416586420f143ad839d02ca) (ReplayFast.packedGroup 6 0x2576217840283ab2f7c68a834f0c8222c405983b5120a28440ea8641138a2f7c4ae87e919320eea4cec63d141d264656f8ae11b59253e4828903057d252e6128559028e089a4a1cb5b1a9524ee26385d6924316ac3288db8923f1c6c55848ef9162170228ac2330a29239621883fe8a2b04c428a48cd82f60aac55e48c19d7a157245ecadb199a2b5a0afcae502be15e2454c86910ce2c7a451c0c30e460e32440c881110a2c7a143c8b1050d1fce3f98c24913f33cc66748959f1e170a43ecdbb1b9e34cc5198d030c26028a43dc04b000d21b63028f5690c70a3c585485d925e16c62d8875a90b710c42fd484f88361002140c3191ba5060e4a9818312b236e20c1cec10502060a412c64114291e8e3d18b1a903f35cc0fc47f1984e3db430a8dc88fa30e1c3e885ee8fb722bc3b687468faf29f45ee88bd00111e8e47287848ed70a3c4ee430184f609a20c1cec112a616c40c142c186020b023a3c88d1a611c5e604867b122d1c2e411883c8dfb150c2944331984a22bc3ec83308083012c02046e1a10214a429f8a90879f309c54383ce8d532efc35446db984e240c543870a8d7f17cc08d46a98c52281206bc0d501ae2faa353c0c31ae50c367ee830c8d4b2cf456f8ab88d470a8c6f6469791121aca311c8b51bf1186e5e487468c332da47bc46079fbe0c32198cc250e6220e4198417d82fa1b322dec6cd030a07e22bdc16f17dd1546457876b0bd616f2287c823123d138e0b58684894b0e9c16e4161899e1c243068c3102c112063138a2313e511fe0fa871d15611186141827288bf208c0fa85f1115e16f21fcc8e115f10bc618e82f0871b1f6446b880e86a7246c1a943098a8614a20d7c73d035d0be617c8308870b1cf4427433b894a319a10ccf570c62378c7c08f83071a1c3a0c1c1e71b7105566698a7f194e35cc45087e8809329fc67a404196ae01041fc80490e51020e08681f88093001c0208921184e13e40aa8927010630941fc8cd516ae012445a818301063094003804100920fe41b187e5116a197c10c8483128108665348e010e2e0cea0c1ccbb142218f410c848306c61f944758941196a38040c18387094e1a644a4861b021d0cee6b98d7a8093001c0208083184a0d8c475845f00822484613815507f230240038083184a323c190804908c212041c2404983fe309c21885590b7e0e74201804906760dc222fca69197607f430f8525128211840a0433188be32fc46043258f8e1f2461b4219821a134a0a5c50f0a91020e0aa83f900822ccc5ab887f110a020c048847f1b41020e0aa83f9000e01045ab872918120d8c13d8877110a21fc4348cd511d62ccc5ab83211242309c27b84f909c60c94208864110c21564041839f07422db43f8821905320cc4190854312822e5c3e6862313b2052c65d4331993a083429d8550864b249c4758a69027232ec39b866f182a1edc09a871701de0e1c3c2850f06490a1e3208a87019e0a1a0a5c5f50295020e475805510520cc420f8c9d0106364a287c543196d13ee31486390d4d0fe600383f888ff24b44938baa87f309ec21c834686c7226c65082dc868f123c241852682a7328429440e5862a2e4a020c04102a605540728c09068e2fcc5ff800708360d8c612855905ba11fa1a3c04102a605540728c09068d0d8e18a86fc868f106c3868c27062a0d441ad8402822f0a0c0b18dd8808305540728c0902a62d5c003811700823094436846109020e1211ec25d0615045e08b8463100d045e014828f083600ec1a3839d07f1010609c8c09013a309c66a88af047a01040ff8463093a226c3d18aaf03ea17c40ac8833070e1aa427d404182720a3c604841b013a335401d836319aa04e4457823d184e302443d87eb022e127405c81fb0be2143c1ce81590f5e20cc202881f10261a8c34b8a8b00821a921b1c36307f2100227dc6a30a910fe62028a5700ee1bfc07380e086c70274457823d184e106c1d08a571b82100c26d8a8b1b42127439b866f0f5e1c5c4b38d5081cb054c5ab836307f2054c141841b0076001c2e388c5087205b427d87cd00ee1bfc07280e089f7054c1418439000e123c29343f9984e2a1c14185c7118a130c21c87730552163c2f988110dc2046a0e8cf8f0b1507267df8718838b0e54209840082a7001c241800707f230942ac815303a2072416e8c2712822fe40e2447f8cbe309c5438b57038a17cc45a88f717f21b8c3458bb5179d07266128559184e2a1c5ab81c904f6128c2f9847f08c209a421c8b6d118a20a415483eb0c8618dc2d0867d10222fe4042857f0af630644fe868a88ff309413d83a908730e7c1d087fa87f3054c68a8c26848f0e741d441d1800e120c1fc815503a2054c5ab824687f33094436800685bb0e541fc424782723354442886b115e309c2f98a871b86209c5d4423d984e17a448d87af0e6e2f0a0e8c007198205a40b6839d091e149a0a9c00709061b6c0a986bf1f523fa400384fb0c2241540e881530d7e3ea47ab8e3f05760ae40058dbb05de16ac00384f91ca20c2c2aa8e970e8613ec0b08e931d5a181c2fc86150e1a3db43a8846d062a1b6c84088b51fd228cc6e784e309ee184482a829108fe091c7df90290162078c3aa8249155a16bc75e855d15963de47c7858b1f963f845e28b370c3240b44208fdd1f8e3ecc3188f751ebe)) (q (ReplayFast.packedGroup 6 0x2a1c477417382e60c8c37c4c6797c2327a631c5e50f820e0a327c2a709de193a27dc8d7070e13ec0fc4b2785520aac4924a1b97c21b72181c6391446286a135c2b905a60bac1358e50806300c41814b218ec630245904a398c822f7c51c45cf8b9e24f459345cf8b9e32a2355c6ab184d317e7ab8cd098a3190453f88b10cf61b924aec31512b9313e2018b2395162342355cb55093a2c8a144c2890d55306e0b68c1a98930e1c47b89a515d1251e2638c4887db30941f6863917be1cf44a3883d03f21fa447d8adc98930c5c4f04af981022be252dc31d14b5310618e8d109873119c1ce4805981220123fbc725166a1fda114c6430c8208a2505ca0b03ed30865ab864c8b8f2db42e34c1d96aa2c7a1d7c315075d30665f28c24839321040e48fde819f19040674519926614620a9cc2b02a614aa60ac76d15a9303e3ae8ad4980b09ec1394b4197c20f2a331ca6917762d04448866297f717cc5b283b697cf00fc35b4bdd82ce265a08ec11d1855053e0a7811f0d992f3e60c82e706912bc60198af0925f133c4978c248e0b14fc3824bcb8cc229fc2204bc383ea17ac4194ba9852622341344675961619d2169c2d31cc60ae415d8e3f18fe399216ac03f05a91b863708c2a8a1f02dc2874a59862a29623f3cc090fcd1e8e6148a690f452b164d28d7086070044562429586060a52451c0cb1145245e4d2891695772efc55d45e38172178a22ec0b508b92b5e0b78ad69057197c41549f393e630aa49dc317127502464d5809085bb0b74615436386c630aa129c25318551aa63548c288fb71f643ed46b196c61ac21b0c8b106c11e26064878891bb269c46e4aa188c62a820dec321037928165028c28922b0cac48a47e58fca30aa09cc9ab0271141e4d585068b2b10942ca4921924237925d3c31d0389007600e801903cd2e86011801f03cd0a1e14381f4972b1d742c847a580761e9234bc6f10d2d2e463f481f911f62c3a3cac13f153230943ca804297170b9c16c83090a4923665ef88d896fb2ed45dd8c3696ef2cd41fe4b618c860faa5adc45111312cfe8148b3e968b03245a24b3fa05a2cfa5a4c0c9018a2d5c6284b458ace07e431b86e68ceb09ec68480508adf17ac33a856e8bbf177c0fc4b3fa072146c5f34b3d8652351a22ecc2716aa117238bc9a50e2d2cb65ef8639016525a65968c268413337461241bd920a25a432b419d833a06f4345407f80fe082241bcc25106e1f643f94b1196aa24d46104b0b84f615322b8cb330ae12bfe6dc86511bc92bf613e854117f52be62a08aec89232d5c24843a7874e149a4e0ca611381260e5b2898295d718447d54295852a352a574ca7b093d28e653f83b487ab0e441ea46018c0228e2573cc27027e07dc19382f306e5151e26380190036151a287c7390a1d2b86093824504192b5e3b98ad596ae32a21dfc1f3077e2b165498bae955b3a445468ead12a50e165b28384955718ac52e86b28f1b309c53d893512061aea171ca8b14fe101214ac2ef05d639646dc8e930ad20b8c14a45d58baa2d143c64aa5985614fc2258528890329a4240482594fe209241fc32716711c264818d368b2f309c4818a870d75134613e8a28852b0bbc1758e591b720c2c268883f1d12165c14a8d2f0e11278e26389e29533006400d801d0085285e1d38559184a190450b4a91951610c44504a7d951e300a52dc81b098e12da016c329005a30aa415c8b5105528be1ac8c04923f269461c402d805a1144279817b097e12da327c42f0aae193a472c39d11c9217e458885e805b00b461545e191d233f21f2c42b0815075659a8a1482ef11b43aa402d945e05dc32f81d5111e237c54383e508ce2cd42f0802c87cb28bc0bb8a87111e197c46f83e5166a178221fc61f170105de0bb89a5145e197c0ea888f11be29fc1f28467166a00b21f2cb3507c905de59a8a2f03aa197c49d846714b6223c46f8a15005a2a2c20185fb09b20e74087804d06fe10fa016ca15070e25e41d983a70c6e07e448f88e902ee00b41ce4a5b966a17821f2ca15070e25e41d983a70c6e296a0eacd15127628bc22d846707ca29fc0ea43e5869e197c44788df07ca29f448281d515163384026839d07fd29f65ef89d115aa1a7a0eac34f09e60f9459a81d494b71b742a183fc94b3106c1ce8b92848b0ddc1be8244949f28942234a2f945e13cc59a8a7f134a07545ea8c24945f28bc2798b350836100c54581d517aa3092517c3a31a21285e4e283ba942b1c845728578855b2f7c1c38a59021d092e14d82ac848b092c1224a05934a2ed45108caa93fb25fc3dd49d197be156a48fc7e907fa15e44148721074e1a7a2f0c3e50e36223c32f88df0bc215e44e68c3f0fd11a7e1c3869f03f10f96447865f11be0d642e4857d0dda1fa448f8aff13a2272c1f2491f93a627341f24097984a28b404b43fd8fd22adc68383fc8bc3341c2f0872115ca2ada2f0c65f0bc207e42e48c3f06b2272c48f45e1911e17823f3cbd10fcd086e10d820c8d03223c607462182f612da022c04506d9183e340860e849f0d64310424b849e092c0fb49f78a9612da4f9c45b04a51b4e36686d319b63092016c9f3070e309419483b30c8618dc02d81f9046608d400281f7005927ce3908ae5156927c6320838711f62f7c50d49e798122f4452a49dd86fe043a4ebc5c90af9) (ReplayFast.packedGroup 6 0x30a430887550c2a3db46158cc306663de47c7858b1f963f845e2830f062a10c419f8c2b111e0a4c0ff812708ce138c09081ab0eda203c39f88b516ae34a433887af19a60db219fc33f11ca267c53f89a5000e295219fc4c70c22420408e84b72052012c28d8b3715e221047ee8fc71f66342c48b833f08010db61ac8d768437131c61483151856223444782930746313464d83a11a7607cc2a5812709c604843b6821b096e06ac39f88b516ae150c0258d290f6e0b9c3e583870f090cce18a8acb1eae245c6a381111a7227ea119cc27062a10c461583950826102a0adcf6d184e18543a840999fd202646148a5d184a322461588911112330c447829314fe26946048a5502b60e841cf8de082b730a45068c27086229fc49f893d181222e40ad8321184a08cc1d4834706d908ce6148a0d184e10c453f893f127a302445c815b0642269452e8007023a16fc2948b9317c2150c1e98c29134a2d5c43d82e7066621541b88a1d04650f4e0de84a9133a288450e85ef158a29d42268b4702a10db62438656846724146c2400798522834613843114fe24fc49e8c091172056c19089a5184a0f4c5108a1d0bde29d42268b47194e1cfc1198c2708620c845f08adb120a06f41b884ad000e0ccc5c94233993e20a457b8ab9046608d4173832710f60db21e9cc29127a30244d28a7f17620ecc1468ac50daa1b5c43585b881e7309c07980950ebd056e2fa804f16ae322c45a876d176616043e88bb0813330946158c891fd20d8c16e8099184a30ac1ca889b08ca01bc40d854b1a7637cc7f44099813230ac1ca841301c9026653f8be1184e0264285890316aa328c3ba878d15b61a4c2f3815b07a52d8e45a8c0117b22d8c6c44d1d929a043a578d0390f1e2bc2686c2a502de09ca644ccf71849219e49a8c8890cb08bc52b404198523434020421b985614a436e8c9b04360e7234dcc2518560a4c67789fb19ee05a40b6839d10ce2964613468990ca38fc34d8ccf05d60bbc6dd825d1b9e223c3448c27052630ac1348a3502da296234dc8651c7e223c0b18cc08d13219471f888f0d12219471f877d1cca36e44478a3302c634746dd82ef05d605c44c98dce8d13333c175825d05de373c6dd869b0d1223dc2688c249a3b38fc447869b0d12058c35188f71849343e1548d1c90cb24841778dbb0d361a246158d0f04ba373c62c8c271a3e21941cf83a10282218268fc31508362e4a62cc92104ba373c1778dbb18561a2434d8c59073e0e840a088f7184931664338c5911ee3092433cb5f10d2219c2c78b1e9a1f30ac12e8dcf05de36ec5f78cf702d205b46128a59184e23de2f988bb11ed1bae2f986ea9a1b0b9c2924d0188360c5467343c382c60f0a62cc92104ba30c46e741038206316233bc771127e19da67fc16f04d1333e7288651199d33f655684b299db2a344a98eab18063a723fdc27b0ff5338621288d4994702e405a8ca299bb0a7413b44dd89ba139c61a4067825a019c10640518032008402843b1876218322fec73f0bfa1eba403c76d1812308a361c9010d85140e613890316ca140a26bc28509ae31ea231c463100d1d3e29f844b0db91d363a6874f1a2e3de24c1c903130523fe6138a8111fe24c435d4c1396ca304a185c2ef061523de32086eb950e1baa451c88d0c562efc451472f80521cba0cecc2711ee067435d849f0746163a332c6690cca2eaa66dcb570eda34aa473c8e715c63272120c2411a952dce4d28b7299b3302463f4ccf9cb236e2410c431070a309a21fca5d0cce10fa40ec81d10421eba55bcc0917a231fa507c45b161d11262b3844891e70a641538c3490ab30a44d284a690a329ec47e8a0e831b1c8c0c6885510a229d455b40cf817222ec28f8a7f019d236e47988db0d8532365af8dcc98db3aac7604571925215c2034cb3300d12fd653d88ca8b8322ec2e04ad996ae2b624fec75913f92f065af8bc08b3b3a24267859c8d7318ac35c4b879a4a2e1c646466397ea198a304cb570c1122f63f488bc937b302463f8a9507f631b21f1cb3507c522761908317163d096e3f4899104b506a64d2889d185101a601d84db1379019e03380690351153626d84c71951151e2a684c70a8e04ec0fb421b8d0a049c10d489d937e227211bc2371849072e5f9889103951a3e078868e999b1d8c6984ccb94fe2362663c1f911ae18e441a4cbf96de0a343a34c9196ae1f9a4decc910691188e3998622933b26f44ce49879162261a123c247185532e6209813b0ce932de35387ad0f521fa465344f98f5a1ea46534045984e0c9c27c8045141532d609c86ac839f008c00f812d039e3532280c6270a0132ae66981f899470a3404c434989b600ec1a44b4b96962cac6544805926a2012503ca07161d32863798a790dc9327655c8cc71569326645a86a699271dd465142df85be0d4245ccbd911722d4c6c44c8f86ee0df40284c5596ae334a098c13118a902665aa8098991b1d8c3404c818266347a63fc76d16ae2c7a63ccbe10db931de25f84f3096d14063768a230a0131c65f086dc9233032406280cb17be1a7a2ecc91903ed074e2ec8c77034500e601c81d298db1f8c5e84b3f95161904608485988b6251a041cc690105203e5f08526887b05740c2880e84a339947318eb31d6a094442c843c95e340fc59f403d80662bc401e81a48647))))) (q (q (q (ReplayFast.packedGroup 6 0x5d674a874307de17e47648aad07d23b24615854502ea0bac309825c82eb15140ba8cce87d330ac1f4888f0a8a1d1474e8eab1d823ad435287630cbe22c434087eb0fda205c40a8813093a13fc5bf8bc101f21a4c42846a584ba0bac08b8cce87d3223c6e7865f150e09743528c251d3a29ac1f48eab102a3ad4760474984ba0baa3a2cc2b04fa1a9412e8dcf0caa22d4147816d02d2333413841798e8a1d8c1b08175910a045c46440f98836373c1558abd02f205d41ce83a5080a295c07c86fe8e8b1d8c66782eb04ba0d843098c2a8e1f1d6460946e184de0fbc7648e89036e1f645af85ff110a0fdc04c8c29172a026c048849c8bdb2a4c40c426f9d1206dc18c868f04de30ac3ec882b0dc21a92137c4d104fa373c12e82eb199e0a8c0b1826e89ff17b427f46e18c260972352c2eb0f4e333a309cc09083622145af88af1b9e17cc2b28a8711ee209c0ce86ef03f21cc44fe4271874a0e74432424988b62f720dbcc27036e0aec15c800b04e2184c61381b7049209c40188c2a8c273a2474a87430bf22ab4490825d1a02373a2a2cc251d3e133c6364031862a106c15d82b9006202746e7840302ae0e9412e8a8b185207fc49083191d2e17e454685d70c8215bc0b48127049e2a846f54271849206dc15d82b90c26309c018827d0d4a309c0db82bb0572002c01882711d123a543a185f918560ae47448e9504fa309c3708eab1d3a0a942a246e1830639644358e508d4b309415285451855184e6e7825d12420c6474b85f9155a2a343ed8e888baf309474e861318d91516139816914b10a2e3208bdf18b909c6615803b04fa309c0db82bb0572106c18a886b0206394409f8b931cb230a41d0839f05163a7434785f9054236e43ad826b90761402124c1b705760ae476483ef06321a3c490825d09a2373a0dbcc27062a38fc613803104d60bac15c800b04e209246138271050638fc0188163036e197c263802d1852223c6158c3b0ec6175c604854b03fa1e9c2a28c250fd62d5c3f34249999e3a5c3a185f9151a2ab47448c2b04921f6471f888b0cf612c2124c09d08360e9420181570c8207fc5458c290ade092412744619d3e309400584cf0e89104632186f517950c660058e970e8509264808c4e836f058c613827104d60bac15c8283007600c461587a71d3a1a3c2fc81b71c7e2cd471f876316ae32a20dbc41b074a10444ae8461036e0c6474a8eab1d820a445a184cd04910c664f78e8885433a5c755895284e309ac17582b9001638fc76483ef0d1e1d0c74b8ccf02c61a8a135cc27054209746e7826b063230ac6138c091c7e0a8412e8dcf050620ac20d89fb027e309461487eb0fda2b12135c26b04e11a6e3f587ed156d09c6764827107dd0c66613825d1a02373a138c68f054a09c2150c03102d209746e78a59185500c618c803105d605b44e74031801a0c6415083ef0062394476485f90d361a9420d8e5902da27644e785f515fe3a5c54688b50cbe1b5e219840285430c6436b86a500161d0c74b8011001a24546678b6d05411b5e008800d05d62db44e746a585a62454728469b86321a6c352869b05d60ae40058319001a3b2401889d9022239442fa8e590cf62bfc74b87430bf20adc54646a587de0bac15c800b001a1d0c74b8de50062333a34dc31904ba27946e7468f9d3a309400587450e86184c7448e948d131d9c45a8bfa872f09ec134406f872e01ba1dbc3b70e721edc07789088cfb106c18e84028ce3157448846578102150457a400185b60002319c63b03e9179e59786328abf12640fc409396ca117a03ac07501260e5c33e42f78abe0bda2d3cbbf0b4d12ae4d384aa85e30b9c47582f08b7317ac45a88aa8abb1a3c35d452f8fe21e6431844e382ba061c2bc448186b21202256c935137e0e545c48a54859f004c0068343059d0f4e2a0837988b614ba1b8c6311bc6345c387436d88362e4a19fc76718e90cce4b8887303f10ade53f85c08543273c6f2428f851e30ac677887f10f227ec0b6816916be0e742c78b1e84670c7425b422788ce1a12112c9bb0d69086e19083290db506ae4e385e50f7505865048a068283316c66487b4827f10c41ca840a8243212411c8c2481e72a4426c8402800f3094644800701e617cc3b688b516aa30ac4488889052634340a68d2117f62ecc090876d11722d5454387d11762127458f41219852321445440f390d23222003cc8910d2001a04ccc2b0ab20b72003cc27184a30ac0038559027e10c418a80f3013230946158c4d0742050204cc52b075202641e480fd0912089a04ccc250ab2309c1bd837906ee0a8415b8794800f1a2434d8dbb05de0bac15c8e97151a3a7c6128c89111a33e42ae800b0e860bfc0ad8293111e222444880991f7e08cc7d4846d185218443aa8c2b184e18547b68e89198622e41998f791f1e162c7e58fe1178a001c1878161043606ac69d8120800f41547df8c290c221d546138c2518562f14187811113f605a43a4839d19b2001c37041ab8c22420425a87730a4e04742948b5717c240a42a1851b19a62cdc5a4856715e221047ee8fc71f66342c53488eb1aca2ccc352844d165217bc53c894d044904866128c89184e0a4c34d8dbb05de2234447888911223a7c3448cf905d60ae474b8a8d0aba02647df800b0e860bfc0ad823304363a240b08fa908da) (q (ReplayFast.packedGroup 6 0x10bc1bb837b06fa289c14f822d00a608ec0fb453d813a0dc423487e30fc230245e88c7e88ab1fa4304437186e21eac3d0874686e305542f98c26866b112c29e40f390862142076c3711f65038e6128bdf10610276615809d066a141c61440cd9852228c5df862b062a033447089a70e8a20ac1c380ed0576100a066cbdf1852228c649888d03ea2abc35e83a3123203342ef409d8cbe0272004ca85001102762f98c2701e611541d18c27066a038c04e40f3911a1eac07185fd019b0c54079409d98522efc446862b013a1ae421883150aca267c4158b0d0b462384066863288ab309c18a87ab01c6115436388a10bf91b1e54583fe8d7b0c54315888d1a221ae446a85fb0142136454586b3161a1af406680b311f6240431981f888ab309c18a80e31a8d0cd6615845501c605546138b55072a22344818a87066a32142ae833b1a9e22f46d08a9b152e236222fc87910fe2c7a22ac14d1849055618a8d868237240408d40e38f4217ac604888d0f5619b444387e101c61f8c4988cad14f61a4c52a8a6308be1ea43cd8b650bd2334c35884550d8e07e2071cc090f5619b46158c27111a221c3f08cad0d261ea43d6815519a621ec614862b14ba038c5df88e1070e3412425c2a304e51b1e28e86c7109523d66cf86808d8f214c36347758fc21dd43a348dd86522d6a29ec3950a7a261246dc6310b312366312838c830724a40c148c9985614f452448658c3221922c5cf5f0b1522e62c9890691531e541d2489f9a9e0cec28e84fa9123367c42145a38b4630a2445c7e90edd1ae6076888a8b1716d42c540e381da038c35c488b81c61ada444ca8514ee20da256ca7b0959167e45a8108817302dc05c859e8d0f0d1434381f890f70e5420980e490e7309474f84cf1b95219630a81d090a3133c64a478d98c61a7a1e6c081079908ae15488af04551d065aa878c8b4f3d7c2d346b9911a1ae21b0c5f50e8102ee05d836087df11441f7484983ea0a34621400996a62f64004484182f6265a41dca8711b120ae21284130a4916ce7b085b2904f0aa44588266817f02f405f8df4903b22c4616481797fa2d4c5ed48159466135a409c54302a5082661288f50411020e2f98083021115ae32f856a901f0c7442747f1898e08ca3f6c9990c2a309a3f5c8950fba170a3f3c2ef199e38fa03fc23500fd1836728860c8b1707442c587dd9a2e3dd23e9c16f04f609ca1a6ca2706991f4632f8c3e8f6b0aa445a826684af17bc12b455588a212da095cc2904be152208cc11902561b4a177c2ef1b72155461e830a8dc7190437147999966257a3cac31506421b6a2c8c75d0b211dbe5f0855915b51d9e2a98557144d1d7e0fc87e912f91d3e4218c950a1e133c34745a59b9e28cc2d246a382c61a8a3a6c6370fa51d166148bbf0d311d0602787ae8e1f288419287d08b3f2abc447859e8c0721dc43f86028dd313fc54643d38ab20f4a371ca8701651b86090867e8d4b0e7c547890e8d1f3a746594681984a3a7c2678ea71181184e7ab81d10b16297c7ba8ba119f63d7c6cf89428c1b1d2472c8555199e08f671f823c884f30a44758bbf113e109a07cc74101f1045e00584ff0e862a3408b45fd8f5632da0b8c74902e1162e7c8858a8b333e442cc45c39f22170a2f1cf8f0b31175e5b4874c8b6b2da47bd45ab95961d322d3cacb1ef5143e75f8d4a85730ae474a44ff85723a5a005c2b900150e661cc85b489af0e6430644b187323a4a177c2ef0b550bae17782ea88c302dc05f80bb16ae1602043c08701122e2a22fc8db03e911763ec8cbe8843282c613433f8fc20cfa1fcc0bf11fd0fbe18b8c7687d31fb43f5845e86db28445e14361817e143a1a4c5a71851089e18a836c82d705ac1134143828617f2028cb551951007e00f805086331d3c61542d396660d2215dc431167d04a622c8128851f032c6244271816e178a07ec5f5055203f437140f78552190c07b86e884df108426b425d97fe22e2102c92711b906de05b845c833b269c1fc40918fba024208dc6931995020e08d8082830729fc3498a5482f31bd407040f98e8603e20bac28319fd045e259861c81f333f430e40eb96be1612018c1b702ea38fc15d82b902f205d471f82bb057206dc13783ef0bf23b2408b817504de0fbc2fc81b7006205bc431820500760a0c07c8de504ba373c13980eb0836038207cc16f1c7e0aec15c8e9719da0b4a018c1b702ea09bc1f785f91d9238fc61588af16be1db4018893518122d7c3b68b1e806300c40c18de504ba0d8407c88850be62a1c47b819d104e020a0c1ce3f05760ae474b85d7030633b40b6816904e1060e3ec8a950be6221419141179d123a545568de504ba373c62c865f0be630ac5af876d1c7e0aec08b8e511cb2060c7558e9d180620740b68169096209c20bccc2508c20fbc2fc8319151a3b2471f82bb05723a5c6f2825d1b9e22d40bc828f1d910c667448e950a890b4e2f98ec9115e2f92150c76d191909be0ba8e3f05760ae400583190d1e1d0c6f28e9504ba3a246e784d104ba22ec6e787d902f3300c3b7816d02d231d46048271185505d60ba82d305720bac728825d10d6373a0bac1b7001605d40db8e8907d23a240db826f07de17e4764817904de0fbc76481b70dc22f5438741799d3a05e415043e9984a11841f785f91d9215144458e970e89) (ReplayFast.packedGroup 6 0x309482a81b906c61f947d490291f6616bc4178bc5184a1f948148fe90a36166425882f9095a16b48268573205a2e147df8fc6837341547f48c2b03723ecc7d483ae8413059c2dd8208845b12f40fc42098e26059c1048c2718562d7c13d82690ee608b46468bfd17e20a1c49a89a514ba0e141b18439118a054c1548543188a2c6c39882cd0f8e1f242f7890315d108b6615816704f610e42fd8167184e082413d8269118a1dcc3898b5f1516240c39e8bdf164e2cb424d420982ce33dc61241679856309c3898a0d0522082418e84c702ce0e1422d870d13e605bc0cd8cdd09ba08ca104cc270e26059c09c8208843309ec6f042098a321db45af88af12061cf45ef8093124a242c1f4866f132a2a6c3f4895112d62cb20b3c71302ce1db43098c2b184a09ec15289fb02d205b412384890e05059e3b687130c26059c6188c2482cf309c5b2871319a622d40b38b3518b60e1c1044167984e2d946e88c2b02ce3ea40e283210db5059e7288dbb1c7e0c2c6138b651ba2059c38988b51d121b4474882eb05722ab43408f6b19c63d5c6688cd31fd2415400582ff0bbe18442368219198a10a2104cc27150e1a245d886aa82cf1c4c3098c2716ca374467190551f7e17fc16c85f71c7e36ec74486d11d220bac15c8aad0d023dac7ab8cd1184e2d947f4851b120640e400582ff0bbe3a7c7538c2b184a133c3898611038a3ea4236827b054a27ec0b4816d073a059c6158a9d0f21059e8148167045a07444af80210411184e32f86128f231dbc64f4613916a309c5b28d6f085108667448e911d3e3a9c61284cf1ed6309c64a82190c263ecc3ab81b88b07373c51983b08853309c2f981b7150e1a242c1835908511d1e5438082841339446dd830b1d3e1db45af8e89196600745d08d990e7e08221f5c1f90c6e2e6c1f545058e8e14123bcc18104cd113e399844e8b630e1c3d145059ca216c212bc50504ad1dd632f88b50dd718dc37686ea85af28cc16b42199ed63d5c7af8f75184a133c74f8c271d1208623a7cc25099e3a7c7448dbb102a340a2d8c87d0b62340a3a3c92f1a05168e81785a28e27309c38989350db51c4e6158c29075f309c2f983ae8daf09ec13440f38dae1c4c07989df05191d1659a875d1649008e7b58c2700460b5a3a1cd23184d1d0628d85988e3f10b4201471390a21b5a387c31d1b0d18ce7e386328daf3a747538c25192a21743a746d185d61f9a17bc42f05ed00260048a3686072694181460f926e415430746c794fe30b2310ca7f134a27c2181cbdf0605181659a8c0e8bc722fc541881685930b240fc458da0aa16b215bc9351839046e08d82b6891b26e451c41d78b1a12340eb44e189c21882181c90314f60c0a16dc5e30c0a0b6a361c8950fd618163028b8e8d7b22cc3ef46b9920620ea0ebc4ad05f105c60eb817082cf1d5448e85af02cd183e258904d0c1e0be2319cc1f0ae5183e2d684ac8bfb40b42b945df9ed6309c3a8886d0b550c167ee830488d711ac3c845a388d641022cccb370f2115ce59b90408ad33f347f1453d9f961de2005c00b0e8512c68408796891b420424644ada1021c4a1a4c349185111a636181f4881b00346ee43f98cda12b21e6ca1d0e1d0e661e68c28867f22d419f40bd817a0fe2067c0b5016e033a147c08b0ad10a360458398825305a40944287818a0a3a138c93904e10556432822c81170bbc258406396aa27aa029cacd159e12a2004c08b0012014c3368c09111a018c42f40538f4e3092004c7a708d2022c6128009062a0552004cc25114604e46498c2b184e2d544818519093a36840fa828d00122cc4138828717fe227c02984630d762a2c397408b811614f420687a7184914f60458321185630a41ca890c881b324c5b78bd0811730a43d3808a82e305c46dc42d996ae1db4592426385b201a20aac41b192630ac4588053189e1b5c4808a108013309c5aa8da1166214e40ce8c2517be1f6458f828d012218fc437826300121b4441b88891171022e2348c2b00a630943ec864111621fcc0458395082e055c1718155081914e65958b471b41022e12e8c2716aa2a1c6d08b31011505560aa8c2a89d711b43ab447f8d3a03f2234cbd508d111de3a08c268693288c31486a9069226b4670446f8e5a07d2234cc250fb22182031c60f00c51176173847e881b19ec4774407862a101a1d7c413072a361c17183ae85bf104c16f40f78dda03da11fcbbf1a0e1fa411f437791d215da1b8c47708de14b20d7cb57035d0b6e2f187dd0b310afe3b68b5f163d0a7e1418afa847b0c6c11e422d9ed6309c30c822c847b00ec26a82db13b508ee3b688b6804721b46af4021804600842b9401b8192032c3f640198032006c2b9422d83a221b42c54167978a420438f406396ea018a0aac395044d051e275845b01a5046e3d087ad164903c611e8cb281c72d546a740d382ce1fc2066c7950801014e3d580e300a6053461280d30272033468a8c2681c7014c3d587751812038c3f18ac481c71eac3d0874680a7014c61480d3984a1f643d58bdf0da2038c1ca80f10fb21dd43a3845d01a6046a078cd870bf605541908a8b184e241c48180f103f206fc304405398520dc429e809d0ab230a41ca81530a6614e41d4848708d21f641a387e30fc2051c2fa805316aa127422f4053984e0c545f6840d057e))) (q (q (ReplayFast.packedGroup 6 0x10da296cc291cc639944ac892b0e561f3c3ea85750ace19645368c368487309c2f98b5705022314151824289531f343a942419b7612a40234211916a32b43fa407b84223a7c6128ec9118a0904151807b0e9511e6321825085270a4c2514371985207e41c38bf911d2344c4d6857719c10bee15488b511890a0615488b51189094661282a31295091e06383ea842b0bdc2ac844b06e2327c29881450a5a0e841cf82470a6e11e45b6828106f609da108c2eb02e213fc5468e9f05f61c4c47a82511181062e5448c368313225c46f407b9ca2011a03ac313062a150413d826916da168403a807b118a0854108818b025a062441f415984f61a8c2ac82dd1852198452e89a5118a0e5c15487730d4e056421c88291af50c467f48645131d072646d82c50a122f1449b858d0a7a3f1c2d7878f0b520be4188904b0392256a3dcc611122e247c7ab89350b163db448e897b05fa35b43dc47318b52412c18882c08927235c0fc873110690b86516849280cf0c5461f8a910fa1009e26a853f0266019c013805705c207da3eecc29018e0324548899f04591f5e06380c9152208b43e8c41d08111f2661480910f422eaa307c78f0c1d1f1e66881d1123a0bf43c784b105f212b42c68937178a0c347f48fc7181235b47648da48f733f1c3c7830d0c1d1e4e19c83c88e9716d40e8891d178a0c3c6cb8d6d1f8e2e144c7879309621d2c17c479d934a29fc52e866118a204e44f3872d0acd1d5e4588b868eab263c3c984b105821d2e256851b0b1918862c684ac8ad33f1c2b48bc5126e1d0425882f9095a1d2c2c644f7818a032c31042f789ee0a9c17b458da09a16322e1d02d0f3916d67b085b48623415418844b1a0aa12c22d4d0550b5114f62e1853c88db11b429e4699912a1d52318c8950ead11162e187568117022c65742c58c623ed20e3c2a9038e1112011c2c50045174e3ec85d2819b106c066466593661a6232aca2d109106d65ef81b4880f101c615462d911e1952250c76d18951036007840c85eb2ff417a430196da0c02207c4311bf50dce13d8d2d15da01ec5b642f596ba1f5a179c81b10b107764d28ce481cb2234614862b177e228c0398d7b0cca0e42039cc29177e23e2021cc27062a0a4466088c5022205a414e82af073a03940a9840f0a6a289c5fb862d06e6133417a82f30ff601cc02184a103ba144a3d6c45b12751eae6148a5d134a19b41c88d7a8f4724fc6148a5d17a2187c095422d845a30a2249c49303e91cde22d87368f4330a45df89af13691af6088839d1a8d0ebe5ff86bc86f305bc3f84201854a15641d7826d04020de22c4c359155e162205cc0b906b115d661489410bba35ea23dc45b13c50b86170847a83c7398c73281e30ae908ae11582cc8f3724ac1f5872a87630c5420783b08f3305542c58f6d01d63d5a3cbc1631905158628c85608f2317ac2e04699979e1a6211bc23715cd05c60b886d08ef3058c60b4737862e278a224c5d108911af654286bc8e6b1cd45ef863595ca2d544ca4435917618d421a83fe8a0b141426bcdbb1b9e28cc26b44938e6e124a38ec1210d99131674f8dbb1b9e022c262471381163a9a037c2a51bda01bc5b641c9970a2bac0e444a98d4639420dac7d910721cd44c34199836a06642544707996222821f5c0c101920faa2e9cbdf0e7a22bc66345cb84ca3572240c8eb177e29a43158b33040a239c55889230e3a376c2e985cb09021ff2381c16f0982012c2aa46f995ca2aea262cea70481105661a84c508291b5e29985530a5509de47982771869105620a828518f51b0e3f2902883931c9c0e445098a1215a2352cd470e0e184a340c27b13fd19d613d816310950486090884c8cdf2b946b346558f7a1c843ac85d48c2709ec32a460193422d3a079ce3f01163a2407945ff94fe22822fbcbd9186d16c62d88c2887f330241fc40639676018a2efc65f111e237a2ecc2a30ef114a632f85288b5b1bbc57745299162114a203c4510a510d0e1a184068b4b058c18a804d0df1160e4a78b2280530c5401488e48ae70b8430042db8cbe0b6c3e844838906264a2a7c05700ce009c2ec8c968a5f198448b43c384f60f0a241cceb1a8d10862418420897b04ec33a449b8572002a222c5f50f7100660aa801903a110a64808b0e87d318dc22043b78e7a22ec1ec85e512322d443258c570d9e30fa1d8c42b08050ebe1d086a485b72a444cf42d792e20edc1ac869e849b111461542339b76160a104cdbb1b9e0b5a0ebccf7004106e62a78cb8804336ec2d2401b8bea160200cce890042006400d824d1a4e1e620b3c167184e17cc23b41679ed636ec1758e8905721b4455681671d9212cc7488c2704121c3474f8ea7184a133c64a861901f2177c36187130c22373c51983b11a0630ac0dc81d707560e841cf8a8f0dad075e0b38dbb05d63a2415c86d1155a3b2425987130c2208247488c270e1a3a7c7538c25099e32546e78a330762340c7b5861901f2177c36181b91fd230ac81c851b1f7e075c7d4870e83af1c4c3088c2702ce3b247448dbb0da23a44104870d1d3e3a9c61284cf192a3dac17582b9155a12cc30c8dcf14660ec46818f611eea14bc16d891d01f2177c3618757178a0c3c3c78fb31f8e2e144c7904d03ae412c81d902d178e40a20dccfe9184e3dac30c8f611eea14bc16d87570e1a) (ReplayFast.packedGroup 6 0x1a4a0b0cf5720523db44bd8d6d0a123f1c17e8295061a181c7e98fd507ce1c641f081e702c22de2029c315072a104c1378c2516ae0bdc46283470752054c14c840b08fa121c2998a27085623cc17684cd0a260d2c0f4819500a5090e2c685c30e6109060058241062a104c20082cf07262db413d82688483104c61386db075a15fa111c6ed07d1072610481c883c70c7c20041c18bfa18820ddc611088906c648e8bc50529067e52e866707aa10fa0c5ca5d083a1592005c00b1855062638c819e82c3373c74f8c251c7e3b2412040cf94422874045c325031a1c5203dc6ef09a500765548ad4801727bc614862b0016225c00e86610cba196c3ae8b570502231406782a30c9a318c1c3807b069a01ca03dc2810eba23141518c6316ae19341c382430b021e0425583d717b22f245328a6d07e501ce3678318803b30a4005875d16ae007452e89a50116024415188c4803b30a40058cf700e6135400e807a8123166c658864c811730a40c48387112e18ac4418b81187e0e3c35087810f161bcc378856703621a7c5de8bb9037609542fb407b9852062444b8b570c562efc5ca8b350e4a3154190875f070e18dc37684d908822f9c5458665135a1022039c18903aa2efc59a87250fee2ddc2bc85670c6e30fc280865915be11045328a6d10a6062a005c01d18aa3b2400e90391c7e30a467b8dcf01220a0432d865d019e185446282a302c239441538fbf0cc23fa41d88dbb05d60bbc27f8a330116002c25982ff0c223ea403989ad06b2327c46a87390a16154c11184191eda056c0f18177051e01ea039c0910cc2196c32e80cf118a0a04151807319c20e841cf87fa80e7196c32e8b57185218ac5df8bf900e6362c11641619f7e19847f4865d0cb636ec17582ef09fe28cc045800b09660bfc61486111f5240a424082fb1eae3db40ad8cd102ee07442d7891d178a0a52048c091003a051661489a519ee29746148bbf18aa0702048cfa9003a30a467b8fbf0c2238fc6dd82eb05de13fc5198dcf0116002c76484b305fe05145348f570b5605dc5368a651fd240e404889ad1356269c13282930b1624745e2830f052a319c81c8c5516ae146c5a4816081233ea400e8c2919ee3efc3088e3f1b760bac17784ff1466373c045800b1d9212cc17f814514d23d5c2d5817714da29947f483111c7e33dc5198b571d9213140a6873d012209ac45d8bdf1bd6172a188c58b123a2f141878c55177e30a4308903916ae3ea428d8bf902c10a56814851b0c1d0a4e71f8a3316ae3b2426286a304d622ec0b241618f1e159c258810905f2309c7b684ad0c2a25ec2c68d6d062105166148bbf18520a544d6801d1c7e33dc7f48fbf19e605146338c9f0c5615dc62a8cd719ee2d5c2b38aa302c21dbc5008440844b12441ac41459b9e30a430890390c563ea476490290902146c5df8c551eae0a4c2bb861511d2051411281f8852b007462a8c2919ee2efc5fc822d0d4e0a020cccc290c560e1c1c786a10a860a5450d8198852b18ac2b381f90d66202428041c1985218ac1c786a70501042648185f3150e042437382a9118622b422681c085272d5c6698c29184e06dc48185f3150e1a2c12389c314de35ec39c8358828b40a4614862b1d920e441498144844b36ec17582ef09fe28cc6e7808b001612cc17f85ab02ee16bc3c784b105f212b42c68937178a24740e8858b19a213147b688bb08a505167288dbb05d60bbc27f8a330116002c25982ff16ae30a43158fa912b21bbc2f288a7052a08947ab85d70b1603fc23685af0ad235b42d980471d3e1cf445d87b080a709a43b98242803b30a4315801d177e051444b875d0cc2197432d8b570502231406782a3062a318c3268387069a014c23a8c0b15160c621a6c9ad06b2338439c83d70f021eda18cc6cb076505166148bbf003a198432e865b16ae0a0446280cf05460a641538315028a26b44d385dd02a60d1c46a8581090e10641768535144d051600e865b0cba033c3308c29062a3efc30a88c5054e0a64151828119ee38fc7f4855916ae3b2418c844b193e14c426a81450dba0e841cf839d0a6e2db4019840d144e17d42c08205069a200c21288ec863336ec17582ef09fe28cc6e7808b001612cc17f8e51185218447d490290902146c5fc8f570b5605dc2d782fb1eda33440e8891d178a166425882f9095a16342fe8b851f8e35b44bd8295098a09ac39542fb96ae17cc28c858084870a0446282a30f65033e6138a8704850076067801c833f0c1c2d1858c819f30a40c4875d0ab22d5c3158cf7086e0c54067844b193e1e5c26a83650bba10e40cf82810cca19341c340cf9852062431581d5177e2cd4392838706e22d9c2bc8637187e272c5638ac3142500762ac8319185233dc3158437062a18547df8e3f14663b248148481177e1a8c728801d150e30a467b84370be6146446282fb048e1b7c15186a706e218f41328bb2803b033c00e8ba112b224ac322837115162a2465e8a7904260324210852c8c8b33dc4ac892b08f203241b840cf9f5230a43088dcf1b760bac17784ff0116002c25982ff1eae16ac0bb8f6d19a2074448e82fd0a360a544bd8d6d1f8e0c342cc84b105f212b42c685fd170a0c147f4871916f2011c74f80cf0f9111e63cd87070e5510de6148c271a2a17cc54382810dbe11e45ab8c2718e6)) (q (ReplayFast.packedGroup 6 0xbe42564117822e04f461541179fd22d5c6128c291f5233dc7df81170c8e1dcc1cb41178c22002c0b38615184a133c6dd82eb1d120ae42a28e9f0da2234c4608ec9192a394471f8dcf0e9e16d40e8891d178a40a424d82ff0bae18c42d78f570b6603b47e38b85022e0c1c38c820916f225644958a8712de25841f5810e80df04440378431002e0d0a09ec3211b0d01160608b448017002c4de80451855042e32f809481cb17143f740479852033c679804681a319a43bb8b57116a17ac31181ee808f30a45df825d0c562234329839110ae1a5c02385670de608fc3f4818d0c3629d2067c25d185218ac44686530722215c34b85490de608fc5108a74816b40a42758194812b309c344813c808f30a45df8376808b01141ca841311aa361c19086da808b002c02280470cbe30a44d685fb15161f6445780951852269c4d681390642028458680d11755025605a885b012902d65ef86a70446190446888fb0925011e005865f001630a402280b5008e062c072404780162234614862b008a02d4067804717be1cf45ab8c271206156c5ef87e91329011e1c8818b008d033e61480b50eda22bc5ab810b019e064409c8bdf120612740ff863b0ba60d5c3974191984e062c07240cf911a2d5c3b68c290c5622bc45b8bff016a042c1908bf302722f7c39e890b0f6e03540678903132a25ac15e40cf984e062c067865303ea06440c983cd0d41042e435883c816b2f7c39e87d9115e1a9c0da8919198d01160058c2916ae0114440810b062a02d44d681dd1a8e2a2c45a81d903e215bc2f586431412094405b41f1934e1db41ac8cad0e722e920ecc10b062a30a405a89ad1a8e002c5ab8045110218ac4468ce10722077454582230eda07643118c290c562efc1b841d9934e1db41ac8cad0e722e9205bcb5703b102d6612814d042a07c40858315008a309405a8d4707420e7c10c40b5816a02dc0058b57110230a4315876d0b72097445a836d0dde1bcc37885eb0c461a546458687173207946d04215808a067461441f1801632b4614876d049e1ce45d24083950e020a0f4c689049d025661389030eda2d5c4d689a70bf62a2c35d85f1195a0252085c0450db5011e613890302150116612800b185201140234101985208fc5df8788819f07fc35e409586b21ce45d24045854a0c84315876d16ae223432f88b50a0e022c06784310316351c0278ce50ca62c341c883a1073e1bd436486c10d8a00fc08083b3077e02541c381ff043e1ccc24e80450f76061c65340cf8eda37d43f087391749022e28388b50cbe0c84315876d111a06fc61384310316339432983910d921b0436283b317660e1a023c00b184a0c8432f88b5008e0ec40f483a301161a9c21387dd019d06fe344849c819f30a45ab8bbf17f20854655408b8016197c45a86a704ba0c846148bbf0fba2fe411f87e903f22c0c5988733037e033c532818d0c36022a0f4c00b184a011c32f88b50d4e30a43b68b57111a3384586885701a206fc581823f193e319c2ac82d7013a07666698b4903dd06fe0058c290a0e197c58680d10ca61bcc3158697116a1a9c12e876d16ae223419f8a6b164a07d41ac81930a4a1a840f888010ff22e641e6838703b21ccc33f40479852141c32f8b57184e37d44818a870be618ec39c868b108a06fc21b8ca6801730ac0058541008e07a413d826902d205b4196815307ee21ec6134241984e29ec28141e9808e07a45b7866114fe123412041618b3217f40b041e9985607a4023800b08260e540e2887b080a0c846138a8b16aa240c2ae887b184e240c5ef88c50e7a2f4c31c87e90c1107a6615800b072a104c0f488d4848317042f58baa83d3011c3868c2683632d5c39c8b71153a329a023cc250d46011a0cac5af0361060e814851b0b3224dc0b0c4b10b1a12b417c41178b4640a428d87410485011e02386050016104c08b8321062a1b6a08bcc2b072a1002084c6330b19014e5ab8744808f309467b82410cc229fc111800b185630941ca8183149a011c19a8c670502070c3538c5503f1011e1208c2b00160e543308a7f0446011c4e08b330ffa239c4098194808f40a41208183149a2ff45f88cf11be60c54615800b08263b246dd82eb0da2045c37484b3146638fc26285d70cc229fc1118dcf0c2a30947288e9f1eae014c2d3903918aa04247b6897b11b63efc29e81611f56184448e82fd052a0c347e382c516f2011c4ac84a512f1065662a81f8821331545ab898306fe164c1a8810905ce1bc42b38991193a29d45e48b48830709046f983151856002c1ca84130cc209bc6128b57032a0b9426a8c9f0aa6155c4628bd70532289c3c38351163e29843b48182832b09046f983151856002c2098ec91b760bac36881170dd212cc5198e3f098a175c30a8c250ae22f5c7ab8fbf032a3efc7648dbb05d61b4437484b3146638fc26282410ae23d5c2d390291856045c2eb866114fe088c6e78df30c2a30947288e9f001618445b989a50d3224d47b6897b11b6247417e81e9062a0e54209826f184a0bdc46281530532102c29983c708562eb20f4d03918aa0a541868fc7058a2de40238959094a28620cacfab0b1611b4029903902c20adc0ca8c550ae2198453f82231be62d5c49a82b710ce260c3b484db16620dfc2c9834b06a2042401f87010ace13a428f41958ed2) (ReplayFast.packedGroup 6 0x1d543c78b8509623f1c1608d6d095a25ec2c6895f126e135c8148e9d0fca015a084c6151b7638fc66f82eb00163a2415c8dcf146605c4556800709363b24259861d01e6175c0aa8177016a1d2c5e38e9d0a0a1de2076c0071a2a309a04cc00716ae1cf445d8a710c01020e604875680eb3b240058dcf1b7628cc03a80f312f615c47ab407f8be61cf445d8435181901d66dd8cdf00a638fa037cfe9178a0c3c00c4007984a053400340279fd233440e8891d178a0c3c6c1801d8eaa11ac81c84b10fca0b0481481c0800f3094005816716ae009c3b68007100e30ac037809905ba197c207801d1bf501be61280270016001c5998b570e52255c4a68955100e30a40b3806f18560c84352406f8eda2d5c32f88b517d21a9c0878c550e661f94031c4e309e1001e615800b184a009c0318c09000e059c3b68b57113a336c6848413027609ec54f4063984a002c00380270eda2d5c0b383950132197c20782dd17da00765f08a8b169222d41118332800f001c615401988d612c417c84ad0b1a263c2fe86c32071001e0138c2900c633646048a5d134a1db461280070fca00740d884ae800f01bc00581670c2a30942678dbb05d63a2415c85451d3e1b4446988c11eae009c0318c0905423db4668849b05fe16ac61486111f5239443028e3f0616006431890291ca236ec00586051c7e0c2c0138c2919b230240b3876d16ae227452e82a10cda3ea461284cf05d63a2415c85451d3e1b4446988c10c2a146c003861302221ffc0b4839d00ea40e47df87b912be32cc4ac807e80df009c0318c0919b2291c3588c15166219b46128223116a096c353806f0fca40a40058e891d3e36ec36888d3184a133c17582b90a8a23047ab802700c630241508f6d19a23ea472886051c7e0c2c00c8c290c22059c30a823312be25ec6b6882f09360bfc2d5863105fa19b445a86a71466336452382231b9e1ac460a8b3114ba1db45a589a50a3615647df8fc7061a0584182871916f21674732892b0eb6145c2ba8235090a1224114407f8fd201ba03acc250ab22a641a3823680df30a45ab8c55194e0e1c39c87a280c730a4612800b004e059c03187e500ad018e7ab90290016059c18a8fe9185218446128fa9099e36ec1758e890572151474f86d111a6230424d82ff0b56009c3b6861516ae146c3528fbf046605dc12e865f116a257c2d786a70f3224745e2859909620be4256858d0bfa2e147e38d6d12f63db42f98c69150e1dd428c808317f6167c0878387171a26344c5896117622df4419868d06e1015e0058c550a7e04cc26a831504f61c14352813100ae08e4280865f116a1a9c0fc8005169207dc50d84731a81009e013806315e61dcc13d826880c730ac0058c2502ce018c03784d5062a06e2037cc25004e018c814806f00162d5c585816704f61504647831519ee104c03a84bd06a219842528c55169215341738a7f0ace1da43b88de908d101be612800b16ae009c5ca80631616059c13d8541191e01fc2678e891d3e36ec36888d31d92325417582b90a8a23047ab85a71ca238fc24d82ff0bae185428d8fe900de0c5403a8fbf1b9e0b7c81c874f03ce16cc0e440639856002c6128bc7185240a4031800b02ce185461284cf1d123a7c6dd86d111a63b2464a82eb057215144608f570b4e126c17f85d70c223ea42c5863116ae009c5ca8e3f0a3633dc6e7874f0b6635b441782fd1f7e3f1c186818302c240e418281590e3217cc5bc40638016059c30a8c25099e3a2474f8dbb0da2234c7648c9505d60ae42a288c11eae169c24d82ff0bae30a43088fa90b1618c40138b57172a38fc28d8fe919ee16bc6e7874f0b6635b44178bc50b320632011c0230311009e612802700162f1a013c0270642018c61586051b0d018e814800b184a133c6dd82eb1d120ae42a28e9f0da2234c4608ec9192a009c32886051ca2075c43985b51fd2126c17f85d702ce18546148fa90c22074431885af01da3ea4814800b0c0a3fa43ae81670c2a146c0318f6d1b2e35b44178bc50b3212c417c84ad1f7e0422076d0290016009c3028fe902ce185461284cf1b760bac74482b90a8a3a7c36888d311823b2464a86511ca2075c43985b509360bfc2eb8fa903a230a430886310b5e146c7ab85b301da20bc5e285991852184481486051fd2146c7df8fc7170a17f42c685a905f212b2013c321001630940b38117125224f409e84d50372002c099827b09aa30a452e89a5185614fc1b38085003a1dcc3b480270cd631542a7413d984a04f408b893d19e224a41908a4714a233dc6128c2b094a104c5ab800b02ce150403a84bd18aa2d2426d85671bd236da09ec00b184a133c7448e9f1b761b444698ec9192a0bac15c85451182045c4948f570b4e059c30a89351eda25ec46d849b05fe175c61481bb205218447d48d6d105e0bf471f851b19ee373c3a78b790e4e0c347df8719060a058208bc00b184a2f1c08b813d1855045e0058c25099e36ec1758e890572151474f86d111a623047648c951c7e045c67b8dcf0e9e16d458b90291fd2126c17f85d702ce18545ab851b18523ea430887990c6216bc7df891d178a16640c685851eda365c6b68fc7170a17f42c685a905f212b20c6cfbf185218447d4800b184a133c7448e9f1b761b444698c950a363d5c2d980ed1f8e2e142fe858d0b52)))) (q (q (q (ReplayFast.packedGroup 6 0x28c61580ed002f2d5c00386bd094222ec00980170602086443f83ec816b2d5c003873d17be26545718735086230a40c580b481db00740518c2b016e001c39e8b57086230a45ef8735132a062c57180b4816f001c39e8b5708622f7c13d86bd0806128445d8013002e05a40938b1f164a0d84180821909b60fb40d187930f3d02d667284a111762494116407b90a201ea051c00b003a21ac0b3407b8d1e143a00ecc2b003a181400e80a300f640e41b180391851028e00e807b2072009c041401985d63a2415c8171155a12cc7f480190146365a041c27b0985009e00388bb0e7a2d5c3ae87b7124a02441b18c29166a2f7c05b877b151623444bc8ac7135a2a942bc401d803a30aa011cc27036e14640fa401d80f640e400e8c2906c5007600e800717be26944128a21143a13dc3ce85e30c822f2c3788a7515ae0e5a00ec07b2072008c04180070c822f7c03d9039003a22c432f825d027232840138a8b057610cc548881d11a21bc43f488fb12022b242b3872d03ea03546d08539166229d45be8256804f020c05a801d004e01ec81c80ec804f001c09c865f11622f7c03d903916ae1db43538551121617d405c83c906fe0c9c10987e9021e009c304402398520d8a00cc155123a2f141878d6d1f8e2e1423584b100320be474e8023095903b623183ff0b4a0e7205cc00716ae15443b681390cbe22c45458a9111a22e74013c90108dd007613d84c31f7e18440418615001601ec81c83631f5236ec1758e890572373c5198171155a3b2425980b51eda38fc66f80f30c32074448e849b0c3a056c0bb8fe9178a0c3c13d8291000e19045ef8b570e7a22ec05b8a8b08561bdc46885e5120a23ec4808ac7003a009c32d88c504ca1edc21c8153068e14d4176837b064e23cc10985bc804f001c45d8a8b0dee179439e8b571ca2184430a8dbb05d6002c74482b91b9e28cc0b88aad1d9212cc71f8cdf01e618640e8891d178a19045ef851b152211e422081f90146365c6b68fc7170a0064366812107b606143828579160a13c200ec00711762a2c37b85eb0bca1cf45ab8e510c2218546dd82eb00163a2415c8dcf146605c45568ec909663db471f8cdf01e618640e8891d093618740ad81771fd22f14187827b0c822f7c28d801d0cb609946c08db716d61edc7ab8b3109ca10e4013894501421b3421d85cd030a063c27682d50abd00765ab800711762f7c6c48a8b0dee179439e86110c2a36ec175800b1d120ae46e78a3302e22ab476484b31c7e337c079861903a224745e286410a3632845488479088207e405186f11b2e35b47e38b85003a1b3409083db108e1c1453a8578816f0ffc1d0839f0ff502d638680068107309c386800680ff01fc003407b985603b4003807b0106361c03d80ed007230a2033c007069e04e43b18b350d56177c041865f1162019c55287e90cbe001c4588bdf09f202da04cc8b10ec62f7c610890b070e17ac25582e08073001c005834f0ec62cd409c86ab0bbe22c4447865f17be0b6c3f48099016614fc13d816306ce04cc26a8b830072021419381f703a615ca059c5df142a0ff434f89cd13a602e204ccbdf18422e74304407b81da1814076807500a7014c03d809900f630a421280b307420e7c3fd40b38cb6001c3208bdf07fe2a2c05989010b0e099439d800704f6231426182a918422e745ab85010f6e1e043be84988133321c1d0839f0ff501ee7d48fbf1852001c68a8fe900f602641d0839f0ff502667648fe91f7e001c68a8f6d1b760bac0058e890572373c5198171155a12cc24d861d02b6309c30a8425187e04245ef8aa50bf62a2c04c407b88020e8c48c839f07420e8c61386151b760bac0058e890572373c5198171155a3b24259849b0c3a056c7b68b6d14760aa46dd82eb00163a2415c8dcf146605c45568ec90966001c3208bdf0e7a01ec05a8bc70e3a1c1205acc290c223ea459a8a15016a08b40e88a6918bd04263088dbb05d6002c74482b91b9e28cc0b88aad09662cd40038641142a02d40e88cd116ae22ec5ca807b1a3a3d5a076c0ed185501d61ca854102a601d2076c05706c601d6003864117be06bc62a85671796361a02bcc2b1852001c02b8fbf1a2a01d4003864117be1cf4076814d0c0503b600388b10e7a2d5c66a87b70c82197c6508bf317fe309c30a8f6d185218447d48dbb1466373c0058e891c7e0a345ef82eb057205c4556851b093621a443f86030516133c11c8185031e2304382844d05fe056c814860902ee1f1c5ce8f5714d21ffa03acfbf000e30a468a8f6d184e18447d4864117be22ec03a8fe90bc619844d288251796328451086f114ea2b5c1cb40759b760bac0058e890572373c5198171155a3b24259849b0c3a38fc66f80f30bae05dc0aa8615000e02d43a58bc71d3a14143bc4057985218447d48dbb1c7e337c175800b1d120ae46e78a3302e22ab4003851b093603b430a8fbf1a2a3db402b8661134a13dc52e852f04f61e747ab8ec900ea17e425980f31ada1d440aa882f1f8e05dc18687b9061e1d54814830506ce2f1c38c80851d3a2de4554811b0a09015e7f48c2901da18543088fa91b7628cc6e7800b1d1238fc14680070c822f7c17582b902e22ab428d849b16ae22ec4fc81090cbe0b643248ca116622cac7ab839b0bf223043a88cd102ee074448e8bc5061e) (ReplayFast.packedGroup 6 0x182c2f28a2100fe22aa03ac0d5185627bc614801582ae0a0c1348079002a01d2076c41b00760c5468d40d5985603b41ca8c290012035461386db126624e40f440ed984e163c36d40d59856309c60d8a35073a163c36d404f984e17cc5af8935009e31f2067cb5706c102f61c386fb0bdd02de53f80b6817309e408a40b78cc22dca05ac2870836344420183a3151631aa059c9a5177e2c7c058cc29070e29041c788550c5228aa027c5f3009e290c091409986520a0c0b78273054e0a641ca89d50856026420a40af8eb222d46318bbf0e4a0e1c05783a3076618dc2f081f8815f23544d281eb12f207e45f083810a4d02b63ac88b50f19028e45a874681371bd42cf40998dae30aa029cc2716ca014a045cc2716be1ed43a1407f82920b2203dcb57181219ec416807f0fc619dc2f5807b0b9d020e01d8283116a2d5c3b681a306aa04d4694835f03f235e4165407f8cf62d5c604882d042224f422f407b8efe322a03cc2c300760a0c21185c700f20acc20880e080eb108c5b6826315ad019e53d811280af1f043884053984e17cc53d8241099602f40fa86730c7a1b7a027ca810d7d00863ae8b5701210066010800700321f6c2dd4039807227ba010c05713de30a402980190e1a309c13588bb1856001c18e873d17be2d5c04d847b1bd62d3c2c386a68033008400c80391849011e003816f0c25010e13d816f04e500e66f9866114fe30ac0038b57072a129443d83d30446226c25a844319a62d2440f4019804230a44d28a5d000e30ac61286611be6014400c8101019e030c01c8201008d008602b80070042197c2dd4021984a30ac003804f0c9e0c74021853f079611442038553073e0e8454784b918560a440108c350761010e6128c2b009e014c6148007063a00e44d68043000e16ea02bcc2b000e1c3a029cc31000d00e66148bbf17f2001c18e8b57098e1cdc669805300721a9a029cc290c5600740fc880b0a01013e6158c29000e013c08585ba80a3198453f800716122c1c5b9404f93de1b6c6f9808b19ed00766148567009d00663308c29134a2974003845116ae27bc315801d112e1d7400c8091033100760038451185214c43278661134a297425f83170c5605bc38184b9003a0b9c01085430dfa1a845fb83f5144a2ea455586f5088e0a1412c404f97ce0e1c332404798522efc4f78a5d134a19846bd81450dde194a021c0a1008d0106125826680730aa42ed4021815a02c40578276803b30a425b89a5008100662e88042802f0534612400b800e0c7425d84e0800f001c00b8315001621ac0b34007800e005c18a870d184d005e6158019002e007410f80210072073c027887b19e2001c5ef8b35184e2d540288a7b12061d943b086930ce1013e0e78b1110f6309a021c6ef0d6d00e6010800b003221ec0b34021803a005c0108605039d008600580170cc200642a0801d000e059c5ab860511760dcc18980488033005c00e821f1852297400c80210072073c3368c09185229740038b350ec6223c1a78b2107c6179c55f825f17a21e8c49e8b53087e187c0cf8b7f039a0d144528b7c807319b4003800b16ae1cf460a8cdb0eda22bc13d890b0f6e1a6c09681df0a2200fc36286d50d6a0ba46c84021803221ac00c80171852297400e821f134a001c5ef873d16ae002c0b38c291176128441e890b045a045c02181ae8033007400388bb002e30a4330821f17be269453f86c70775005e00b8039082604fc03a4017807230a400c8431002e013c010805300ae2cd416c8bff0145015e00c803901da005a029c017039e007200bc007185200845ab876d115e20f44858bdf0272005c1a78b9501aa0b841ac81970221005e00c80530072005c05b4053803202d401c4021807200646a383a1073e0c0200ccc29003a087c00380190cbe00845ef813900a62cd4447834f0bbe0e1c25581f50b9215f42b386ed123202cc4d6806680a700740e78020804f2a2c15d8be311a100860038019116230a45ab876d107a04e404c8039185201fc00c800711621db45ab883d0e7a13c45f585f50cbe015c81c80b904f6001c1ff83c903ba100c1d0839f06720cdc48c87dd16da35e40d24019810600e430a8c2900fe3db46dd8a331b9e05c4175800b1d120ae476480f90ea22ab42598fa9003a2edc5d0851b1ca2008403d81551f7e184423680191c7e014c013903880ff345400340398016059c435800b02ce00740e78c2716aa001c01c839506c60cec03f4039984e001c68a8c28803b00744358c2b0016059c00e887b007101ee448807a80730074435803901e630246148a5d000e305466c876d115e2f5c49e8925027226945e886550e5a2a9c6bd40f38072001c6148c2b003a03cc4358cc10ee623145ab873d11762c9c48589a5022e046c0038c29003a00e40798c2b10d61cf46608773118a2c9c45d890b134a045c5ab8bdf14a21f74021890882372c7c0218a530fba059208bcbdf12ca25d44b98635055903ce6148c27141a002c0b383c2807330ac0e280388147001c09c8b3503960d3c447876317be1cf46f58369155e0b8428e89d68073028c00e8c2b01e6045c24180391851045e0798c29000e2f7c051801d18562d5c3ae8431031633941db411193a21152084c77b0af103ce00e800b10d6059a051cc2b038a007443580a281db118c01440a3803a)) (q (ReplayFast.packedGroup 6 0x9d413f8bf707c901e6139829917ee0f9405b406b812e30945ef80d1013e218400c816700ba0324003832108b601e45fb806b16ae1e7a03cc401081601e4215827f04d1025e04f8c250e7a2f7c00c816700ba0324003832116ae16fc06b8097000e032400c816716ae30945ef88610f6a2fdc06a879f00d5025e200840b091a10ac04b827f00d602da06ac321091e12544f08b1d12160cdc17640b7986a158c632409f819202e4003809f00ba0344064800708b602dc190805d04ea09fc5fb840b085615fc61340b784d209cc32f829b17ee0b8c05b409f8b7e24ec5f08c27120630a413d88190dc6309202ec0d5184a09ec0688641003214d406480b91852001c190805b0a56027c106820b0142209c1348135010a197c12e8ca10d2e2c240e5805c81ab14d42a9852a81a321ac06880b90181034600380c9163a30146188b2718490306003801902ce2cf404c87e90e6e30c46128bdf0e7a2b6204cc0c1013103260b780068173001c0b780070e1e02e449a8c268173001c44d870f1496291c528845b094a21ec11187b50d4e070c62a81f8816f001c5898675184a209c67a4071818601c2059c17f001e004c4fb406580ca3462018cf570c2a00c43a840b184fa2db464040af89821daa04ecc29082e0e6204ccc29134a297406380c9045901fe61488b50cbe01ec00c8167000e0c7406482230fae03445008a03044901d6614825d18aa1db45ab865f00f61fa40fc8b91194e2f845e487391052341c5fc8b3100ea0d62028c07b18aa30a41c38b570cbe302403f8051016e1fa40a887a28107315432f807b094a020c03f8b9080f330945ef88610cbe01ec53f807f0f221fa42148a2c80b7001c228811c808b001c64d8b9e807330a41c38b7b1af500a6580815f0da50076543865f17be16b419185290cde125c4b1810e803300640038039003a309c5438029120601144688c24808b05ec2454029985600a40038c290e1d00e66158019000e051c01c8c29177e18ac446801d184e240c5aa85190cea30945ef88a301c60ebc19d8cb504e20e3427d8a9b0396147201cc0070e1e00a66158007063a0064014845b098e2102014c029003200746138007070a309413d8a30805300e4614862b177e1e8400e8c2716ca0904481888d0f5632b41fd872311461ccc1988ae5087a0dac2c48ad30c861db402d822a803b007413d89ef0946006200ec88d003a197c11d8c250cea006200ec0070b76197c00c80991852302444680790c4a032406080c7000e131c6158317049224ec04e846700522efc022801d09b22a2c1d18408813330246158083800e2e9a03fc8b50bfd01e600385bb00322234615807900fe0314061800716322c1c61484c7062e23742138bbf033a197c28380e508ba350a03fc007160e01e46148c2b062e08fc2288899003101ee32f8c9880f3001c2dd800718560c5c6048d8680eb22d42dc85eb136e07941c14071818a1122022c0c70089006e2f2810d1155005618a840306ba0d6c0b9854b14b500264f78c2b00e20e7c1d08b6d072a30a41d18075001200543b680d5050609cc2838b5700f6081403c807f00360e74041839518520e841ce8457025208741b2408383fe020c3118a2e8107002400a8075185601c41ca8c2900f601e41d185b080370cac5ab81fb0036272203fcc290d52318203dcc2b00e20054141839f07422db413982a7017201d4004876d01aa106c01d831500f60a5c40184d5144e3704298845908ae11c45a6807f11e101ee0048b57185601c41ca8c29002a1db41fd8bbf00f6188c27e88e1049d01ee20d80d5062a002400a8c2b00e20e8c1ca8c29073e0e845b682831bc2141c1fd8bbf00f6100c545803b0c5601d43b680990836035418a8009002a30ac03883a3072a30a41cf83a116da141c1fd8bbf00f6100c545803b0c56131c05786651446020a04cc0990182318c3538083110a136c16c409998522efc4bc838719d219943a684db047d01fe0d685f5162901ee5ab876d03d6153464880828007179448988e3000501e6102876d0a0e17941c1846101fe32ec1b6407181aa01c420d88d480e301fc61480710e2e0052038cc2b01320a5c00a80d50506002411e841b00760c5426a840b100610ac217837b13de327c2a9807904ee05bc5b6807b00e203b409781db034102665ab801500fe30a43b680d5100e0c541fd8bbf0076089c2a6862b1b8226946f7867b0a0e0b9c33281f50a3e13f41c380f50b7101fe03f801501aa30ac0ab87db184901fe615801501aa055c604876d18462d5c00a80d51856055c3b6803b062a153459c837b013226f203ac8b5002b27bc615801500ea035414180090586306c0ba887504da10e44388c9f05522f842ac822100fe0acc464407f80f208145ab8af30df237545a48321125a0d241ff89f503f101e614b841b00760c543b38802802b27bc03a8c2b01aa0a0c1618c1b02ea21d451a826d08720aa403c8c2b002a035203cc0790162106c46a4079801230ac43a8bbf01aa106c01d831511520b8c31589a500fe2d5c6f78ad50a9a2cac62a866500f20e1c5eb8ca481632ccc56a407f934a106c06a8315007618ac1718009185621d45df83a90f9a2d2c038807f00f22f5c5ab8def194a02cc51f838e80ff087c193835106960b9c26d88c680f326945df8bfd1482294c5f880b1068a) (ReplayFast.packedGroup 6 0x240c030845b0a9601ac1ee8c3f11be1fa400e84a516aa2b6a00ec00702f6198400083dd11be269452e8a7f003a016c0ea401d809200e400e8c2480c3309c48189a514ba29fc44d852706122d5404c8be10aba35ec3f4873315b90176003817b00d6152c0694049934a29741ee848b11be309427b822c805728544bc400f800e05ec61483950a822f3403c400180560e540008017001e0674003831d003221ac61887d30b76059c61282b105522d5c218818b0e6e2f7c39e882300920592015c001000e16ec435802b0002005c007819d000e30c43e980c116ae309415882a90e1500ae000801910f621ac0b3400f80020064614887b10d6059a000c00904fa003c030800110d60172000c00f00020c844274001801e00ac0008227184e21ac43a88cf16be246c0338b1e80c330a404e8541082e020457c83d100b2023c1ba405d8056003c0008227184e163c43a8c8d16be17a4033835280030174399802b10ea003c1138c270b1e2d7c58f806710d61edc0398543083600ac000800f044e01840ae818715660b9c3ca82d280e7334c0a94067855221dc1dc4061984e163c43a895080bb00ac43a800f044e309c2c7805d1a2217ec18d806114ae25445b68127053d0186007841b04fa01dc37f80e70076038202ec02b10ea003c1138c270b1e2d7c58f827d181228a46128bdf00cd01260a78c2503ba18e40be40478a76107c144402b801e09f420d831d0816011c024800f063a106c20588cd1042116c1d3880f0352089c6138c470eba0d8c0158c28809333bc612404782de30c43e9803b10c6309407480e11042080c0a940458ee61d645f74001801209f4000807d06cd0006000800f184a089c6138aa507ed0006007822f0002003c2688c0302de0f145ab87288003106c1138c27000215fc5aa8591047a02c2000c41b001214fc28a800f045e300c18e8a7d0302152c25f8000801f003c1d0839f16d900ae5af898902822fd2007c02b0742003c02287cd0d0a106c02383a10056003c02287cd157a0abc14e8bef072a30a41d1827d00ba1cfc0228abd05562fbc3b6841b008e0aa4024827d157a0aa41558c03184a00ac02283a1001e1f34023873f08360e5461483a301261f043de87bf0f860184545840305ea28f45398b7d1af501865f78abd05520aac6018c25005601141d0800f0f9a04940238061083607fc1ca8c290f821ef41c38073184e1594604867b0f462dca049cbef0eda106c09282cd184e0c9c01d8102809301241548a8b080629ec61383c916ae0d82024c049059a071c286405d8f4a00ec14884cd04a6041c61a80e1085a066c52e8085141a15245278c2680931cfc1d0802b001e01143e68abd17de1db420d804703fe300c61282af053a0aa41ca8c2907461f043de8387093e01745af80b5119623f40a1897f18e217c44b382530a7607d4516861700921a0c38f84dd0ac602ca02ecc2708620172039cc03184a0e8c1ca8c29157a1f043de8387093e0e84015800f008a1f345f7876d0836011c09282af053a09f45af80b5028625fc4b3821304a607dc1c58389016e0122030c73f0eda106c0ff83951852041401b8a9916be2624166813907f2050c3e2849d19ce100c2fa85f1151601841f881f480bb033c1e4404780562af41558c03008e2fba024c1ff1806309415f887516be146443f80490d0a050c2f88588809307fc31f81f50be2050c342404783fe30941588315184e02fc0494045980630940228c03184a2f7c55e82ab17de1cf41548d01008e030c06387e915b1011e6128bdf0e7a0e5461483a316ae1db4568883d11f60e1c62b81f9147a04642a4404587ee309a015c3a114ae0e7455e8bef083600ac6198c2701f60fe420140178642001c00c80b9185201241d183a100ba005c0b38045073a152c5ab8047012e09ec148804302d60de458e82a90e7e13bc02587b7194e1ebc1738ae30bea03bc0fc83870f0a150c0398c7915c22a4427a409796ae0174669404796ae0174669805d002e0e14612801902ce25844b68903019201241d180b9012e031402388450d5d025e614874d021d01160038b13064202e40648049002e00cc00387b5074601142dd8759012200640b38c290cbe177c3ee80ac808b005c19080b90192012401980070f6a0e841cf8c29168210343fd85f50eb20f641c18ac10f060422019c00700321ed4007816707420e8c1cf8c29008a131c13d840d00661fec5ab89e911e217d42b6865f00f604d422787dd115607bc34f87e9021e1bc43798bf911d22f645be81e11569005e02480c9000e005c61c8078802f02e461480071276309c68a801680ff09a440c802d1b1d01e6435827b0b4a10340a68c2f184e17d460c406b84f610340198c05036615b202ec05d0192001c00c885902cd01760a3800680a322ec39e81ab18ad0126003804900ba014422d84e706f10146024805d000e006458e8b1300a2012402e80a7015202ac12580c9180901460b3864f085e13bc6128beb1a7a17d40de404981a2032405c8c29000e0064035800709760344064832109be224c2aa845b1626014413d881904d230bc612865f009237f467a405181a2032405c827b04d2014403f807480d7309c0b38903150e2d54005845b036e14640358bdf104e33d432d86ac80d70534612405d8192001c00c832100ba027c0b3806b00f2))) (q (q (ReplayFast.packedGroup 6 0x1400b871710ea03ac613841b11a9007659982c7017607e43178a2e8033287453c83b2801f106c0074017803a000400389ed07720aa413e8439002e002c00c8bef09b62ccc01d804708360c5446a806908160d2c4d280a5003e021403b808716d9007e0038009048a106c13e80e1172e01b45d1401d800e001443a8ad50002001c4f683b9055209f421c80170836235200bcc27150e005a00cc41d14ba165446a801790ea309c5af85f30b1e091c408400f950e2034603400b800e002413e8c29072a150420b808115f202741e88059011e07dc005803701c1002e003800904fa30a457c8541072a105c04083d100b2027404781f70016003c00086f501122bf4330801700be009406c8bcb062a190c2d08b6d1699005e0038001184e005c68783b8802f0014402400f800e30a41ca80cc801730a444d4005800a001c00080150d4e197c2bd4005800e002413e80010af600141ca84170102195c00b89d50016001c1ca80010012195c00b89d51516020420b857b0cbe09f404d803b01c1002e613801f184a0aec37a803b01c1001618e800b003200740028001000e15ec32f8c2905e20c240508023001e07e200fc0071876002420b85410af609f400f88070a8d005e1ca801506520cbc61386ff0be62a1c5b0400f9852001c004830904fa05bc00b800e804730a43138029023e15da007c03b004d001600e80190016001c61482f1001209f40b78017000215ec32f8c05002a116c2328467000a119c00e80191852001c004827d02de30142a1852b001e1cf439c8c25042e26045cb854b065e0e1c04280dd03f602840958400801f086c22d857b0cbe0054011800f0fd1008e5f08ad8800b001410d873918520bc42bd80a1004500160028329065e309c37f85f316ca03dc5374005814200ac0f980770dfe190c01481f9000a341c1af8027099204d401a81a7041e019415a40298dda04dc0148440805730a42bd89c9005e17d401381f90ad604dc014ca8b148a3392013cd0706be13241b740239852197c1c38d7b0aee0d6434885b8803b006400e800708b60c24000857b0cbe05bc00a8875083631044a3814705c6022c525804e803b2d5c6694019800e00042bd839f0742006400e80cb0cbe21d41798147184e2d5c051401d96ae334a00cc3a3000e30a417880010af6197c0b78015070e1e142a1821b001e1a7c50d8c39139217d445586910d3a152200bc0af01b60d9a005c0070016005615488b50771002e00a8001000e15ec32f816f07ba002c614804504fa01fc2ff8b6300a6005c00c862d140a175433181f9021e266c1f940198436106c01d84c716ae0d2c04889dc802b0054003800b0af6197c614821b001e05bc13e807f008a2a1c2f983830032310200acc270016001c2bd865f0436003c00b816f07ba011420d8c410cfa00ec263839f07422a2c00a80190baa0d2a00cc007073e0e845478abd0746086c614897f0f7a1f0c5fc89790a862eec5da8bd9143626dc61c80fd1865005e0058c29000e002413e81350e421c6c0fc8387021e23a400b8a5d134a052c42a401798520e1c0fc80010436001c004827d002e26c434f85431436037c118820708ca100c2a5808501b62a3c54586790d4211fc55e401798520e8c1ac80a1080217ac06f88ab0a861a442bb400f98521bac0078c268017001c0048afd026a0e5413e83bd082e000410d84a505c6243433085ff0fd2002c06588fb141e2c3c5ac81a9142d002e4bf81f90e661b82003c001000e002c00b8c290032059c00e84a50e6e2d5c6698b9100f616ea00ec6ed0c6e2f2c38740178002001c005801902ce00745ab8017033a0c7402187370552008c59a8a670eba0f7c02b85bb0cbe020c43f800f17221fa45a0815112ee1622011c0070032002c0b3804305521cdc0b78001003a2d5c00c8167000e0c742dd865f00f6020c00787e91722329c5a0873f00ea05ac019839c803b1cdc62a400f8fba2a440ee400b800e0c7400583a1001e309c00e82cf1852009c0058007063a00741678c29001e309c0fe802303da0534612402787561b6200ec00f184e0074003817b0cc2003c613800b0742005c000806108b6009c5438bdf104e19bc18184f71351009e0a68c24803b30a4252836308ee1ea4168400f800e16ec000800f14fe198400b801d18122dca00ecc2906c6020a007c00700160e8402d831d00020b3c2fd8c291516003c32f87ad0d02010c61282a917be19040138cf50e6600a2007c5bb000d002e003817b001e0074015803909e60174016800b000e003c01c84f300ba00b4015801d02f60c740f1804d175e17642fd83390b063092005c54b179a002c29d85350762010201cc02b00b60074007800702f60c7400b8c2712062a1c5aa85970aba17d401c806b03c619e41ee80a1166a00fc1a0833d07ae012c30f8627096e15843f4845b02a100e66138903002e2a1c5aa855d0056003c0038521150e240c68a8709184a18dc445402b8056005c36d402b800e003c279805d005a0e7c3fd401d801e001c0bd8661003a0e5401583ef09e6017401681d5009100ae4d2800702f6309c35c8c25141a122a00ec00f14ba001c0bd8661002e007400384f300ba00e402d800f134a297453f800702f615042528bcd00d60f740388b35005500e602d800702f61984007802d166a2854024401d984e) (ReplayFast.packedGroup 4 0x2214190805504b630ec1cf8fa90bda394430681bf003602544698f6d0c2a25741d888c1006233440bb81d1123a01bc5c28fc71ada25ec4af8291004624ac01080f0804707e400888e90696200c55c84cd0af2150c2db401986420c544d14011821e0dfc4b44003801a007c6128001000e003c43a8015002e002c2b7802304ba2d5c1d980191446288450f801116562cc453a87a718de07e405e8517000500460008007000a002c00b801510ea0074007801f184a0034009856f00460ecc5118a1f004e2d5c20d827d00220c7c01285ed00fa192c05889d902da17d401e838309b6271c1e04027982a0b644548885138a0e1c2548c54804b106c012865f0881004e01d8006801b0004003800f0836005400b800d002601dc1d086ff0f2a0e94321867b0dca00ec012c27d02f1007e0008007001e005c32080250002001c0058875002e003c320856f004604e400f402580ee106c13e803b01c21bd460840238016001c1d189a506b234440ff8a56803f19042b78b5717be01441da846e803b007c0028b330016005c0008717000e002443a801504fa2bcc16c8b57079e21fc442815710c21e9c00d801d18aa1ccc1268062803b24b41908387003a10744a48c0718a6043a00ec38711d6129c2a48543010a0d9c10381350039007e00383a30016)) (q (ReplayFast.packedGroup 2 0x9745ab801b0002000c31e86370026007c6128007003a003c20d8015002e002c26d87a70022030c06285e50ad50046008801f184a001c59a87a709b62d5c00186430026007420d8875002e315463487330ab2309c27883150f960d2c046835506fa09842914011802200641a5401b982a0b644a88fe917e6) (ReplayFast.packedGroup 1 0x6158001000618f431b8013001a001c004801f184a133c6e787491d120ae42a28e9f003a003c20d8f57000a21d400a800b0c223efc00b827d0a36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40080000000008000a000000004000000084020000824200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40080000000008000a000000004000000084020000824200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40080000000008000a000000004000000084020000824200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 50, 53, 59, 77, 86, 91, 122, 157, 159, 175, 215, 226, 229, 231, 235, 242] 0x408a40080000000008000a000000004000000084020000824200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
