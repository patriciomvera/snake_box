import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x102159) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a29451825) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd0d9a244)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a3144684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e634c59873)) (.fork (leaf 0x1101a1) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc758723e)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x124818)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xced96242)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ba354668c5)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbbd702de)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x103145) (leaf 0x6604c)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3346288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc658523e)) (leaf 0x3783f0600bd1742b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x420740c815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb9d6c236)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x10f19b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b9370)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac578ab)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b724c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbcd722e2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x104a07) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x123896)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b45282d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe24e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da374668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5563234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3646b897)) (.fork (leaf 0x10716f) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x120890)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043f861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb956b236)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3746684d)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc758730c)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10114b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc48831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1171a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10317b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc6d8623e)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb6565234)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10a16f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xce595242)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba56d236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d1)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd259d338)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11519b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f87d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb8569236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213425845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c678c7)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbd5732e4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10817b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb4561234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d452895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa416b453b8b8229ea29bc3ff080e028421682de89a70ae42694535891a123c3534533825e106a292c3030c3a196c30b451f8606076431e86168a3b0884562821c8a3729ec4898a2b14be1fe44488b21112514563a8850e8a2320c458f88348a1f210441d82e08a1b2764417450b89ea1352284c917123e2a2227bc8cb09ed141e4868907151114161a4834b05ad13fe150889709ef233c17044d385660b5a268c6b116021aaa267c4f509ee1cca266c5c114e6030c265c0e901d60b7a264ca2f09b5131e27c84d4898b218443282d88983135425dc34506860b5a150ca7b11260a8444b43dd90be0f72259c31d06460b7a258cef11e010e761ce8d3e895f0e7469e44ad873a34ea255c39d1a7112a61ce8d3686ff0dfc62a44a586fe314a251c37f18a111fe1bf8c4e88cb0dfc6264385870a311a22fc385188911761c28c4288b70e146204459870a30fa1c7c38f1851113e1c78c26889b0e3c612444b871e308a224c38f18410f5e1eb8bd2888f0f5c5e8444387ae2f3a20ec3d717990e4e1c98bb4875f0ebc5d24413875e2e8a1dac3b5172d0e261da8b9487072e1c1c1838916f10fd61c18b74810329ac04043e581320f7e1e780dc87bb247447c43db8d622bc4357434186820b5a1ecc6350d5d0ede17f85bd10d616e21cecd33000234d21ccc73b0e7a1cfc3a082e110b2216c544402b81ba00ac070405b94f20ba402d82f0871f30741818c1e870b30ec3208c3c870330ac5598c2c82af315c0ab8c5886ff31241878c4a80172f5c00583bd07ae301c1bf8bc517a62f8c0058c0917d22fca1bfcbf917762aac5de400b87b20f6c1eb8bd5077a2f1c1db8bb9075e2eac1ce8381070a0e3c1cc837f00163bfc77e8b3a8017002c5a4437f86fe2d5a1ccc39916c10e3e1c78b6e870b0e145bf438187022e3a1cec39d17390f6e5eb8be687b32fa45fb438387062d8c17d8b6487070e0c5b343d797920c1c5e543bd87260edc5db4393877a0f5c1c9838907062e245c58b8316ee2de45b98b6703c62d921ebc3b517310ef61d78ba6876f0edc1da839d17350ede1d78ba8876b2e440018b92875f2e7c17f8ba0873b0e041c98b8c87030e141c08b7c870b0e3c1c28b6c871f0e641c78b5e87330e641ce8efd1df62ce21cec00b168d0e661bf8b5487270e041c48b7a87030e141c08b6a870b0e3c1c28b5c871f0e3c1c98efb1df22cda1c9c00b16890e3e1bf8b5287130e041c18b6887030e141c08b5a870b0e141c48ef91dee2cd21c4c00b16850e161bf8b5087070e045ac8383070a3bd47798b30870b002c59f438386fe2d321c0c38107063bdc77a8b328707002c5a04381969e0dfe5378b4a801729ac59e400980122bac005435580122ba4005435180122b9c005434f80122b94005434d80122b8c005400780122b240054005800a2a64003430f800a2a5c0034307800a2a540034003800a2a4c003400180022a44001430380022a3c00142ff80022a3400142fb80022a2c00142e194e229b454242df94de29ac54142d994da29c454042d794d629bc53f42d594c2002a169ca5500150b464fa800a859f27bc00542a79266002a152c7f5000d0a8e3f9800685431fc4003429f8fde001a14ec7eb000d0a6e3dc800285331edc00142978f6a000a14ac64d000d09ee325800684f3192400342778c8e001a138c645000d09a6321800684cf185400142658c26000a131c6110005097e307800284bb1784003425b8bbe001a12cc5dd000d095e2ed800684ab176400342538bae001a127c5d5000d08ee2db8002846b16cc00142118b62000a101c5ad000507d62d4800683e7169400341f18b46001a0f7c5a1000d07b62cf800683d7166c00341e98af2000a0f3c575000507962b9800283c715c400141e1800e15bc00241df800e15b400241dd800e15ac00241db800e15a400241c9800e159c002419d800e159400241998006158c00041958006158400041938006157c00041918006157400041898006156c00041838006156400041738012155c005417180121554005416d8012154c005414d8012154400541418012153c005413f8a96002209ec549001104ee2a380088273144400441378a1a002209ac50b001104ce2848008826312cc0044121895e002208ac4ad001104462558008821f12a4004410d87be0022085c3dd001103f61ed800881f70f6400440f9854e0012079c2a50009033e151800481930a8400240c7853e001205cc29d000902de14d8004816b0a6400240b3852a0012057c269000102b613380008157099400040a984ba0022053c25b001102960a08004814704fc00240a1827a001204fc13b0009027609c8004812304dc0024089826a0012043c133000901fe098800480f3043400040778216000203ac0ad000901ce055800480df02a4002406d814e0012035c0a5000901a6051800480cf027c0024065813a0012031c07500010186037800480bf01b4002405d80d6001202dc06900090166033800480af0194002405580c6001201dc061000900ae02f800480530174002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13e426041138606057409481128e4f37cc6fa862d0e4d1eee00087df0f75204e0aa86fc8d231ad4348472193762682285c4f30e4112d61818119022501ee17f809300f509ae000826f04d5013e025804f13c21a9a219c30302b604ac08941d9839e07621a3ca7d068e131a1a7c50b14f90c9e241834f08660c9c25a481186ce2b441b4480f8bde1b7c1db480b80ba00ec072480380de01941b247f780ce01d41b2470d86d62aa41b2470b91f62be448144dd94ea1c34579870a82870c3c21781250352046c0a144d994fa137456284d88b37166c07144db89b629f23fac4d514f91ebe26e8a7c8e131c2453a47078e0e29d2003c0070f5d1fce00087ba8fe30d3c4fb47ef86a2295a3f6c0050fed15161aa8544817f02fc53945e3860e178a3f5c89914f51fa644a8a7a8fcf000413547e1912e29ea1a6c34d12751f4640b8a788f9f205453c47b98606044a1f0c34d07c1193e187864e8f6f0bfc03d40c3818629ca3dac0bb14e51ece05e8a728183030453942e985d229e23d8c2fb00591eb61738a788f570c3c0a147a9869e12d2038c00300e1185e181861684c3001c13042f185e229e2177c2ef14f10bae1758a788f43203c53c470586aa297a372c81314f100260048a628b731c1453a44d789ae29f22a6c2ff0b711136004854c886f10cc21b8a8688870c0c37286390c2d0ed622683b5182a303460580f114e50ed62218be917da2f5c1da42c38482088a15ec2bd05860b5a3c8cc890d7a322a293c0090a4e15322bdc2fb0b2a15ea3c7ca7301de02f21ecc6b507b11e2e46b88df15111e2602f82de8f0f276c4ce46ed8dda2e12272c4e51d891e162728ec28887110c60146b18d622ec2350c6a1177d1dfe53d87cb122a224a3baca750b7e1dc23b9c81114f11dc653a873f0e111dbe2498483150d0c966d183251b491db666d874319b91d566f988d11be902e653c82e901720baa3a9c6cb03821d46170800505bd1d3668c824b1a2d1d1e6748cdb158e3372395cda310863692393c8d9151112de25d84b706c10bb61768a788e4b02ec53947218522109238fc12f08451c6653c82f1153a0bb238bc9b5133d1a26287868905c11c5629782228e2723344648a888e23142c53e45c18b821c0e53980c3153a02fa380c4910296118237fc581101d1bf6114821a8df708a410d86f983ae075416b446788ce070c0bc46f78c7e1a9a37ac6710ce60b62379c4970c511bc617d857a8ddf19b433282d8877b29e44d98816872729d43868afd0e110e3e31b873d0e610e16435886705b10e0606f8aa901c90cbe6d1832f1b490dfe47e8b2311f1002e1c086ef06fe0e141d78c39071e002c5eb839317be2fa45f8400b97d20ef45f98c050016306a377c15718c50e0663a8c730dde0e0463246ef875e30d422f84a5089f055c63043af889e1bbc2218c05075e0ef45fa46ef9832110c6008bf9182e30345578c0a88870ebc5f48bf0876b0e0c5ed43af87060e4c5f0438388861bbc37883af076a1bb41c146f18d622eca377c6a117811bb65c0859917051b9e69280071a4d1b8e6af80051ac11b8671783d31c591b6674b847d1d31139653e8ec109ca3afa223cee106aa3b8a1ebcee900123baa1dec39317ca0f5c35083bd17890e4e22386d90d620e4a36cc6a117851ac65d68a750a762eba352cd5305263542351c63f0f2e1cd2350cbbb01362ef234dcd9d1b6236cc6d18da51b2e2b6c6c7469785c21a5618382de8d2318d435646898f8e205a343c4e509b919de39f873d0a1d19ae00082b10cd519d62de8a7a8cd709bc13546618e1629d219cc9b5134509de19c884314f109a653a827704d21c1a32dca7503ea0b8413c82950e0d1936355827103ea0b82325c6430ea6153a324c89114f5191e3818a748c8b070c54342718d4e09c435546438eaa1d64287463186760ccc16f462d9be637d44708a7a86830cf41a0462b933e2c344d340b586c202d41b346298522106a310c15508de05e230dc94712920b62050c26904f21aa202dca7905e2016c20383ff01e6028416f46158efe29cc01e80bc8c2710b421782de8c23215c42e82e08c1f29ec44b8b1b1131183625982ea8c17224c53d45fd89ee0d8c2fbc8dd11c60b822f4c8dd11b2238c17086c5151111f623e89bd14f11786217811b0805177e217811b0809177612281470a39176e342817b157605d22ecc287085a175e2128ab5083d175648c89231511174e07282e1000a132a2e8c08705bd00be0178a728b6f254c4a882d88b6b18e429a45b3991e32922d8c925120916be3e088988b5b226c53d45ab848a03922d4cea9069e3aaa2d3cac10435169673c8e7b130a261c17045a3849a03922d0c2e10b3f1f1c44d459d8f4a1ea406f459b954e037a2bcc657134515de6e38dda8aeb38ec1a68e3c8ae727844d4456f9d9615ba2b8c24501bd15762ae8ed48adf1574769454b8536152a0ecc1d914ea15b639e87368ad71b7430b4557949a155a2b4c9e11341159e35b86ae8acb1adc35d8a888ac739e42188e7a8ac320dc57888348abf203c53c455d9d9e0d44768455b9376197c4d045598ff620c22abc63f0e5915560e782188aa7195c4d445518d4e2c14354454f907a20fc544454b84be0b622a4c7dd105d13fe27f8a7a8a8f108456884228a8726ec32b89e11341144e1a885128a83136453e453f855e) (ReplayFast.packedGroup 6 0x1b842ae885b089e15bc2524a0793be0022214c429150d281611485dc9407073c4f58af503b11f0e3ee87c3128e1fca500c73f05c127fe16082bb0df11946328865505b127f665d8cce93f727d458e89f893ef29e42c189f693f3163c4f0883293ef26ec372c77316321b924fac58f13c220c24f9c73f0e6527c62df889c93df10a4242842293db1cfc2e387328433086455d821e8aff15fc37849eb8c661cf439a49e394f226cc3e581f38f4207cc3e845a194f613fc27b85bf0b41275627b82e10f8e1faa4e6c46d0e01272e53d87cb145a182a4e4c5cb0a99271633786fc83b318cc0ec49c3945e29ea4dfca7b0b7e2132427c84f10962a223bfca7b145a1dfa4dec77b0cba1dda4d1c9d11356269a4cdca7908de00f4174499985b2199c378499783a6074448949918e6a1ccc31985c50a1d263e31b8734931b27740044987839e24a2461c29311860d824c2c77b0ca61dda4bfca73006e04243d9497d82f22ac40bf4749817224bc0bc47458a1e1d243a2497b93ca1bda333c6670cc60b624bcc15105ad1efe3df87d30fe525861e283a092b7275435d86aa92b320bc418829d0c99197632e865905b1255e33489e1133925561758acb05dd253e53d85bd145a213653d87cb109915b631b856c8fb30b8428787d9106d2536312870692971dec32f87768d131a2453c49458b8a1cfc4a0c73716061cca49fc7c10f7524e64a089389277197c4da89a892731f143dd4937851a1f9a49ac11b02f901e603c87f49267074c0e882d6825304a43dc493182ea2ae40bb492f835206b416f492d878a0e82494c23f0452051c11147178cbe1c5a0b1c03302c61ec22f2c5e50a99245648a8a7a92270b1416382d68e8b153c3a2850e92131f743f947cd921e29ea13ac2750f9a29e242bce031bce372c6e9484d94f6242c305483d9cb239ba255ce4d1c4612aa41ccdf91c1920d66e78de8904f373c6f148259b5236fa40dc4131b25205e6bf8d928dcf35fc6cc46e38dce1b8a40acce119ed1d4e6708cfc8e9b14e466546ed996e332a36cccb719a111962328ca482af055c64046a598d2320234bc15718f518ee6348c7a8c1316a442b8dfa8b5316a44268de48b5316a441e8dd08b5312a441c8dc08953116c41a8daa88b7104c3a68d94882716a4209845b095235222d4c6a51b01104e2b58413104e343a2b5c56b104a33e22b5c53d1036338a29ec539102e333229cc539102a32e229cc4650dda329a232c45908ca324222cc15708b231f20abc44902ae31aa016c00f001a0bec026853f00590cee19d884910a20ccc34b44b18d8606e43a944a18cc6250c181863b0c3e15aa1aac78306aa244c4e28a2b14bd0f5652c8608810b0f5404243b38a7a12821c4c5390765071e29c81c6810714e4041438387062ff41c486d9182511261c1844909622ffa272c5a909c921762d4885c90b3216442e48eb9cee3a1a474ce751d0d239e73b8e8491cb39d474248df9caa399a46bce551cc9232e70c84ae914f37c4703489b9bde381a44ccdf11c09225e6f78e04912b371c6ee48939b92376a448cd9f1b69222e6d08db49113367c6db48819b4236da43fc4a31b150e76681839c90fb34141ce487b99b233b243cccd719d921d666c8cee90e332b4661486f995e3312005c00b193921a60058c9a870721a41c18bdc90d32f645f743d79db20f5a252ced707ad117e76c8edc889f3b5c76e43af875e32121fac3af1905002e1d7800b190d0ed61fa8c6c875f21a422784a508be0ed41d78c3690d30fd4638486387ea31ba1ebcedb07ad1576766855c89cb3af4272485d9d7613923c2ceb90f09216e75b87848b533a542d448599d2616a2358ce910d611b8674786b08d433a2c35044af9c5612ba256ce29095915d671385750dc238d22bac5751c85215e6f0884d9b9a20f66de88399b4e20d66c8874d8d4a35f2251cd4f094511fe6a6847e88bb352c22e46e39a8e116a352c4a90e9a1b8c6a286a51aa91b8e3718d628e9b35b46b7439d9a2a0e72225cd1308951076688841c8dcf343420944a9904e12a43738d0b0e9a346a373c6e71a51209e67a882599be206e6648817996a205665186ed991a119663c845982ae319a224cc110711055e36c815708ca11646178c0f0891055e0ab8c5a8db32fec258cbd917d50b9e5b982e6888f2dc417343d789620f5c2238ee687af0f5c77744b189621b642238ee48db30f5c77645a98b523a9c36c8e9e8b5316a475846b18d623a9436c8e9c8d6316a475746a18d423a8c36c8e9a8d4316a475644af895e1b8471c44af8aea391a256c4ad0dc238da256c5751c8912ae25586e11c6512ae2ba8e408947128c25586a51ab912ae3718d6a894735b46bb447f88fe128c3528d5a89471b8c6b4447f9ada35d222ec45d08fe1a946ac447f8dc6359a22ecd6d1ae5116e22d845d0d4a355a22ec6e31ac9116e6b68d70873b0e7422d874d1a45116e3738d30889712bc225874d1a41112e3738d2e883b12b420e874d1a3d10763738d2c882712ac209874d1a39104e3738d2a87eb0fd425183b5186611721fac15718bd0e261c4847f08b6112c618438982ae3172173c41d0d421ac4209838907ea1bb205ece1f1c3a243c53d40bb94f229cc01e80bd01760b9c55286308ba7173c04d85c70ba517a647085e88a370d5428d44c194fa13cc260415d94fa))) (q (q (ReplayFast.packedGroup 6 0x2a1a5c1ce011d02385473884ad17032d0c7304b7f85221c324e0c77d13821c125bec12d14fd2dee246842296f317c42f782d896770a4c38645d182fa2cec2e848e191c21fba5bbc0470b352dd62378b7096e7000c1bb82de96e300f40bb460d94f20ab43064b6f8256106a2d7ca7b121616ba5b6cb5301c52dae3f187f28aa7276c2a94b6980520e02033c0df00ce03725b3cb61005602d416f4b659b1e36b46d7872b1af6205a151c7d103e60a8a5b1ca790f9626cc3e889e305470a8c1704b6181d2023c0704b5f8f6a01ac3d94aad8a622aea3cac7951559131e53e81cf098d2d766448c8b0372070416f4b5b879e2d6604c836096af05dc04e817896ab190431f841e96a703b40778a868247048c3dc4b5181f20b7a5a7c79d13092d3601a8b4b82a605da224cae908912c3649285ed11f12aa63e683d3070e240a507ce810dc2216a34bc30f05c111965868aa885cf2c4c63b8a7305ce2fa434b85b315f6119205ecb0d017a39246d98dc51b5a283a523cb0d148d28265868a08919702f446544ab9c9202f425546a1961a1a822bac0bd0ae9218e58988628dc7291437144139626291458584131b311176522845c88ff291423f487f948a21fa1facb1307e90ed658983b482af2c2c5898156875f2c4c1d7445b96262914585845a90372c2c5898a4510351d365898b0b0e9914f65898b0b0a7916a65858a45162616a2254cb0b162629142548dbe96932c2c58986968ad72c4c585856a968f2c4c585846488b32c4c585845888932c4c585844887072c4c58583828a732c4c585853919a121c6005887090df002c4374859961a2162272cb0d09c92176586885c8d632c3435846e1961a1b8246fce4911bd235e72488d6895b02f425644af817a386c2574b459c9239425a1ce491ca509d613a8a7a968329cc075803701852cfe16b8341167b0a341b04b3b82ee01640be4b3982b6057c16b475b935626c454447578eb61d5c1704b37845205540bb4b3581822a6c05f4a5b8fbe296a58cc7e916321f82599c371018e0b7a598cda3067636921bcc59713ca20ba1b8c37106f22a1a29dc53b14e92cbe15882b705ad1d6653a85bf0eb2191a594c14f0df9262673c89891cf52406120821e86431f341d28900863f0c7c1908a86964b24744824b21864a365c6bc8d82963f2c347398aa711d621743708b1d8aba216c2b78b0696371cbc587872c962f1bd44ce46db8db629d2434c9b3134d002e589886900162a3c63b400b87ea002a589cc2b023a30b2586c9e11d412c2e1738a72948b291453d4b079dbe0f5a4eac9d514f517262f385c90a992c1620d841f027e10a2581c15315bd1dce53c85810dfe0a7c3b94b0182aa2bf6245846095a324945684afb8f22319257cc2910916106a57bc6330d861aba578c15315a9262e53d85bf11c61922021c043005e1ec24c4c98b13120b8224cc499091a268249ac1a91269210642089f8900720cc138850e8fef200c3fb80c295db0b643778aeb8bd616443784ae9981a03c46054ae785b2187c3778a7505b2186c2214ae585220f041b54ae38bce17ac16c4a13948218fc50986ee95c30b642db863d0a492b7e0268ad4851f1f9c564828f15b327844174ad580621ec24f9c5c513e52b464f085970dde2562566c48d08c1253653a873d1299154e4dd8552959727842cb882e84f716e413d870895930a2c3f34a1b8116286a560c4e109bd2aee114815504392ae635a863307b528f653c850f1479283e6e18dd91bd6283a3e4ca790a1e0b843e487d0947728ec3e84ab3891e20c24e3ca791082271a194c32905bd2abe35a82e0955b1adc3554aab8c26100a554ce7311d62824553c5631d011ef63de87f2954b39b473f4a9d824a10bc2a3474b99b61d2c66e4a9994ea1cfc2df8a94952f10a42eb4a9594ea1c1c57d870887072fa41c1444787de108a173c447007e0b9a549cd831b2d1b3e64486cf19152a460a38a8a951f32240d88c8a951b37cc1be8df495170b7c4978a85806e25f2541c58f05c12a0642089fa94ff107c567842294ef39747364a7181320372537c44f094907b637b863f03d929b664486cb191529ae6598cba94d318cc35782950e6d299e3198735052a1aba532c03112f9298e42089f694c30f1452fc0e3016a132a127c24f0e6d1d3e66d874f19b917de6f985f71be91fe63fc860a849f095c12787e084b3097412c87e084b716b412d860a94bb0a3420d4a5b8f821fca276c239049210a2215c4ed0856107a52cc2c105760b5a0e6c1cb039a0b5a52bc239043929564188b1d1065271e53c8583138e1b92529c229028e0872528cc890d86322a523ce690ac623947388e81141129166a082751a8510a621584289487132c3d94a418c7e276c37b81ed83da1aba507c8a710ae232c70a88d7095a283a51fc09b06c1287e39d8a1e947b0b8434487c714772bb43e7498f8e7a263a1deca790f960ef251ac5bd05b1042629d87b482073034605810302120b7a519c28d0bad091e1238495089906ce0d987a894630b8427b8a2f8fae231a511c2fb0df1288612280dc943f1d045444a1d9bd6380250dc07d0f6d28667008e148c9b076c0ce81ef0c9915561208554822304445434a178a1e0b8450ac7d7106d284e2e6872c9423276c37b4a0f91ca394c5048a0d9cc239c47404a0b8fca276441b4a0990b2) (ReplayFast.packedGroup 6 0x31ae1c2870a98d32d146cd4097812e0d82633ca7b0c922c8c3f44c6394f6242c2d64c618b9e231a62fc33b0ac12dbe1488b6e8ce319c430b4c5d82b20544282405580aa00a41764c4f811e313a5a5c03116951a5e1bb88dd0d2d316e01f803d0f9d2d662808b5898b30a442808b5a98af368c3188da48eaf36c434d8da31b4a30846c188490eae315620e8ce519f5314e6d18c5196323692627c37d102131365578e5c98972d5c05d4c49848208a428e8a7c988f023c16f4b13861a0c041764b0b8dce21ea563c771158d291608c83fe8c131b0c354412d825a12d22bacabf0aea2c4c5228b0b0c12384a20ecabf08391b8e55f86e288972afc225487d957e21f21cecabf0739116e55f845a90372afc40d44a9957e12a2622c5991065290e5398b5714851a5e34b82de9567122c5594c4381e2038213fc27f0fcd31064f086ef13510d964ec89a6810f0d9c1b283d3052620da03fc08700fe05f261fc04b0f6130f6148850b0122106a61dc92512b1070601b81c1171130e63dc8c3789761502587c099173928364f08b0e80d30dac03483609127360c6ce869b110237144498dd7112e37ac4658e0111ca2f4c5068a08986b00f459b41938332064c2cb896e986725245e44c31924a17b448588fc960f374c6f688a71196239442c855d160e15bc42d86e11d0239c45c08bd31c02215c617c7551bbd29ae67487470eda29aa616c9490e2d30ae029838098532a342fb8c278006184a2c1ca790a1e1a242c1866a978b163c5e24a6794d22bd45334c258f2e1ba416c86390e6d1b4664486d11915308e2cb879d04e130866d188511b49307e6738cb10dd930762ca882e9837242c481432f882239a2194cda31b4a0cbc1944c19823a0ffa60bc58f0d721aaa35dc7cd1216266a284c6b70d76142260ac7130699304e2c888de9823026c3984c0f811a2a8a606c90b0e15302e4d689d3135118466d186111b493026311873d0d6a193a4fdc64d13f52e161d68b84980f18f430b4c05892e14ca601c099078a0d82600c15300592d0e51b87410e612afe68482331a0d0ebe5a183af0c0a31fa1d7c3af192d18166448c8b157e31da301cdbb1b7221b453d42658c0618141704235846a099416c417f807600a40bf4bff87420e9c1d18a8685030a043f34bfd85260a2c417453389ea14ca5fdc93d13b626cc4d448c581360a4c46283cf06c12fde0d781ab150d2c264d38b0913392fd6298816104452fce37c87b897e3324c3c88bef98ca1a946498c95151e31dc31d45a78b4e08725f6ca7b121e1f825f5c7a712462f9e5248008958f09ec17047f38f820e143f9496f8dde1a9a4b6c59711bd24066fe8dff0eaa377c413455193b6154246fc7a50ded21ee6d6832516c921d643d887519b633746698ac7198d235e38382030e611d160e789008c6f2514288850f0e8a18dc39a896f12da20ba02cc40302fa05dc02c8612895f12bc46f445d895e235a20ec41d08b90fd61fa8c9696870ebc64c48df9686237a5f2cb431cc5128e2ba8df91c2511fe23f8a45094636325f1c47f1b112d1623f8d868aeb15d45a244ad9c2e12b25e7ca7b0bee1b243628726846708cc5394bb18c362f3a0cac19517612f860c881831731280e36d8a02978f06545e349c58cd22712461c5031185261e29789868bcb1b7c2de85e4927f219c49f41638572058a38fc4f50e3d2b860cc8ae09777012c5dd4b19909218c442886968cab160432a46e5963229ea2ddc6d70b76170c2a6466b8dca29e219ec33d051a19aa32cc6dd0c3a196430b495592aa29e249cc8671271020629d80808d4b218c3524bdf811a03825c8c6d717212f76125824116352b9e5738a7488e311dc2388a8697b704545434bd994fa14b426b489d8f9628b444e4bd58f9629e25e9ce1509592f462cb86a680a301443d84bcf85b21bbc31c86d517912f363cb8958979716544ac4bc98c3e185a5e3c19110c21f8c5d84bc58d721ab2382ca2b0e092f0e125821c97832b8416c464794ea191c2dc4b918b7a2e422d5c04b0b552efe1e483a095c3064c0c486d515c12a860708aa101c52ef630d862a9197232c46b4bbb82922b5219bc33704ee2a1a5dcc459168e16cc5478c769547038455180e4976f37f4557cb451c2215d22b8c0530ae11bae35c8aae8dd31bac37482d88207008400f810314e52ed649288f897672ebc47d890b14f5289e5138704943337ac50c84ac84ef368c13b8da49763186c3e287f2866f36946d1833715b71cac53c48399b462b6c6d244ab907212aa5d7c86d14f5136e53e84d715ba136a5d6c9251757165c4184ba98be217bc2db4a15923a28525d3c67112a626725d2c47d134d14363f2850c97471ccc5d0caff0e61270e4e18a74973f10bc0938a7e973b09040704b9b829e054c16b4b35966a29ca5ccc9db161f1bbc4ce4647961e191a080c4290202041c3094b97819e0b7a5caccc70eda333c672444994e62fa42244a0d96862832507ce71141d108e4858a78816f106c05b842297271ad431986ae90e721cc43b82d8972321dc2e6854c971f059c00682b900662e3221bc0ed01de10dc265474799d61d1c6638cce971b1ec416b4b8b87a62494015474f8e961d3c17046558caa15ea3abccdb0eae33725c4c22902f12e1e1bd8512837f29e4235860c837706ec0df8a868f6f02543db4b858756)) (q (ReplayFast.packedGroup 6 0x18603084e11126089c5a9822f0eba1d8c5ba85c107d23292113c89301e63452030c407085208bc0bc8061014e2d8429b40f389c2224c5a981bd014e32dc06f405580b6114422a844514e629e453e8cf1161a03cc02a899a81e729cc02d8a7908aa1114240848914fa1aec2018407023a266c27184e116a6270c53a83ab11261b4c53a877b0b72089c2e04055885e1c6407984cb14f20eac1d68aa909da0e045b080550c251aee539805b08a229e422a8a7d19e227a449d894712922de435d88fa90a32de41ee40fd90a227d202dca7308aa328c35d890308aa29cc02d845114fa115c53c84450d7600f41148a750436266c1d6848914ae2aec5dc84e703ae075436d848107a624744da834309862e3406685c101f926d6114821b03ae075452b89370df600945c64989868624da02dca7d14f229cc22a845119e2348c2288a7300b6092c55d405b9af6112443183af10de32ac2468c7718fe2fc46548cc110ea33cc1ce887f08a229cc53e8457196232ec6408a750aaa2e54680844b168a122c6c78d9b110233ec20e8d830d3632bc44a8d970eda331c574892517f20b9c37688150dc62d946618dd9123a377c6f588a710ae115453c8cf11c122f4c25788170cae111438c89e91572348402d8c170bee0b844248da5104a346c5578be5154e26d44c489a89a471aec4814aa79d6a395c2b18e5d11ce372c7398aa7104e2c7425586b1107a39fa4c4ceb50916363c6bd8cf3091a0b9c37688150dc6205c539844508aa1c6417088491b4a209468d8aaf0bee24f44c48e6911ce39c47408b1d0d6239fc6e58e6d104e12ac72f4d218db61bf268fc849142934762c786aa80b729d453c83070b7e1cfc54c8393138628b4119840700b614741d583ad09d9346e6ea8de71b96240268cc5ed124a28aa68bc4e111262fdc68ac22f02f1344e31e8bc894b7023c55041638096058a321c95114b518963e589b30c4904a60e881288a2b190c28a4d118c46137209ec0991a160e0409e8b529a1f0cfc1d283a09a17166c68580dc9a1b026406e4d0b827e2d4a684c91d1205341e2c3857e89af270c1ff84d702321412515c90b120917965158a251511172e2e585e49a0b206c22d8825064a35e24eac9d515e61682127c73f049d189631289649a07205c4124cfd8f822daa622cc45070133e619f83a512592a5646d87ee84b329d42df8259152933de36a86d705b133d646786e499bb29e41d282e899b7336c3a18cdc909f368c4278da48fab1f543de4cf1867e0e944b04cef8c72185a652c4070806270c65246498f961922676c7970eed33ae5a98380999731dc665464d8c9a27d2619c6650c7230ca673ca7d09e624dc671c6f90fe9332e5a48cca99c316543784cdf8b2a25ba484c7c5128e242266cc7c51211335e54682df19a337cc1bb8df4999b26cc4d44ccb8b662bec0fd4bdb9b1e361434d8d97195e2d946eb8bda96e737cc6fa8a8d16e617da037c06f06c5332636186cb05c12f6e6f58cc31c02374c5ed4cc5860e0b8265bc5990d5532b6150825905c12b063428c9e89d713ac5604bc3805e32da06bc81b10490096020802501ae2d5c40880b506e20b7a204cbc314050bb64e184c90816101a07ec2e905da03f453a840917712e1e42482e0881310a42038409145a183c08e8b870e861c1a52bc22514ad110e30c8442990729f427084e70f5d211e39f873d143e211c17041f183e21aa25edcde717a637f45c08aaf1ce239747408e6d10ba39fc2ae86b114de2f5e42d856e97730ba417680fd17b5224e27084e3150d0ffe4e18a2d07fd11265eb84488c07180c6418892960f320c5834a4799062f9452341fb83f62f5c5dc45758c0607ec5eb857488cb320c2324b1f99062c7a05ec603190602f2173cbd703f60b9a55fcc83148d28266418a08904b180c412441383f62f5c55f8412912b180c44a45778c0615da0abcbd702ad206e5eb81fb10351d365eb81fb0e9914f65eb81fb0a7916a630181fb17ae2afc2d444a997ae180c0fd84a896932f5c5a4456b97ae07ec2b54b4797ae07ec5a3438397ae0e0a2d9c1fb0b6514e60fd8bd70a7121c60fd8870801707ec0058cad19891576641855c8adf320c2b74cc38c06370a655c1fb195532a60fd8ca8995f180c6e24393872632ba65cca7d09c213a43d7464b880e102c3d745158c9614542a74cb780821ec2561ca7d0f5e2b0c26b44ff84f613fa65ac9c30b7100d601a82e894031cf4500402d806a00b23dcc1190f7132be38484dd13863062653c035187d329608e85b88223100c08883ff026a100a651ca79074a266a099ca7d09c21ebc099840688b707ec3018bd708b6209464284a8963b320c42e8b1c96e326cc53c847d136a2dc2650c92511f9327e2cb89e10d5516162c2857e993b1bb464dc7530839326601e8c978232324623d8176991f1e645cbc6d3129501d603a805f172d12ce2598954879b0f342264c8d8f96318a643ca7908f61eb2642c8391b1d320e76385031d9121be0fd8cab10dd320666a87468253046409441fb993e1b6c650405d80ba0b7a0fcc1f903f60b7a63ecb811ce1181e07886068a0f141c2d64579937615e263dc6690f0d25e60ac897898f320543714c758b2a20ca639c241043131c61208155045214b4111445997ae2fe4574845898df2f5c2244c1f997a333c60f4c6d9216) (ReplayFast.packedGroup 6 0x129e5398a050c7e2e64377897112d2254c2db89a103ce0bec23e89b7135a1e4c5228407143e2a2438689c311c103ee185841918ca0ed41d7886f195632c465f887519e60e746638cd314ea1db46748cff089611fc5da8bf907062fbc6548cbb172a33ec20e8be31b1e366c4408eb5199e382420b841109e6377c4f48e8914f235ec6c187571b2e32bc44a8a7317d208a45748a05007a332c63b86ed17d62c2c40a8cc30dc6376440b8deb114e215c5e984af010a03ec49e89730b6e395c17d859508f62e0452288331b96178458f87f70c62374c72e8da31bce129c55740fb94e608a428c813b13d226744d38b990cde11f449c851d02f2101c11c8121097a13845438b530e1a03ec3d944a7904a2402042c63f14e608a475a8519082e10442798a751bbe3a2436b8085127a25c472b847b1702372c20185e1080e2c7c6e9811d138639746f388d7155e1cf46b1408585fe29cc01e813b13d226744d3866f08fa05e40bb8121023a12742538085118a101c25e84e10fee2d4c0408702918b29d436b85bd145a268c4d88d6c8833241c48c8902861729d4562851902762ed420b841109e627a424b8483079e34fc31f8a73045210646ad82f1061627a4178890b1206356c114863f09062b1409d84110b7a0844462897117ba08843378d80918b13cc4ce89a70cde11f428e84070472270c25e88930fc20dcc5bf430b918a25444a986ef03ce2684125847d0442101c6b384e1061636ea462c2f109e626744d38be1173219bc332847d0fe614742038977097a231220cc41709e60f3c69f8ac5083229e401e8c011a86053c25a4dbb96a61672462c8c517b92ed65da8a729a670de44b64bb594ea34ec4f48d33176a24942f585b706f22672699c70b12161f3453c803d08f634ca6dcc56b155d36a604c8d0d0b3236a26dbc5bf11c61b926dac9c30c1536ae2c986369b530d845b38293061e143c419423188f2138c1184da7848a088a118c3a704621512179c03d08f60e9459782f2822303b407781110995368626580e09b3f21045004d998f8e20ec3e74d95965e33e26c9c9ff1aa635aa6c8c72b1b5936362db899c83cf0b640f3896e928b25144c782e0949f293c4d2ca7d067e1fd234ac9b3127a26922d2c5950b6d1106114830d1b0e359c10d443f9cf239ec2d28441087e1a526c5c4b112f9362618685b89b0f0c345818d6a9b03281411483d3061a0c644168b031ad625ec125822101ba02546b34a45897a291425d4129828a04a26bfca7d039e14bc3fa4d7d8132093406e4d67829e054c6b38b9a9aef018c3da4d759bd62abc45388571cba232c5e98b81163d34560d58d149ae72f947384c1987820aac6874bc982320b5a112c2250445185e31e861717923062425cda3109636926b8c849066635be3718b111ad3348440a4b0b9b5a368c53c8c65161636b43718da5102a21241998d689adb287c3834d6b83aa359c37c4d69962214f2689c6d51a252e1e0fa86a88fbf368c6d28c21170d0de637787df06f1359e25d85b8961735ec5858a789acb000437d4d6396e637f2088c11b02212d961148c909073330c41c8b649ac3365c69b4d5f80620b5a1dcc92f17ee0ee40344d5d9366356c2f785f10c36269a6adc90b11f5064e31c81929a4b0f146924d599be637d41b9837b150d324601e8c9082ff18cc354402f805e05fc3d84d57834631da6aac1050201354e1608b029aa30c3c16f4d4f8c2635365aa86a69a8f1034205842f0eb52d3623d8b4c8683054c0a783411a8e2e6a6a5ccff08951a5e3348b2a86fb0df434b4d4994f200f466e4b3d89e60b5c25d8b3c9927324c6544d339a660ba2595c9a1165626722edc1b90bb5351e59789369a8b053c0964d438a7e34e26a0c2410a3934fe1a28d2486c7023c1be83629a7b12c46454097868a025a69dc5bd0b9134e625d8ac905ad34de6d68cc29a6b00f45c44d3385ea1eb2698ca8b0996296a697c90b16f223ea696c301061a1c62695c3d3072e240a694c03f007a1e82693c09b076d172636b85c8837737cc6fa8cd706f60dcc0dd4d25812a0d82628cd9b110215dc6bd8ddf1b06180c6cb8df31bea02f44718da31b3622042bb8d7b14f2377c6c186031b2e2a3462880bc9493377c5988b731b62225c65788cb1bae23946f58a489a4716cc65e4d218b661bb25f8cdf31bea2a3434b4bb9902e314c4124b839b0a365a34bc8e30d2d2d463768c78963b36b46618dd2962332246458b5d154f0c1c6644a9f9bbe334c5358cff08962d146678ce51116366c67d8db1083a32bc6c188951b2e02f2524cb831411281e6ef8dd90d7526d672e8de7176d26ae67d841c933716cc65e8cce8eb70dac0348b5085130a241b046bb9bd6229c42b88cb17a623945c08e711d0219863708b1c8c1f11f44d242ef85de29e22dcc2890fcd022e1b8808b06d10bc649e886885df0bc454f82ee8ad731946fe8901151a33444128b5d102e0b4e2b586e2844f025406e40619492281a02dc93d13b221a202ac48d09121204539844508aa115c4f48a790e32016c33480551946266c01e87cd07560eb4481870b11f62aa42f785f114fa29d40308923123219a4244848108ae27a430d89a9135626c41138a75145a08cc588877916ea1d6c08e835116a6170430782d30e0d089e53a8a2d1246246422286d314ea30d408e8a1f0cc1)))) (q (q (q (ReplayFast.packedGroup 6 0x29cc01e847b0cb62d5c3378b2b0bc1101e2e485631cae12a44858c65076a0ebc4378cab196232fc43a8cf3073a29d43b68cc719a633a467f844b08fe38240428e691bbe3a243958a7317d211245f78ca919762e5467d841d17c6222c2038441181a12a2220cbf9140a2ba463b82e70dda20543718d850d3632bc44a84e509e60a4418b8d3f088113966c78d971b22330c6ec8deb114e215c4658bd311ca2e047388e810dc213942ae8a6f0ade1e143508e7f1cda39745578d1b104a206c5288a6d0bee37f46f38dcb1ba51776186831915e235ac59484c0880f29cc1148e0919e632c4744870b12062fe41e985dd15d20b9c37688150dc6361434d8caf112a101c6c28ac509e60a441868d3f1ace103c6bc86e71b22330c43d44079b1e365c6c88cc3080e3ad243dceb5080d103e23d802d081e350a2e4c4a914ea27a42e448699b96374a2e4c9b3134221a4336894f0c3512a62548a7908f617842b18e570b92363c6bd8cf314ea32c42248bef195232ec5ca8cfb083a360c6cb8c65076a0ebc4378cab197e21d41ce876d198e334c6748cff089611fc5a28d9b1102333c3ab8caf112a2fa40428a730452382473489e91d12196c22c887b1b96330c6eb8b071d69238675a8dcb18a1196e5d6870b0f9a02ea254c5c91b1e35ec6798a75196211245f78ca919762e5467d841d1b06365c63283b5075e21bc6558cbf10ea0e743b68cc719a633a467f844b08fe2d146cd8881199e1d5c657889517d202145398a791c12377c7448eb511c212a46588cc714ea1db42e48cf318ca0ed41d78cab197e334c6748cff089635ec5a28d8f1b3629cc2248bef195232ec6678757195e2e5467d841d1b0621bc43a839d08fe220444a88e109e627a43d28bad124a165c5658293053a281432d866f029e054c35384bb120e2d5232dca7908f61e9453a8a2d007a08a410d8b6516ae087436d83ef0176034c5aa890f0b821aa4127865a89532fe45748a0503f631dc3768b0b102a330c3718dd9102e37ac453885717a612bc5238aaf1a3612a44128c89191629440dc8b30920f0fac26c48e19d6a363c6cb8be914f200f41148a750eda38240428e6919e632c46ef89e91d1204ec28c8ac5165619bc1108d5711c22fe45748b0b198637646f588a710ae2f4c257856308f625f44728b571b9606ec42c8dd30aba379c22f8dfd07ae2abc2b78be5141d238653c8bad0e1611ec3e68c4a90f736b443d8b310dc629446b445c994f213cc14885c9029e054c6a18703879e34fa2e4ca7914e608a414884f3079e00b469f8c991a85103e25a8119081e100a203ce570ac6281a042c085080e0cfc29784c6880f02140e78417082227a4203890b04820864178890308020f4c25e8b58894f1bf45948702880f02140e78241082e27a420384f3082e0f3c62c8d3f06862e6c6248a72880f10645398229044219bc0a78153094e26844ce84bb08fa25cc5ac85e107a62aa405d8836810b105c20884f3196229d46ef89e9010a0cfc20383c51a4a1c341b08069013629cc32188e10802270c72b8cf3067e14bc4838a050c8617245fc838317de32a465d8b9519f610746c78c7715d208a43b68cc717d20b9c37688150dc636146cb8d9119862dc452289b517361f9c1c6810902d605bc2014b719b1e31941da83af10de32ac65f887519e60e746638cd30eda33a467f844b08fe1cac448838317de32a465d8b9519f610745f18d9b1b6232bc44a8dcb1bae37ac453885708ba242c2978e890fc20a841bb8b5d1036209468d84ad170226d41a08d790aea39742328eb4948b1f1c46e8c62936b18fc10d851d0db6092c5ee873712ee367a483c63f0a5e364c5278bdd04311c0e52c8d668b9325b437785bd0b91101e042852f067e105c2798a7914e633c469282b1056e0d0437d408594ea377c4f48bb517f202142038d8f0e06190c5398ae9140a238472b8c7718ca0ed41d7886f195632c465f887519e60e746638cd314ea1db46748cff089611fc1c18bef195232ec5ca8cfb083a2f8c6cd88810e5636c465788951c123a2475a8be905ce372c3768dd7102a37ac37188a71b0a232c6cb8dad1986374c42b8de717a62e042328e5d155e346c6fe8825151a33445ae881a91c31a544a786ee91af377c5b98b311c0236b45e98cc31702374c4da8464918b163c356470398ca0ed41d7886f195632c465f887519e60e746638cd314ea1db46748cff089611fc5da8bf907062fbc6548cbb172a33ec20e8be3080e363c6cd8881199e35ec3ab8caf112a360c6cb8a79010a38246ef89e91d12106475a8a7304522ba45028c77094e395c23d8dcb0bc2375c6f588a711962fa45858cc31ba6215c6f38bd31702119472e8aaf1a3637f42548a5116e5129e5f5893d165624e44d3866f0dde2dc408e88c4880f021420b84f3079e34fc2208a728803101c55884008617313423240fb807a30046a181d5165102165da8bf91c12105c20884f314ea27a4185841901f6242c6ad82f10c861cac4818e571246129c63283b5075e21bc6558cb1197e21d4679839d198e334c53a876d19d233fc225847f07062fbc6548cbb172a33ec20e8be31b1e366c4408db1195e22546e58dd71bbe37ac45388cb1d6a3a245398be915d228146658c770dda20543718d851b2e36b46618dd310ae379c5e98b81010a2c7c6bc8db91cb9) (ReplayFast.packedGroup 6 0x166c685810f0221153619f84f314ea1534143828d0cd20f144d0847d0bc201022a6c7970cd20f14386806906c2026c53489c31b6e19a44d0847d0ea106964ba89711635068e0d281a3070110ae20084e116a50ee62ec8495156a12141e2870d0856107c1dc8b531a8e00dc02280710702042c11e8b0486e713845a9833f078a0d8404d89c30e1a29d437a85bd0a9a1b943af837706e61c241dc88930e8608bc11e82608083132c10486f916c20e0402082de8ea317843cb8229042601641f48b550d4e1abc2c781c10ea11fee09e852e8ff31fec3fc43e387c60fa40bdc17d153605ea43dc0751a320212437cbef1951216e6d78cc2903739745f28b1e8cb702144f48669165501d653e813d0cb629cc03a478f94e600f43c7407594f211ec1d2803d0f5a178419f84f300ea0e9401e878f8f6608a234bc4cb1541196e04289e90cd22caa2b7c52f183111265c08abe883b14ec59a40978852025a09ec41d0a0202144f4813d1ab6242c6ae85ed0ed6240c4d08a7307a60264120847d0bc229f41148b6100562d9c0e78537068a0d0c25e8752827b29f46bd8c65076a0ebc4378cab196232fc43a80850cb611245f78ca91976320443e887f17d22c345fc8a7315d207ec36c8a750eda3394680844b168a363c6cd888114f2107434b847b0ac6377c2f08dcb0aee29e470489e91d1219a40e7878504523ad43c787971cae090401e82290276085c28c897d0242063c57b81bb1662225c6d888cb195e375c6f58e0117a62e0447388590aba117c1eb856f10b61b847408e711cd20cbc37b84010b32138409e478f8dc60b0a3a9cb9b05851b8e0a9815c8d2f27a434b465b94f211ec6968a72883b196c63283b5075e21bc6558cb1197e21d46638cd314ea1db4674887d010a11245f78ca919762e54680844b08fe2fa453986d31c12377c4f48e8904521b8c72b85630f1e363c586841917f22ba40fd86ed0ea610745f18d9b1102206c6ad872b18361dac3b085ef0be236c449189a1133a16dc657847d136e26b42f08e691d6a225450f80bd072613746cb811d1b06100c6bc842d007a133240dcc65076a0ebc4378cab196232fc43a8cc719a629d43b68ce910fa02142248bef195232ec5ca8d01089611fc5f48a730f1e2c345748bf903f61bb43a9841d17c6363c371865b1b9629e423d85e11cae1b4c7048e890f2e255c6cd88811af6360c34d8caf112a375c6ef8deb114e232c6cb8a790ac63ad447088d71cd225c44f5481581de1a823c7c65b010a29cc4f48291092e19a43cb8317061a2684581847d1a5a306c41686a714fa339c32084f31b0e34fc25d8d6709691e16114814f19311b8e04289e90cd22caa32dc085041e085c1028a7514e61b4c4f486690cb6356c4858d5d134217b43b08d2b120611f44db89ad16c2016408e84dd0e761d042ea465b98ca0ed41d78cab196232fc6638cd314ea1db4674808508922fbc6548cbb172a34042258d7b168a29cc53c803d0f2e19a410b820510de21d443e847f17d238246ef89e90cb6395c23d897d16ae063c63b8af716e62c346968b3117f2363c4488ae903f6366c3768db10ea632bc20e88951b06225c6cb88cb1b5a330c6ec8deb1c022f4c5c08a7315d2395c6bd8be91c123a246e58dd31bce15ac5578e5d163e3ad2350c8930a6d196e33489e9165517263348cec810b021453e45758eda339209bc137150d137e1738b5089532fe41c144078452051c2ec8a8a80eb01d420384ca888332246458b5d037a0dbc1ba876e880f0a1c3864063843208740318340816b29e423d82291a9232645974087850e0b7a042c0870a5e02140e78c72810b021c2978a73010a068c5294085810e02d46c78c65076a0ebc4378cab196232fc43a8cf3073a29d43b68cc719a633a467f844b08fe101c395889108922fbc6548cbb172a33ec20e8be31b3636c4657889514e614bc19f80851cd213cc6ef8441052610341468e79095207540eb86f905f613945fc8ae91b2a0b9c6bc86ed1b0620546cb86e31b5a205c66188251bb2346c6f588a710ae12b425788e50b9112a629787f4888329d404380b5080e33cc658844917de32a465d8b9519f61074663808513d211042798e89078a0cfc26c89c31d6a075c0ea8c771b1e31941da83af10de32ac65f887519e60e743b68cd319d233fc225847f0e5622445f18d9b1b6232bc44a8be914e614bc6ef836100d20dac04d8dcb1bae37ac4538db709522fe45748d9505ce35e43768d83102a365c3718dad102e330c4128857104e346c25684af148e128c26f85748b933a2475a8a091d0239c45c08e57129e065457344e5924a2b2a26fccd116b912a63d281d9094f143c5d644418a5e0cfc27987f483271e940c94407810e14bc19f84f313d229e45398229074a00f467c87b30f1e0ac415b80ed0df2271426f8219134204fc23e8893017704543d640b5867e13cc1488d2514e6354c05a89ff126e1be205ac52f094d025e4498400810f101c0e78087012e242c27989e902761464385890307a602645ce8a7304523504337814f02a6268459584bb08fa02d4088409784820862043ca79080e073c27989e914e608a401e8087045213cc148830d06320c5c57880971a72053c6a040878882026412082210cde053c0a98b2b134212ec23e85e116ce2aa43d98c87017601d4043444194f2)) (q (ReplayFast.packedGroup 6 0x2a6a03dc1d300f50b763ee8666819b0b74068848f18921f2c53a8a2d019a1e5c369848b0efe0f14279833f0912120453981e90d4226fc222815902a2114c337898912c20b5c1d380951a4a0d9c149837b10062d4c2cc859717d51116624890b14ea272c29d8a2d137e1f2c35082dd01a20334539822901fa1e5c3e5848f088a26cc3348b631a522bdc0bc477f921624744f886c18c661cf436040cd85ba29d45398c4901a207a40aa86fd03ae07544898aad0452262406686fa8e4b12ec3db40cd80621ec4066877e85bb03440aa8c4901a2123c62580d108aa03446248a7514e608a4516890b0f96123c0f4894f137e11144d98bb11a5200044a381950f7e05dc0bc851d0526332412584f302320fbc37e8b5503ae2f9c35442db85ba0b6c39249f198e6233c4f84c738a1e285c2c78a5497cf16645c64bb197620bec4c486fa924f249c5f34c7195ea1cda628c58f0b41313662d80c2989726cc3348d5b135217c42f7861a83eb07d43564c4980aa0342622c6f90452088a61cc6d31402137209bc6d90ae9042e085813696db199c16c85950f2e1bda274cd3f012a13a45b64c3394f20ad465144a58da62804387444f889e129260ccd7b14f234dc42d8da31b4a35c440b4c0d9b3622042bb8a7918a2326c37685b31912322c52881b914911b0639b8af513d51afe35f86c11511300e2cc86ac980316fc2e385e2882b10543fa4aab928e2aaa23ac229028e369a05dca7908ea02ea484c3830c7509962f182650f6522766cd84659b622c92199c33f18010bfe6c78d7b14f2352c5a28d9b110215dc44b88cb1356360c34d8d97164a37ac7008bd31702119472e8aaf1bfa379c6e98d3710b6368c6d28c21102e2124199874f1add034606889e90cd22caa07ec03d074a1ed2068c1e900ea27a453980d105fe22744f480fd05fe1bf44ff8b7116061bea44ec9e9045208741258a750dfa280c4848a810b7a13dc485889c85ff19bc59540fd9216247448140d181a219a44f48b2a81f71be438a40d183d229cc07d89e900ea29e401e8229074a1ecc48482ff16560e94114803d0cde271410e81d5019a03445978b8d06920e8207dca7313d201d407e8a731806075c53c81e901f5300e53981e9045227a4595866f043503f61ee891d12061f341148b2b14ea29e401e810916be28b407e4c0189e61fd2484cb2b12121bba5a8ca7519621db45a841e988a207a23bfc0c30f6614ec3bf4087810e1c325f9c45103d12fbe48e8c1a97d7025407146bb96821aea3a3cddf18ca0ed41d78c7f18de18ec5858cc103f632f466a87471a962f8c005887508fe366c4408db1112a360c6cb8d37168235d46ef8c65046a209440b8c790a7a322464581b9037637f46f38dcb1ba52f966f68e00976b02645504b9d991206f46454b8f8dce1cac69b4af38bde10f24c6c9c30a6d2056525898c8fd703a407680eb10291a864858c6305df2bcc3f541e98a5e01d448e89030f9a29cc114890b14f200f45af87b3027603bc07680eb03d20bbc2978075123a240c4858a7514e627a41ee82290f9a29e401e87b50a762d7c51680fd165507a653c847b190e045435040fd8cde29e401e8229123a11ec6438b6516ae347c07e811d0c62280441b87070fba07a25bbcd3d19110bbe29782ef121601d448e89028bf735bc40b45e797361472180c7a50bf6179c571863912dd0bbe297830d00ea0c0448e82ef121e240a475cc891992322a330cbe51ce2158c74088eb0cc12dc61a48ac896b3005c5f9443383aa10ca3f9c1990fe521f6008800f171d11fe43e847e873b0e7423f487f90fa21fa2aec39d10fd117e2ae845e889f15742274895995e22525a0ccaf1bb12c966578dd687eb0fd465543af875e32aa225cd0108952c2e64a8ca8960b138c68b4acb987229f2503c52f19f1096612c8a7a8ce719cc5034ab59b6e29ea522ca4514f501863d380609557218466c4a9b839e31c20cac1910329279e4f38bea94df052c2368acc8a2f21ac69d42318a2e08c24a1c9431a25294e36a8c32846b346c53d41e983d208d2507c5b7141d00b60a9802c941f0b645d884030daa04746034a09806e03ac0d6804500e1281e2ca879714211d4e0e78752887b242c59243e191a20f82088c0ed01de2d4c0888893087a10024dacb5301c1161e0758b768aff161c2bf427d84fa1f9a47fc2b711fd05260a4814505ad23fe0a48ca6821f29343cb810e90f71e5c36987769037339464d47fb839e090438a4751923a282a384c9211455196e377851d0b9a2f72040cb5f010115362d986d8897f2e6c37d442b955e206a1dcc241039e08621b9c90b120504f64908ae311fd043e31f8b1a810b14ec59a80e902122d040b5816f155501d653e808514ea1b4c43d813d14e6196c0428075067e043c24284950a9a125424283c5067e13cc28b837318060264206842b15410dce28b8495156a12141e2833f09e60ee428b8497092a12141e2833f09e629d44f48411082e190c200836109c2026c5a98373133a25d44b989710e622c6c33b824b18890ee61dc840d051a100427084bf16a62a8404a839f17760b5c0a284b48a9b08c465c8b530345043e09e887b078a29cc32d808500ea0cfc2798a7513d219a43fd823119721ebc3fa89c3021e04f45398d92821f1534601809905260a1c4088db71b52092c09f88030b32) (ReplayFast.packedGroup 6 0x14da0b5c0a702e6087a062c06f1216038c11480cd14ea01d40f4891d04ba09a4062834b06922e6c20486fc818b03340378a7503d201d4071890b123a0974134873d045205ac53a806f00ea07a45018332817729e46a482b7056200f41d28785165e1be405d87ad043e08e409f809702220cc419a80c500fa0b7a0b9c231177e0e8c11c8096814f2dc424184930462075c37c8b9b15e2029c18a809702e62ffa0b5ca750f9e178412582190a3a1b6c0eb8b9b05021f9c2068403023a05ac266870684d32a0453a89e918e6093c183834b06922e6c2d0898913862f0c29b425d9502242c53a89e907360e341ca87cf049e09743198a750e7a08a42f0824b0432147436d866f010a1c1c08e827908061ab421685990996167212ec1dd123a242c1148a030d821bf44e286d50dae2f2c16c87c1010a182a127ca750f9e1682053c229043a26240538a6483a3130c75a840108222afa0acc5cd141d038e0378a7513d201d43348797122a0744037807503d20334071815883a329e46a4803d074a0aac3d689fb09ee347c3c782e1140203c460040e389062b3c2498a75122a1e5c334823113d20c6418b890b02a2044407184f3067e023c3e785a10006163c6a7415980de01d453a89150f2e1b4c33489e9123a31cc51589a115e616fc39f85c713da17c44db8393149628e461287790fba153c41b41518bda1c2206dc08f01c501be246802480ab1be423a4041858a1be45fa40278b2a3092012c05500de122c48e804114ea123c0f4802714e6033453a873f0b7e01bc2e388cf0bc60c1c020891d004a242c0f4890304520554236838b0dfa25fc2618536804f31cc0138a7280df01bc54d8a7280df03342448481004a2b741a1804102aa11b40f48a730452054428e824b0fd6086c22a86fb098607640188ad51786100429b809b0186036c206806e82a3033472b8025067e38246e5848b0e56363c2368a750eda31941da83af196232fc6638cd319d2002c43a804119e6352c23f88910aee377c2f08b73112e232c2b1890b18ee31fc0f48c6f0c762c2c65d8b9513562f8c6cd8db1164a37ac7008bd31702239c385822914ea1db466385630916372c19f8e091bbe05546798cb11cae2fe4574821b05ce130c3768eb5080231e41978bda804b010406681e9004a11b453a8151004e29ca0a8ca750f9e122c247877e81a329d439e86d50c321c1a013c8131576092c5014025808211540f480cd14e60554114851d045213cc244848102aa11b43258ce709c600c456a8b89014e036c01380248183291455a82e080830334020815903a22fbc0a8846d14ea123c1cd8c5d071619a4539848b090212240688505087a00c456a87eb018216643d9853b14aa09c4119851b0f3e1d8c28a839283a30564066804102a211b453a848f17de24741cd8c5d14e6122c240848901a21fac6398505083a0c1c5e1898c82b307a4066804114e611b453a81511396056427a824f091e122c0ee82dd123a2fbc24484810fd608c40e8866908ae28ac068825d04961d7413d853b166a0e8c1c380970b36038411785990126172c1478d5e84bb09c42cc859b070e2cd429d82690d5e09e414a8706849f1b6c3fa41d1939607245f7890b071a0e5459a859b0a76166421e84ff04d21d743af853482b3122c53a89cb091e1dfa0a8ca75091e122c48a891d18e616fc467873f0b8e28ac2d7880f0be23092020c04114e62a6a068c1d102590106066846d14ea07a406889c305da1f3c200833f085a306c1e9892514e60d0c23685e1008103462448481019a11b453a86d30f2e242c24780d118360f4c4928a730fd605440e481e10e7a18cc39b809b01c6166413880a118721d7c47d4151819a395c0688e0909161cac6c7846d14ea1db463283b5075e32c465f8cc719a633a4005887518ee31fc60d892517f20e0c31d8b0b19762e54225847f1122372c2bb8ddf0bc22dcc44b88cb0ac61224240890b03d22ba43f581590a7616fc2de850f05ce1bb464d8be31b3636c45928deb1c022f4c5c088e70cd2356c2f88151049e2fa463b8c6505a623ac11487c71899093e5ed8eb482b303444858a750c160a843e0815916f2356a0acc6d30f2e198c31c8535049e2a0a0a8ce69065e190c50740d194e6122424080cd08da29d43698797091e08c40a881dd0e7a18cc39b809b02b2122c24789250b2e03420acc111078a038c2cc866904e105460668231067e122c2798489090211b453a86d31216123c0f4811102a20cfc4858453071a0e543b884f3019a11b42458a750da6123c12e415192c20f1449b83a3012e08bc0a8853b018600c40aa86f904721c520a8c46d0bc229d412e82a10dca05640a88c4f05ae0ddc04a8ab510211dc629d8b3484bb178415086e5189e0ddc12e87710e0e08cc08e805886ef143c17080030b1e0b7c41983771675272e4e18ac2922b1e5c36986c0883b1ec42878a550b1e13dc2d086e5122a10723bfc7b10a1e1dfa4dfccd703762a123e7c9c30c9507ae0f587ce93131be437e492b8eda326a3cec44b08fd172e29d80c285bb24ac2cb879d0b960b74417479d8f3a24ac2cb89588f7f0a4c454836a8f6f27b463947b18b7e33d23bfca55121631422d8c25b054616b2068c66917990336068848d019911162f685b0874f37f4256437b97c6366a0e9cdff0959033606880cd14e6))) (q (q (ReplayFast.packedGroup 6 0x158c65884f319e627a4663872b038a363c5678483061a0c5c18c8d8900d20dac57884410b66071c5c78b071cd20cbc4b6840309d22f220e2cd971a6e374c42b8de717a6071421540a7891621b44f4833304ba029a0e8c8b5117a22e445d81d1106d08d663283b518ee31fc637863b1616331c1d78cc119a629ac005887519e6352c23f8d79168a1cac4458a73046a009453e89e910be23cc433886b1bbe3ad453a8cb10eda32ec5ca89ab1b061a6c44a86ef051e2cac744899d1cae17746e58d8f164a365c6f58d37114e215c6e9845d1bce07142568b81157e16dc4b98c1c838b07146fe81e103b617da11acc65076a31dc63f8c6f0c762c2c66383af1982334c535800b10ea33cc6a5847f1af22d14395888b14fa009442f84f31d6a377c43588671c1221b453989e909b21fd453a8cb10eda32ec5ca89ab1b061a6c44a86ef051e3a2414a8e890dde29d44e1872b09e6377c4858d7919e627a43e58695077a09a441d8d89051a363c6cb8d37168237ac453885717a612bc5238aaf046a209440b81c70b661c344c588ea852b395c2b18dcb164a37ac45388cb052a363c186831915e2339a14acc65076a31dc63f8be918de18ec5858cbb1bbe331c1d78cc119a629ac00588751a9611fc5398d97153e34dc7348dd310ae25b46f38bd317f22e04574856b06150a3e43588670dde21b4114845508ae339c28e82fb15e2092c140c3850b3216d213cc86d040d09a65118ae684bb219c43586ef1655031656784f30e06031210fca750c661cf435682790e0d081e27987f519ce075c0ea853e83a319dc5d081f482df19dc39840c5881e053c6a140858dde39a419785b70c1e283a041ccbb1729010e6c78d9b1af6331c5858cbb199e2e543ab89ab112a1aec6c1804281032abc40b8dfd104a20d2021ca79198e365c69b8c190e962cc201ac4f70d921c4a012c08114fa009453c847b008629ca017ca7914ea11ec1ff87cf02320e6c1c580350a09009601280c514fa2fcc4f4808103a2242c539808501062ac423e822914ea05bc53a8a730452270c200840b099213640eb81d507360e2c1a48505173600c40178b5f0c2505be4d0866f138a087436d824b0d82168454081691aa61be2053c9ff014d002648f8a4b0f4e00220b4c2bb16e103160668a7c804b009453e408194e627a40408a7d01070094042847d0cd22682040c08103d229f2040ca7d004a033453e808508f635e46798c65076a31dc63f81d118de18ec5858cc7075e33046698a6b1a962d1400588750aba08a404085dd14f9020604086db04362ca40a984c0810311ec53c872b111624744858d7908f211cc53e8e891cae08a467989e91c121d546638d8f1b3636c444a820702a605bc0b48c890b66307c4d58d831b2e34dc5a088991196071c40b88251baa03146738a7d13d20b2416582cd01060e241d9849d02da04fc10f81d707620202103cd8f1d6a395c1148cf3043a092c53a8cb103ea32ec5268b951356360c6cb8d37168222644658abf17022f4c70088691bd9020604087b483eb1b043db41d180ea009453e41c7998e2d420e2cdfd120233442fd882482d731941da8c7f18de18ec5858cc7075e33046698a6b001621d45a38c1f089611fc44885771cd22d146cd8db1017a2c946cb8deb1b06226c4658abf17022f4c7008a8d19a22dcc5ae874b0e9a326a0acc5c50e6d02ee22f83d6810b021405d8d2c818b395c6f68e0117a62e040e88b29098102ee03780431216342403a408580de01d402189e9019a178453a81e918ee3194637863b19620ed463f8b0b19762e543b68cc7075e32fc6698ce90896002c43c847f010a29e401e80bb1cae38243aa8d7b168a363c6cd8881199e33cc3ab88951356360c6cb8c19168222644658785018a372c7048e891cae374c6f68e0117a62e040e886fd02a612ea062c1e9019a01bc53a87cf00ea010c4f485e118ee3194637863b19620ed463f8b0b19762e543b68cc7075e32fc6698ce90896002c43c847f010a29e401e80bb1cae38243aa8d7b168a363c6cd8881199e33cc3ab88951356360c6cb8c191682226446582291d12372c6e98ded1c022f4c5c0816b0db6075c0628a03049614743378b9b00023ad455f8a4d071e22b40ac40c580de01d44f480cd0bc229d402181e918ee3194637863b19620ed463f8b0b19762e543b68cc7075e32fc6698ce90896002c43c847f010a29e401e80bb1cae38243aa8d8f1af62d146cd8ccf19e61d5c4d58d831b2e30645a08dcb1ba637b47008bd31702220444a88991196247474486db03ae03143378b9b040e00040e28aff01c613dc0ac8abf1d69071648e89fb038a14342ab85990ba5071655f8eb4818b08a401e8a750bc227a410e8c9102f2295c09f811d024212743f5849f0b82071c38380c509ee2804633829f142905ce25d8ce682d73ad420a8abe82b324744f484110fca293460e8159118d038e4fa858f03e9031600186cb038902ee53c891d0cd21e5c48a8d0907ba27ec3e685ef0be21eb468f8c5f14020b843ee85c71849021648e8372808703342f081e90462038c11480bb01c608a4066806f00ea07a406284930906010c2418493045208c453a8ad705820bd415d89ff071a1bec26b821f045229d411c80850222025c1f086e4808705ac5b8822906960e2c5cd86fd1312130c018804316be) (ReplayFast.packedGroup 6 0x34b205ec02510be02f2085c845108d02f60138d7b198e31941da83af001629d43b68879196232fc6698ce910fe29f42798d8f01520094436804313d231dc63f886710d6199c75a8a7318de18ec5858cbb172a112c5a2810b14e6219c435866710da1e5c22a80bc82173a2459580851cae1fd42b18dcb181a3824678833d027d009e013802514fa02a4436802d040d009e021879713d2009453a810b10c2219433380268217010c334810b14fa02a423d85e10ac6395c2798a750eda331c63283b5075e32c465f8cd319d2002c43c872b1b1e009443689e918ee31fc433886b1d6a1fd45398be91b962ba4637863b161632ec5ca844b08fe22442bb816b14e621b4334879708aa02f20b5ce89134220040428bad17f22d1c3768c9b17c6366c0b58e09067a33c409f416b807a1e5c5248af704262e2209fc2b70df1021673486730109042e021802510da26cc334879713d2268422a80bd14e5031615a8cf08153009453e886d018a13cc05440c5818a217c01240c593d2010c3cb80c5091619a40128a7d10da2b3c1e784f306c2026c534806916fe377c6bc8cc718ca0ed41d7800b14ea1db443c8cb1197e334c674887f1d123ad453c8c7718fe26844d9847d133a29cc72b864b0bc2069463787f50ac6138c5b98e690c76372c2208b0b0b66307c376844b19362d143018e091b25009e533810b116e2bd44588c73105e1cfc013410b83ea27b445788b310061cb42ca86390989031602180c50da629d2062ca791af227a453e80c5008619a45f48a75004a29cc574810b10da13cc1e2833303a2084c1048b2b0cd21e5c4d088f311ee11f432685e1027e16542bd87ff106104fe43588670cd21e5c1c2863903261abc5b08b670382026c16f8c25022b0014500410b8cd23a243958d8f1d6a31dc704885f10ce21ac4d08b2b1bbe11f472b8c310bc2158c5fc8dcb02d62e9c5b640c5804a21b4021879710ce21ac3338a7308aa02f667382fb05022bc205ac329060e1842053c19d0bed018e279802d0e06350a021c02514fa029c0318eb504761b6c67989e9016a04ec296852f0a323a2442f88670dde2cac4ce89a11cae099c53a8cb108fa0e142f080bd008634b453940438eda331c63283b5075e32fc6698ce91a9635ec5a2800b10f211fc2ca85631bbe38244f48c7718fe363c6cd888114e62fa4637863b1616010c65d8e69172a25b44b986f713562fe460e883304962ba41e98b6102161d1a05ec59505f627a4400880d0af623c40628830816b018c0128a7d10da1b6c27987f4814f0094031823b10ce1b6c53e886d10be13cc05386ef1d1235e453c8eb519e627a463283b518ee31fc66383af00161cac3fa813b0a5e14644d08b2b1c1211f453a8cb10eda32fc5398dcb10f2334c637855d19d218ec6a58b0b168a32ec4458b950aee26ac6c1869b164a0972054c6db0fe9029e29687f480c729f4012885f09e63ad4433806314f221ac3778ddf19e631941da8c7718fe31bc31d8b0b198e0ebc6608cd314d6352c6bd8b4514e600f4436800b10ea11fc11489e9015214b42978b2b134226747448e091cae11f453a8cb10ac62c4c2f0876d1976372c6c78ccf172a366c4d588810eae360c44a8043164a029c7348deb082e229c46581c50fee042a054ca7d004a13cc436806314f229cc3fa81d704f202a47048341016902a66798c65076a31dc63f8c6f0c762c2c66383af1982334c5358d4b00c635ec5a2802514fa21b442f84f314ea32c465d8b951356360c34d800b10ea11fc6ce8881112a1db45398a79051e3a2426c89c31d6a219c43586ef1bbe27a46c78d9718322d046f588a710ae2f4c25780a91cae158c23d88e11b96178404288d705fe165405e821e821718c46d140bd910637d2054c86710d61bbc5954063804a29f44368c65076a31dc63f8c6f0c762c2c66383af1982334c535800b10ea33cc6a5847f14e627a411a8063027614b429785191c123ad442f886710d61bbc4d0899d1002203453a8cb10f0a369465d8dcb172a26ac5f1888b0aee27a45398cf3014e2b3c241830d062e0c646c48af105ae13a40c98aec80c729cc11a803d004a29f411480a901fa0e9403187b2815308d453e8a73004a09e463283b518ee31fc637863b1616331c1d78cc119a629ac005887519e6352c23f872b004a29f4436885f14ea32c465d8b9513562f8c4458a73046a0a3c7448eb510ce21ac3778e09045227a46c78d9b1b6222545958e570ac611ec6e585e10152365c6c281c70b662ba452882e714922fe473489251a6502a63958db1164a377c6f588a7119613cc53a84d913863a2475a86ef13d202f446b808505f616546738269043d029e6d289e90dde2cac2b18a751cae3a245398d8f175a366c5fc8db115d22c9417381c71b0a365c69b8b071cd202144b98c7480c714ec436822913d223cc433886b051e1bbc0538b2b134213cc199806308fa201c40084d903ae075409f80a904620bcc3e78c67078a20dc08a810b0f7d09e6186831915e209e2134c53b05b508d60128a7d10da31941da8c7718fe31bc31d8b0b198e0ebc6608cd314d6002c43a8cf31a9611fc53989e91af22d1411a813b0a5a14bc28c8e891c123ad442f886710d61bbc59589a108fa29d46588cbb1b962e544d58d830d36367459288810aee097672b8ddf1bd6229c4658a750eda)) (q (ReplayFast.packedGroup 6 0xe02228c12f049a07da207c599105d09860a5840e81b703a406d408981120982220c7130a0d0dde1bb8a7c887713e45ad442b93420e66596899e871b0e344298398884708640eb8414883b1b5467740519672014220bccbb19aa29aa20ac2290bcd104648e87e5105d103e2368934881b11f44dd817c88170f0407ec29100d101ae07e806b011510265398a79007a2d7c3a444078eb6175a1ffcc6f10c631fc6498cbd0a7215d453a43e18c3e28d21ebc53d12550f3609b844a877b03a452d43b397f22ba45a440279af2009a1d8cbaf09e61eba1d4ca7b10d6253a1c5c3a914e50e2604d85ff01b90cbe4be8b5700b903d63098429008a08f407a80de860b39a433042d5921a289a165c46f16010a9e2368b00853f065416c4237865e0ab453a82bf14f2242c1c4870b11f60d5411b8305053e1f0416582a7052a1b4c02983d31442026c31f879712821cb416a838c87130cbc43588670cba29d43bd887b053f0f3c2f6805316f228841818388846f0cbc15f82ad14f229cc485849114fa0e2c182870b07a6014c14f850b046e10b415e84cb17d50e3650f885507310e2e197849110be08dc27982910e060af21c4c09505790dde27a8540865f0cbc53e434b8c260d061428424866b217c5f743318c46129207dc24501f50cbe4e6852c865317b4647431b8aee225a18cc3a50a0a2efa128c25108990c560a5892f034d0c2e3c68712860b0ab4211890285ff188c61c42f58c7a196208fc117023e2d62179c92506fd0bbe2f78b9085db251c5bc42dd9cd2158c55242db8b4213dc17742cd87ce1092165ca3b14f10b2621d87a8853f13cc61e429580a609340e8428f824a2dea140c72f162a1cc213cc5cf09ee1f6c52688c684d3041c038426789e62be212eca7916461bfc1c2424f89e20f3211dc4f9186d08de2798b6e846b03a4607421f824a10bc53f41d1879e34320cfc3c10741063e02983c910860c6a09bccb1197604dc53a414381d22f7a09fc29b134d04ee6c788911112368c6d28c211b3621245a2874f021b339422540638dea3632017c14305bd009609f802f13d2087c228810d14e6063c53c847b005e00941cf8d48804b063c0128a7d14f211ec10f813f005e21b409d848509e617840cf89e9043e00bc228813f14fa13cc53a8b2310be018c4368417175223f41e9836101361e5c0d2419f8bb2132c01e847b028e081426c8b0507561eca0c7ca7313d2087c09f802f08a2063c23e8ba5053604420c7ca7d005e14bc012802f14fa04fc4f4821f18621144086813b090a1fac0d1416f87a623f209fc02f027d04ce5a2889c805f27a410f8235005e11f433489a0822321ac37a89a080c7219c4358b16805f29cc4f4821f046a00bc031810d90ce21ac37a8b2a80c7018c0128a79007a051c0c78b88811700f41d287b280c727a410f8a7d046a00bc0128a7510da217c433886b0dea26844ce89b7135a04341e28485092a13cc19985e10fd6022c031824503ae0754203808f02222cf2045c4f3092e0f143698aa10136023c203897512e205bc04541118096039a086ca7d043e009424284950fd630c40d18024811727a420b897312ea25c441b83d31232248c1b08a1f1821018e53e802f10da08d44f4821f0da604341188799004a219c43585ed124e23cc37a899d0452051c4d085b7126a04cc4db82fb0b0a36ac243849b0782018c37c8a4f044625140cf8237000a1ee45ff8a9105ae0c14045410d8f32219c4358b230bda249c37a899d11fa26842db891b136e26b42c28a75143e1b4c3bb87791512289451b8735128a259c54a402f846a01d448e8a73022229e401e81d113d2009410f8a7d046a01d40668497090a12540888a7514e629e401e86d3005e29cc53c803d088a2c340a382290f9a08c41cd81790f661eb4641810c805f1fac11d802f074a0e543d68615166a2a8468f853b00ca2b1c6138ca4847729cc01e891d12061f343d9822883a3352417487cd120504360868bf6822308d453e80cd14ea009410f8075092e29cc5f7890b0476125c5f78af3123a125453984850462044448589e907360e343e7864b166a14ec6da87e10f821bd44d087f903a108ee5dd8055122a2a041a4824e846b1234012418b83160e0210fc02514fa2814539420f94e62fa422c42078db608620fac01b0032007454541e99b6222520e8c8a9106d071e63c876d14e9071653e84f30a8105ae3958d7a827f07a453e41218a5a29f2079cbd50f4102f6254863a815325743d040858b4a2832031c2bb0b71010e0eb8218804f363c3958d02804b010c01286d314e9009653e8085004a217c0138acf14e61e140314027808602142458a7d14f219a44f48027134226cc23e8a730a5e120c09d87eb079e0c6461880df041d021601280430f2e29f4013886b10ce199c29789e909e604ec4368c6514ea02142288b2b134229cc23e803d042e081426c851917122d944e184e107d2048408e8b530f1e17041d58707194a1cfc3b08ad106fe0f4c07940859b1e29e43958a750eda331c1da83af196232fc6698ce9001621e46bc887f112227a443588670cce3ad442f8ddf18ee31fc7048c3117f20e0c31d8b0b19762e542258b451b3636c444a84511d122cac0428a7317d2395c5748563168e1aec3768d3719362a4a013c043004e1b4c53a4027804e02f453980a908f6) (ReplayFast.packedGroup 6 0x244c5978bad09ca255c4d08a790b2e249433b829312e611f42ac8991088a17840fa8503116e101a00acc6510de048454785b314e62fa422c8403039e1e5c4f086db17761be40b48597002a29e44928bfd105e2eac53a82150cee264428189770bae02b41a487e707ce1eba056c50d14f500563348a73007a165c00b80150bda24945d58bfd042a080405689a108fa20045ab80b904d62ebc190416990de29cc5dd86f9002e31940908a8f0b662fa422c840302d217b44928a7b042a0c641bf416994f221bc090840314e62eec37c828b092e319454785b317d21164367834902d2063c13a82010a5e2efc3e6844518b61f441d8847d07ee05da367c50d14f51b2602983c901b9039e074808f01cd03361c280cc880733cc20189aa853b13944f0829d175902ce05980c706d51aee63f8c928d430e1460d444b8896100a090ca75196204dc09081ce8c231c6c38e86a68b5b16dc21b45258f36287a17eca7b0b5a243c30842eb90da0cfc38540b98f6602e42924233926205d40dc8c9e84070bf417540bf90ee272429d8203124208cc05f87cd120902fe53984e9017d1a6e5af84b085830b04265432f8f662d7c19746958eca23e2343ca7b10be16b2338c9e11341048e15681228cc72784595466199a633a232ec633181119666448c8b0d8e1b3454444d593c22f42127c78d0eed06b6368824e834f26cc4d4417d89aa29f2051c049035a069a04fc09f014605f2325c1ef106d10e637a84388c7b23f459388fa887327644ce44378cd2276c4ce427d937614d2091c46b15f9045e08b812284db09b413e427f84da09fa182cbd3155e12bc1824435886e10d421c8b52845b08b4111425b84b616b446d82e08917122c285462585ae12ec2dcc26f0b71187e1c28d2e89ab13cc26a42558e6a0954396461985c21bac0f786ac880b10a4202431793d20a4c18b44d18b161ae42684617940213dc60082e08af725442bd40a584960914520405d814a01722fdc5c7119e231a2a2c77b17521722028c03300a114d632f8398849f1b3c6628b5c82e3148c127416d82e205b43b7824e8a4b2d7c3c489548807073c041ca751962020a1ffc22d0a890f460a38d34862b0904686428f923a087642f83728357092c3cb821c830b07543dc4121998e1db464e40af93c2186c6664045808a29ea055c48d153a0a3a022c04502aa02ac0908a6f091a1da43b085ed0be223b41c2886d14e629f4181824508ea2a7427981d7076229d40d582610bb202b43208775099629e41c08453030a28cc1f185251376160c39e85fa808b02ac090831507a217b45398a7d08ea09142468a9d14de13cc0ea81d70bb202b42658a790702114c1b98045015e0a3451983d30eb50f460908a6f035d0a3e2ec828f09960efe0228380862b048453781af024229f4539847503aa075c056833514f10bd61638bba84c3270c3d741ab891a02dc0d541af8c2e29f20d5c48d0a6a0b5c229804b01d20c520c5c3d10a4d02b623784d30bb902ae53e852d0156073c4948a72815729f405681d703aa02ac52687690eca14b453a898f13da11b40d587e513b206bc269818b14f106be53e852d14dd06ae15e87008317143c48e8836815b29f4296847514e502ae53d85ef0be229cc53a80ab02c629e42db8a73127e0bd45bc40ab82aa29f4296846d0bda29cc23a81d514ea08a41228a7b0ed21dac02a84bb00022de431e8943031602ac056895315c219c41ff826103ea047425c817b08061d6c0d781ab077e0f44449418b8c7a11844a98ae10ce20094130811d04da05ec265818a8c2f14b416282c70df20cca17ac2290ed21dac60382f5023a11b45a541a98352046c0c046158d7a0f6a079ca79121603ca308c7e90a761ed2307c4f5173d181e4ed83d88b132e6c37e457d8afa162437846038a722cc2300c9d9133917fe125824512f50db614883cf06d917ee53a886b0a961b4c26e45e78f8e20622f0c11b035205ea2eec14b15990ba65f6827505d1174e16c859113310c5e1e98317105d172e2cc8597048203721fac3f519120ebc1da8c65157a322a2e0c60714e511062208a7a87ff1b5430b43d787ae29d218cc2ab06310b6e16d8a7a80830b1c020413f968e0ffa028c01100a1044609f8110847708ec53e45b5987229d22d7c52f1a1d16965168624887b217c21e408b811629ca08fc00f023d166e3d189268b0b1ec453d4333866629f22bdc86119f915d66468a7a8ad70d140eb8a1a8aaf31c439a438984960e222a4c1910fe5150600e801916b914e6011801f16b914de6bd88011af114d6056841a8893395c22445318a021762263c6a114f50b0618785df05c2270c12d407d94e603a403e8b3485770e7c1cd84c6839b0aec16081cd057629645cd812c8a37140c343442184ea157a080c425156e108207fc1011aaa03fc30942a78a620afc153415190be054228ac4cb03fa2d4a286c5ed124a0dfa283c9d9175226721ccc399134113fe146826a89d303c430044d788de34d2262c7e705ad130e53e833f1afd12a61428c04894b287c3698940893f2764584449d87a60f1447e449b936618aa248cc930f2221ba247c4f516f9121e28187f481c303bc1df80e08683132c21b834086970d2c16f448585be09cc29b447994e600e407587b2851f0b7c309828e88bf24742a444579bfe2aba229c2d70096))))) (q (q (q (ReplayFast.packedGroup 6 0x44a164cd850dcd040e25a8d2102062dda0dbc1b705911efe574815709ae112c23a47b988de1b4207ec4f301f91ede62b8ada8f6307a43d8862488b3111422c8c648eff0e943bf46d998ee1b620d6c1ad1a411ed623286930f6332146cb47ad896a31e23d1c3c90b0d1e8604980530996168a015c0990055013602683e48e33206c549431d94f20c7438c473394fa13e4261469d8a5a1182302cbaf02f90a06399869d05010efe07583be888b11146498b0b0c0a02b2134c92f04d20b7a3cfcdcb14f639a458345df8bbe12123ceca750eda31523c4c2750f591dfe01c89548e072d7469044d7951e324a1baca8f1a41027626b809d16e90dbe497836f06ea2fda2c0c0530d4d157e27982910e0500d646686bf00690b8e13a82e314f216042af47718fde235446982e087bf014c1ef410b821628023afc7cb12161f4237fc91d10ee231a37dc91d10ee23e2376c91d18e51b7e667810c87070e0c6498b0b0c0a242236cc78118fe2c2c22c8c6512111a962488d230f22319214dc871053510e6292853f10ea1dd421c4225844a29ca0abc78102ad1a4e6d98b248c9336cc5a046259b6622522f1cdb1168109ae5f1826a8b732f8c6ce45b3968a09aa1fac3f5197d15161fa8cc080170fd400543af875e32fa29fc3af198114961d7800a83f707ec36c44b583f61bb2248c1fb1979111663786a4880f31bc431438387061a920b6c6d30a8905060a0816c84b7096c53d43d78a7e189209fc13f07ad0f364a88b6a8757192453d42af83ae1bea154c2ab0dfd0a1615485b8831709240c5415b94522702028c2af00a105160a284b4826f171c2f1411f82b6047a041cc6f10c60ebc09b8a8f080e31944378771079a04dc2038445028e08a453e815f1af6020c0e789290a4614642968a7d0cd20a1463d839912a620342928c6d14f50a162f68693007a125c23d82851a2a1c7c19783ab0851020e2038c6f10c60ebc4378cc10ee21dd4041879c879b083c2d9877f079a11fa222cc6f10c60ebc4378cc10ee229f44c3877501061e72203c32917d231bc43183af14fa057c6bd875f0922330420387751536150a203ca7d026e2fa46378863075e1d7c2488771048a051c114815f1af611fc22582230a5a26ec32f867085cf242c1c28444826f31bc43183af18ee31fc2488771080e0b9c3bf81370f39101e53d8c6f10c60ebc63b8c7f092233043b88cb1082e1e74041850d14fa14bc20340c58a56031236ac3c51af90a6e43a829a899f08a4267469393c232843fe8bac8ca71b54679877119820e746a58cb1082d10e66a5839c853710e41ce415f853621fc0af8c65076a0ebc6588cbf082e31bc43745d38cd2198a14dc15f18ca0ed41d7800b10ea32c465f415f82be0ebc637886282bf002c6588cbf10ea157443f84170ba60a6a019c03302be0adc61f45d398de218c22c8a750eea261c53e429b99e629d43ba8a7d039e2fa46378863092211643af8653047e17b41148147044614b45a789570ce21b7c36e8b0d05361a4c2e947818706218a3bfccc1197a32023baccc70eda198238cc2730e311dc60058cc110e91d8e23d81a88ebf2fe45748156837706ec0da81b71ab112d609584b48a7b13cc05541c78a7a071a3aec2d3004f009c53c47579cae22644658a1908911d3e236897908c11d364f28c1707b20b823a5c5e109951d264f28b6c8b3f29ec187801b05c20df42cf4747823a05ea397c0b9023624c227ec781000d113627e844c8e5b090411a4649945a192238ec2750f9630ca314c4f30c511c6e6718a7c849f1b4c3bc824e8c97192c41745e38b7e1cfc46785e2859b0b343f34715907234da384ca7d067e14ac3d7405780ae2da2380cd3710b6321440b46ff874a2efa090c3cf02410a2e1458c048df714bc1114339927a0ce237bca4d18c11bae15f82b514f21446287851113ca163c3ec46d5875e31bc43146d1856a14ac23046cf8c8218fc133463b982e2bfc5e2460b939e26b44d445c9878a0ef22d3cdf311b237d22acc27305bd0dc60e183708a8329ec03782750c1514963368aea818f031c03a8a7a899f05542d3445998ee1e4435d4439882e352a20dccb1082d101e15d8cf0830706440c184388617155c3cd830a8693287c2928814844b0eac3c741798472089201dc3d3124a0372014c029007605e2190cccb0dd90c6633489db1351005e00b801109810b9e5fc8a7315d20b9a144c7e513ca3072142c285085a0402135c881111632146cd418f9962105a0b4ca370d45048616b84bb051103264f2896c802b0054637886f0806084a056cc6f0c750056637886f024200540568bf914e62ba417340bf9b3229e2056c86f08060484632801518ee18ec2d98a7513c2032420185410a7205a436d8597124a02fc0568402817f064c1008a7315be1be4000828b017e13cc1e7818e819324942cb879714da1b6c33484d509ca0a745e6896d039e19041498b1114021714267841b16aa03240128a7a817f29cc2f685c9124a165c3cb85cf017e13a4576803f0f6629ec3e6885f088902b62f689ff0159063e3cb86690d4e29cc5aa8adf09761d6a0b4c00f002e1be200acc6510de048454785b314e62fa422c8403002a143453d40ad86fe29ea00ac86f0242319454785b314e62fa422c89e10806073c00a86690f2e1b6c1ca839b14ea07540eb820113fe) (q (ReplayFast.packedGroup 6 0x446011810714fa085c27c8baf0bb2112a083ca73004629f40e78928820b19a44f08b2a81f70dfc2f886a0819f19a42b440858c8634ba019c3d30076012c59e4023810a197c01189d9019e00cc53e80fb14e5033e3908a78811f197c4dc8398810b021453c8a7b004627643698807011e1e642cd89251a320b9c08881830b2626dc31b408f94e6008c0198a7d046214bc19f89d9078a023c33487f2811f29f40a3822903ea0ef41228a7b0bc22a442798613050e1c3412380b31972033c1b780250f52109c0d08cea810b00cc53e80fb14e501e635f8bce80bf0ac428a405b9be637d400c822706f900ce011803313b205b458440339b96363c663876d18ca0ed4292887914f614345fc83830a7e1dd40198d7910fe29e439588910aee008c02d8e57151e382475a8ddf14e62fa41078ae90922333c0868c6908ca37ac44d88cb196214345fc83830922333c53c805b1cae1cac6bc8e090eda363c7448ddf1a42206c6c18d971a6e374c42b8de717a62e0458f8e5d0cd2279c3388aaf0a0e093c4db89ad0e4e37f2019c02314f6276423d82450da629cc1e881b10cd2255c3cb863f031a141c4a886b306fe0214693803a804729f402f852f14f600cc53c80230da60cfc40b89c3153226ec27989a50426080410485d900f229cc1948a79077e242c0478d510b05039e3bd81c903c20bfa019c05f14fa0cfc297880d006629ca02fc0230652091432f877b14fa13cc53d85d914e6039c011832914e6017c10b8205042a29ec53e84f30bb2197c3bd8671007a05143b1868f0996133432388491386012c25d84d881cf0efc53c89bb1216126454e82df060e160c0e481e10c4616d202fc02314f6017c53e8dcb198e1db41948bf90f02149443c82450cbe38246c78eb51d12377c65883af0eea29cc5f480e700460ca453e84f30bb20914539803d08f6051c23a82290352075c0ea84cb1092068c22981a114b9039e1df87bf14f235e423f872b137616cc63484990aee119454e8cd70ead017e32f88110ef61b4c3138b2b05aa1c5c61689dd128e2de41bf8919143e1372011ca7d020a13cc2ec8e571b1e331c3b68c65076a149443c84450a7e1dd402f8d7910fe29e439588910cd229cc09d8eb51d12377c6e58577028e14bc1148023151a225c199801502b2360c0f48d971bd634dc224408f89e60f1412282af011e039c0258b3e820b19a44f08b2a80bf04ec5398a7d067e13cc1d2803d0bb211ec19e82290f1e2d7c1c789310292046c6bb82df134a0714083805f020a14841f483f7112606cc0128a7a82270cf423d8a73074a172434c82df0bc22a740a4819b022507a66c7837b071104ee63283b514f614345fc83830a7e1dd43348563198e1db42928879151e3ad41078839199e043423f813b14e629ec2868a7d09e6176423d81471a6a1d2c0c68848827729e46bc813b103632c4690413b8e56372c3b6810d1b1e31a423285b303d229ec7048e891b0604ec6cb8e571a6e0b541d48305095a17c412743059bbe37ac44d8dcb14f63824744879f1ba6215c72b8de7060a2cac6fe89dd13a21c9a28ac03d08f609bc66e402380462a2a24ac501025e27bc29884cb0a2a125454e472f8cd221ea38acd851b2e1c5207dc229028e00cc50382b101f51a6653980eb0f1d178e114803d0ec5112e5398b65045200f423d811b065e2aa469840d782d6035a09dcd8f027631a42bb8d831ac2178a15dca7314f20e9401e82bb0e5d0e3e53983a5007a11ec19740238bc211f424c8a9c8043008c01087b6844f06740e487de832f077c0f087de8033006400d87b682270f1404a82270226065c54e418f8bb2063a1c4c46502d61ed20f5c75f14f1078e0f781ea834f21141c4838e831f2a74265884882b724440ad41598a7e063c22540f38e7e0562058ca7b016229e44d980f303c61f2c48587d11042207c0d38949128e2de442341a794f21a640d342d58efa26c416a40b181621de441440b1816220a423785dc90531a6433140b194e602c40b182b300a902c64ab8949128e2de41bf88290d322caa03dc0b100f521561138b2e8f1b2b4c6434779891a1ee2343c90b0d0d001e3bc878d0e76001a37dc5ef0df5214e5bc843c8f73052c3dc43318392078419846d1891a11ac368407980f210ca424c2450701211e1c28a2a8a9b15343ce47018e02374a26bcc7f09ad2116526898e9087073c4944839951e348a3bfca7905560c8c3bf483787a6249453848318e7e170c4a048258eda0432200c2bf0a56273207cc0f90801144e0ff8512903334dc32444ad9366186c4cf44499ba638046f3845d1bfa12b422444ef9962105a128c4ef07960942349c37b0d251ed66c187b4879b21841e640f79a46153207ac61301ee03d240bc4f30f5d1ed62dc87b48e33348438c481193a226bc4d0480d89e60cf438d480793b22e9a401ca7d09e61eba400c4d308c11ffe0eb81d505791ff6217812709ea107a072c08d01d203923fcca750da61d0c26e47f789e610923f9c47d1341180e25a8c791af629e4681860308b51a4e2328b210d25178e2f1879e8fd7217c2d047e789de139c54347e188da1782208c9d9082115f62be82e08fb327843348b2a86e332246458b9d06e22d723e7c7751966105a2c0c5990b011b9e16c86f5180d1a5e1228c2a845b14641164113878a1a5a007c00f1266) (ReplayFast.packedGroup 6 0xefc16f87fd153a0a4c1ad89e9081e35f2024c2df0092019a102c7e7152d080624b850b079e0ef430940e5849a24cc02580e483ff2a3c35d41fd830e02ea0fdc187089d07e66f3822716390456547811483eb063c740844f0dc2061a0dbc563035906a672e81a882d7363c448816b0b6506ce6fe84a2836331fc58541ad9702239a0d4cb811ce5069e6f68e02834737ac44d41a19bd6380a005c00b10f1066e0058874831f3ad442c418d9d6a21720c3ceb517ad04e611a8138830b16dc373400d801a1c9201ac8c90069010624480408307051c2f141718ef60cc20b7c52104a1058e40b8a7c829b11b43f94141829a0502073c0e714e9058623981b682b704ec0fd4159829e06120abc69303d104ee22284908273050c07283d3081d04ce4db870482532a6451e4125949a069a08fc5cd1781045e53c81290a2a0b5a08ac1571925041e21a84970682049453f40b18aee2262007c5d3020e003c2958a7c801f29f4537810700460afc00780b10fca24744ec882e801f041c08a848d09ea04bc4cb82c7058a0d3c2828447001d045653e810714f61c743bc8a79136629e451686d30046217c48582ef02b610f434381eb0b6217c441f8677061618bc08a4107820e045c4d986690ce1045e08b8a7d023d045e08b8106825b1a7c22f411f8a5a210a08bc9b30da6056c0118a7b075228b43e5885f043a21346318d5b122e247c44f88a1114617c40ca82810c361bd41f08a1f13520b3c4b240bd817a348208ac8730f860b62088ca3913d9041e2e98a7d0a5a29e40b1846f0bba0acc296805481f71f3452140c5866e0d4442740ab998e1db436f408793c22952020c4fb0a4d008e0208a7d039e008c296892914e5021653c89bb010d015e4dd8a990b05010602b832914f60914539802314fa14b40b080fb0082058c24684f3159a0acc37c871b09b6130408b812b08660fa4213828706ae0d4c6d0404194e6015c020802301ce091453e8a7909e626ec0428087060e02aa042ca7901ce1b4c4dd8ae1010a021c0628a9881f729cc02b80410046039c122877b14fa1b4c235847d138e29e4043830703be2a642da861d018a021429e40c5910a0972020c02314fa14b40b080fb159a008c53e80c514f2242c19f80e7048a1b4c020820117b2270c54c89bb0b0503ee0118a7d018a29e4485852d067e32e41e280e7048a1dec369847d08d2118c4e3858303be2a642da89c30c3a136c384820103aa075c2788041136a2d4c675896101360d74229804b101e131400082e305b1015e53d80570a1a008c53e852d14de008c0d7405780460114539822902c21f8453e852d08ea07540eb80fb06fe0f4c6988107004629cc53e804501f60dfc48c8923121623ec433886b14fa008c0228a7302c21f84114837f07a634c412286d30f2e199c3bb877d09e6015c2ec809b034a182c252410794f2058c26986f9097609fa07dc22902c21f8419f83c51a6214b423a824504520bd4020827f0df103d66bc8a791b1e1cac099408f89e629f2043ca791216160a03dc1ad18f101e607386d30ef6160c0ce81df0b7e1cfc2da83930d1a108202bc90b09e62ecc24e8b6680a320ec3e988328047008c02b8a7314fa01e40288a7c80f313cc24b832900a6063a028c27d14f215bc32f86d306521a5c02983cf048a037404d809500a229ec1eb880f023e132c0478535000a09cc23e89af13b626744a88ba9137a0dfc3cd891914ea1b4c32f8a75143e1dec1c984dd0b7a16fc311857d1781015e02b8a7a80bb0fcc3d7405780ae29f402e8a73130e1432033c32b04d10176011829500af019c53d80570bda051c0118a7d00ba13cc10f85d9092e142c148890b05d629cc11481f515161d6c205816e80cf29cc53c8147004629f402e84f30de608a401e818712f9017653d805714e6145c0a387990cd2276c31f8c7b07322e9c4a885b708fa2bb42c8803f0d6606c45c44057804629f41e7857100f2091424b817109e60f3c0298067028e142c2ec807b0c260174115805712f901ee24b83cf01ea142a03cca7b00460f3c0298a2114fa051c04a8a7300f601e453c407b845200b464c83d680f3008c1e7857100a6288404d8a73101e051c369866918f61e5c2158ba90b6e250423e8d07022a1d2a039c62d0b4e01e201dca3f034900ce1918a088047008c04c80330cbe1dec08389d914fa08fc27c84c30a6a2674283808f102229ec1bf8923123200ec2cc86d3143e2e5c391880f0b6e1bc434584dc8067008c0a3810714fa073c11f84f914e624a44c38229045a148c40387d9025a07d453d850d013211440708033039e13e404c8451028e04b44c38929047e0d0c1a284bd0276114c53c807308f6178c2424033810e2fdc4be803d14f203ec1e9803300f62c3a083ca7d020e14bc088850d14f504465398a7d004613e40e78107025e0264228811113de176428c8523047e0efc07081390ef629f40e784f90132114409782170a3212f453d84950b561fe408e8aca8273021c0fc8a868223008c53e81cf09f202642288107042e14642978523025e08fc53983bf01c204e40118099020e08fc53980e1042e081453e85190a46073c01e811112fa07142708bf6827329e409d808717ee27bc24a81c507c633ac5da85d70e3e166418b4087827207f40ff80868277026411f8baf068a29ec60d81290065))) (q (q (ReplayFast.packedGroup 6 0xc82006c0130019072e0e58d44806726e40194115822a1a92126c47f02d5091e6a5829b02d5091612481408013277c00440499cd2397c7368e8305ba012211fc82b0d4d08f64f086ef165508de2af802d07ad08d61fc83eb004a1fda117cc8919162e74322422d85d21fa208ac1150145087e15682ca842b166441b405780ae29e2102c46d07fa05da101c9c302c5080615e81ee83f701cc39387930d5d07d637785b708860b620f7c46d1601074e4608ba2837f260c32e41838276333a0bfc4f3012a0db2036c54d0f22336c632806c82e3171c39f8ba282df26042d2415b8c9e1dc20a8c9390e91052e3ea82d8829331f441381d2801f31e400741479cd231f200ccde700322c720a2c35906be1362097c5b70f0d00be32b802e825b1dbc3d4412b8dde304a092c47d0c55045e33489ad13a62682074ca8d01d1044e38a8dd2820f278432b863a80830f0c02040e999a22d72072c6350c11037e28785e705c10376664817e81af363c06b845a8153257c05440ab976e115c5468bb9104d028e2038458800f001c53e408f87ea1dd2046c3c70a521132007c027001d01ee3b6807a81172fe4574815a8047217c01140879d1207d2003c007140901f627183fe80f3248442f827880472934011406d82b63152033c85f05b5019674486e080c73a04358405f8bd623e2024c6b10091015628d870680a7298c53c404b8a9e0d32024c18d03f501161d28b2f074100ce48687830e0900be4dd842a80471f9448e85fa803f1cf4688401d85f61c6a00dc6570cc5003e41381b2800f29f4003801b14f617b4286800f0045006e00e801b049a007c003802314f6217c3f289d9051e342409c8a79121e11ec017800714f60074019801e805f052c01e85e1037e1d443188a090ab2321a00ec0070036008c00f8a7d080210442cc86d48037001c53d801f005e00cc236814b0bc2008c42f828f1a1229e4487803d003600bc0118a7b003e217c684890d149a24743f2801d13b21b4c3a8864b02161a8a019c023149a217c11b8ae10ea21044428891d0fca34240f783cd12a21ef42fd888d111e05c4170402f803e008c5268a7b0da629f4003885f08da1004208891d0fca16642fd852b0bba0e5409286ea803f001c00f846d029617840118033091a29f438f842d099600bc29940338066008c53d800707ba011200dc01b0c1900ce53d802305de29f4003848d08021ee453c800f0be200ca00fc007004629ec00f83dd008900be1ad8bb4803f001c2368a7b091a008c53e82150f7223bc53c89bb00f100763cd8814801f052c21e86d114f1001e53d80070a1a00740078a7b0046001c0a88a7908f608a415d401d8652001a007ca7b0046001c0a88a79074a24842f686d306521e642e78147045211ec01e8c970116102419784e9073e0e6c59780050b1a35dc50084871745001e00383bd079e003a00dc0e910be0a3c6848a79121e11ec01e8b3500ca2a841848202801f001c0118a7b10be00740118a7b000e03a4183800f011a168c550859900960e541c88397070e01f459a853b00da272c280845114fa021c08b80e50a1e10f400080d116f1003e0118a7b000e03a400f86d314fa003c20888070ea2166400d8381005e29e412588450675003e0078a7d0462001c0748049000e087c1de404994f2017c1d2847b011623fc03e8b35045e0b5c03281190256051455083bb0796101444984b913dd00761478d0914f2243c01e8b5f0451001e53e802314f6001c00e82950822166436a83dd0df617c42d6401d800e0074029804900c60f4c02a80dd0489018e53d837f175210da02ac023000e026c0874049800e00740248a790efe11ec155831d05be060a024c023149a29ec17786d30af61bd41cc89b7135a012448b891f11ea287c122824f0d9217943898a8901361fbc5a1896712d62672024ca7b00460bbc2bd86f5073226b44db8a4d10be28ac2f8806313ae091453d890b0792014c36980230d92037c04d80f117461cec1c68c15143d00760118a4d14f6217c48e87e5100e1d442fd801b14f211ec01e8b19003a00be0118a7b003629e401e805f11fe0e944aa839f00a900766848851121e1e241e6401b8af6214a003c007049a04bc27a801b092e0a2c30784a906961e840a480a28037008c003891d00cd001e0038a790da629ec01183350462023c24b816f005e08f4055801b003a00dc504832d00920be410240ab8402023a017c49702de0f2402982310d92037c04d80eb01da03bc083850309ce1f9c5d18bf708e61d0c193802e811f008c53d800714f20bbc21e85f10067008c48e86d3122a1e5c4f08c730b8e1cfc612812d0aad001e00380330401001e5fc8781000e31941c1853f0eea003c6588cbb0156020c6638ccf0eda2ba40118a7b17d212d440d826b1cd23a243aa8d8f06f608b4003808f0bb2044a116ce09051e35ec6c18d970f6208b469b87b7030508b62b18e570c92226446588e5031e02ec0c386e11d0231f45e98be51b96374a115c47b0bbd089e4498484800f008c48e8a7b10be197c408854314f2001c2a18a79048a017c47f8226800f1064684890f121a0d2401e86d30cbe20443bd867113c208a43c786850d1e002408480f1000e17943874227828e14bc622421f94f6008c48e83c5043908561ee843d0a5e29e423a88ff00be1be2033c24d0a62) (ReplayFast.packedGroup 6 0x362a052cd8f01ea028c39580c900c22aec10d827d062e27f40d58bf9014a17fc36d88cb15261abc48485f70b2a2c740e082ef070a16dc6f3843f17a610746058573176e06b408e89b7035206340bb817b095600fc3638827017e009c1708a0118f209543c589411a4228dc12986590097175402540bd8092001c4ed8a790c7e0554114852d14f6356c40981ab017a0764108864303ce06240fa40bd8a5a29e453d88130db6001c114815503560dcc6ad804908da02444ed863f017a26544c989ad136e1abc32180610832287c4a08735042228dc0f385d50a3e1b1c3a340bd8a5a29e453d890b10261b6c003822902aa06ac4ed863f0c8607c439f89410b86079c4a98c40816b29e453d890b17f628b43e589b314a605bc14f4091800e276c31f8155045214b453d8a790cae26ec2a98ae1060a0a8c39f821b03561b6c2a889410b2a170c2db404986ba39a46bc8cf3000e31dc3b68cc7001615742968155067a16cc1148ddf14f229ec4858dcb1c12012463280b5175e219c435860503aa075c00a8cb10f6a09f42b182011b1e1cac54981ab163a379c0d38bd3095e239402e8e5718fa0a2c05d818700c639fc53b8bb708ae37cc6fa8a8d19a2209c4718b5d004e2b4404840b58092319453c8e691af233cc0038c770eda331c005855d0a5a055419e85b304520d746ef8a7b1216372c704870b0ac6204c0d5835317f232c436d80151b1e03d457486d912121cac549827d13fa0bbc58e8bd31bce12bc472801d1cae31f414580bb030e018c73f8a7717d203a2048c0bd18f101763e589b31a52017200eca790a5a29ec00389b303d6095c00e404989e614b453c8a7b1216001c32b8049175e181413086db0612015a024c35d1962158c53c89bb000e195c53d8d7919e631dc3b68cc7001615742968155067a16cc1148ddf1216372c704870b102606ac1a98bf90db6363c07a8ae9066e1cac0298309152609f42fb801d163a287472b8de717a6232c0d684df1cd2377c6bc8a790bee2edc6b980490956209c0138d0304ce122c04880b486bb29e41a78a7a815329e453d890b0752126c4d980a903ca2ef20e9c8bf03a50d6e5cf834a86b305b42a9411196ee044432c435789d21eca1a9c52d03de1ffc40942f193b60bc21a7c91d1216217c481434d97f21b6463b83b30307060c57d899a86932ba4190433d800e31dc047429f8cda0cf20b0c16116a508d625d823484af29f453d89b312161f2c69483a90c66294c4be805d0d862ebc28e824b13c22bdc354866d103a0a7a0b7c93d02dd08d653e84f302c61c6c146823480bb29f4279816300ba0fec0bb41518942054200eca7914f61f2c4858a2d0b6207cc0f58baf0f9219dc4c585bf0756095c279870d175e1cdc31c8385051a00721a0c7a513e6129a19bc6d9066d0cf61c285b08677242c3f543378806204a047ccf31a9632c40474331808e1672196c7a515710afe32b89db057d0cae10886fe865329e448587c10b6107c653c850f0d1219ac2c781f080d323ac5bb87c706c601a45d784c6864f01cc46285f6863b19bc32d431799e6315465889fc840f293431f85c702e22f74103430b98522d540fd42bd8a2e304c2db41218e7e1b3c0aa8229102606ac36d81d703aa1cdc12a82bd0136140c56f812083db1f1c170851d049607b2184cab904962aea151ca7912160c243e38773070a0a8a184c2e10c3227da151ca790546131a0dfc1bf03f5063672b818c860b001c11481ab0c0d0bfe3c9856685d310c432e8c28851f246450f428195c60bca0c6c281031a02ec0c382e9051d0b9e50e81a1151a33446f38b5d05cd045663b8c65022901ee5ae845a8043044c58e8021032e01ea074ccb101d229d217cc92306fd0b9e58e82d3170504565db84571be637d4546882711c62ddc08a40e9976e03a4173419b87ea066a17ac545033507fe0ff8544852b0a542a2412b81ee1e72053c9db0255021e6e581131bce069c0538bd31ae6021a121cbd30485029e6e580a685df28740d08df31bea2a346f388e316ee1c6458e4243895e090a026c24100990b260d681a905910bae4728bd318fa0b260c78065030e02ea142c2c90e0109e61a18284834709e461781a285d3158c73f42e79bbe115c413876d02290b8e04c83df18060f9216ec3a705962edc704833f02c50b1654982c485ab07540eb83d6858b2c7450e8de717a62edc0db40ab9b96044c6f381a117a606dc053c0a703ba02aa0dbc1a9036e063c16280ba859f163c5c389f88227363c08942cb9cae0b1a030c92300c1029e6e58a7b176e029c055cd8f01550b1e0d481b7031e113c162c1870ac6019215fc69115de0f6215dc86b1731021e25780868563280417086330e710abe73f828e810f23a404342ad8f6a0c6c50e81fd91962f4c0fe42439ae623a40c780bb030e158c03241fd98fa06b4145806503f9076e1a184fe827f04fc0e38d85082501e60ed81e100f102362498243011907fe20381ff01450a5636c878109ad0636741818c851f3a0c358428b9d020632032ce8100c90a0672e883c84ff36142dc418f9d12063a0d1c625034509f62bb81a284f3189444c413b82763202134cd231901045668280d680db0454036414b8b6e052a116c6e5045906163748184848b148c122425d8a5a087a0bfc34502fd04962368124803f007c53a425186ea)) (q (ReplayFast.packedGroup 6 0x1d9458785cb0286184c353864104c6107c5bc8293050e1f0402888410581014e53c803f0092045c53d890b0da6014c31e821d00121d8448b81d30266287a029c007009200fc53d8dcb198e1db45f48c7703fe028c3e7805300c6319402e86d314f235e41488a7d09e6377c63b80ad0ac639a4663800b03fe028c3e7887f0f2e19a408b890b1c12041428680cf13c2395c5fc89b715d2157c1e78183021a16cc03d8baf06c2026c6588a690692048440d82ac80f71e5c48188fb010a190431c81590c522de4186800116060b5a031c54314f10176003803f009229e40258a7a80a735e463b800b10fe028c53c8e091b1e1cac19a81050a1a22446ef8e5717f20ecc5748183021a03d413e88cb009639a42b188e5031e02ec0c3806518fa2f4c65882ee8097255c339880712a2187a01fca7d153601ec53e852d007e18143ff81ee807f35e40038c770eda331c0058a7b00f6217c65883f50eea21fc6ef8867175e29f4296804914f2242c6e58e091b1e1cac286889117f22ba436c89fd021a03d413e8be90642206c5498b1d1bce069c5e984af00a63194114815508da00fc734856300ba239472b8c7d051602ec0c380631cfe29dc5db8457151a33444138b5d0eb900fe0aa8867000e21ac33387970da629e4485863f00c21d24520867307b6254c0c28319181604744db8b3702f600fc36380bf199228043c58255184a28dc129804b1511014e3cb86d314f2242c4c2805316f21dec073861d147a077c2da407b800e29e453d890b00921e5c48188fb0ed601ec53e86cf0109029653c81f305b50216416823e80f735e40038c770eda331c005804914f22fa40ff80a30f9e21fc53d890b0e160ecc5fc8ae9030604342d988fb0ed617bc2f889030f2e372c7048d8f01ea1cac48e8ddf04fa32c4128881b15262c746f381a717a612bc03d8a79000e29ec485870b0092240c48e8923083223ec3b585ef0be20f4c3cb8a7d0c7e25ec4f286af0b320d645d486430632049460584f316f206141148155136e0c0c08e84a51696103404d84bb0372297a03dce690ac623940578e5718fa0a2c05d818700c639fc53b8bb708ae37cc6fa8a8d19a2209c4718b5d004e0b4c6328ab9010901260248a7c80db13e40e787f50a32148c377812f014e1364270824101320f3c21d81d115462d9c17b831102c101260038a7b1b9633cc1ae804900f602a427c81cf175e1fd4291851910ce21ac6588baf1bbe31646bc8c77033615741fa8a790a86319437786631cae28343958e091b1e028c44884171a9603d413e88cb014a198c72b8e0918ee066c2ae872b112209f44658671136e26b42a18c6513c20af431f806117f22fa410781fb15d201b416240a59cd2158c472818f0176061c0328c7d17a628740d08df31bea33446f3837111c62c7454980a5025502a653c804906ba29ec48583730e160f4c04c8241062a13e40e78229077214740a78153047612ec4e184b716ce0d9c1498313156a21042cf407b809214b4267404994fa012453d80a910d6219c3778baf016a29e403d8e5705e22cac4f484f30522241c212407b800e33cc1ae8049016a02a453d886b10ce036c6328d791bbe372c53c8cb101d2012405480db18ca38246e5835d1bbe35e4679800718ee1db4663800b0aba32c41fa87751a9616cc1da8a510d7627f462a87b504fa232c2b18633009229ec43588670dde2ebc53c89e1141a19c44d689b700f639a427988e509b2063c4e180bb030e019463e8bd3143a37d40fd888305f21e9c06881e681d331dc3b68cc7001615741fa87751a9616cc3778e0913c2283433889ad136e05dc3b680c900f62fa407441779cd213cc2b1829102420c6c46588e5031e02ec0c3806518fa2f4c50e87b518aa028c4fe416f9b961ed405e827d03f904862fb8c290616163c5aa87a70d4d03a60458c5480f727847048c770eda331c005855d07ea1dd46a585b30f6a09f446582bd17d22fe4574807a81b7150c53c40bd9b961ed45498dcb14f628740d081f90bed02a66bc8cf3000e31dc3b68cc70016157453c8a7b121601243858bf9052a1b643e78d4b0b662ba46ad80a91cae0d746ef8dcb1c12150c63283170f6a09f44658cb117d201ee63b832118f20a146f381a717a606dc5db8457151a334403d8826816b01243b68cc706ba377c6798dcb14f6001c63b80a30a8a1f3c6a580f5016a219c435823d1cae32c46bc8c77001615746c78a790e56224413e8e091196150c63280a313fa31545498b1d1bce069c5e981b7176e115c6f98df5151a334441388e316ba009c63c80a51a4102d66e5835d1bbe33cc0038c770eda331c53c8049014615143e78d4b01ea29ec4858d5b0e1602a45fc8e571af233cc005855d1b1e29e4395889104fa3824465854318ca242418b8a93163a379c0d38bd3036e2edc22b8a8d19a2209c5ae802718f232c469040a592122fe43d28ad08123015c00fc3090cf2007a024c007009218fc0aa82290a5a29ec4ed80bd10ce21ac048821b0356337c0fa4091800e29ec05e886b10ce1bbc02480b51cae0d74658846d012231944ed8a790c7e35e46798c770eda331c005855d0a5a055419e85b30452377c4858dcb1c12029453d80bd10d6219c024835d012229e448580070dde276c31f852d02aa08a41e781ab024225bc357858103da032441180db18b6) (ReplayFast.packedGroup 6 0x6c72b86570f221db46e58e0918ee0fd43ba8d4b0b661ed418d8a1d11962f4c16481ad176e063c6f380bb050a061c63c80651a4231f473480c917d20eca010c291079e0ba45f88b55004100e601684be804300e4191804701d601c42ce86148023001c63b801f0cae028c2a289e1020e1e4453d8cf30022247442f8543003626744818d7b17d200bc3e683b304d2352c0118e69004232c409540218ac600fc0af816b1cae29ec3aa8d8f1b96007c7048a9302ae02c446588e5031e02ec0c3806518fa2f4c5f2805d16390046003801f0cae028c4f0876d14f633cc4ce801118aa00bc0254011803e001c2a18d7b02be006c0838d8f19e6008400f80070022150c6bd815f0cae29f428c852318ee028c2a2879119e603245f483b304d2352c0b58042804339a40108c770146151427740219a9605ac010405d845200f43d98b5f01e204dc629402390be2474570895112d225c4144802305b219742e68a308097001c3c88c77196203dc5f483b2805f27840c984e505320a02008c011077229f2010ce570ac60062008cae9000e27843b68a7b19e6331c01783dd17d2004462a834d09ca1f741804011803e29ec01787550022001c00d85631cae150c6bd8cf318ee1db4663800b014615143ba8d4b073a05ac7348d8f1b9638240ab8a930162232c472818f0176061c0328c7d17a600845f2402f8022001c00f801b0ac6363c6798c77014615143ba8d4b0a8635ec72b876d198e002c1ce816b1cd2041c00c8c55196227f200ccddf1b9638240ab8a9304fa0064014c8cb05d5008665889e114f6195c6e58c7700422fa41d987a50326145c2728c9f0fba1a0c57640199bbe372c53d8a1d034200645f8401199e6007c003865701922fe43c086d9087231dc14a87751a9605ac4f0863f05fe01846638ae914f600cc3b68a7d0022148c28c802f093e20446bd8be9069a31540218a4d123a0a243f283dd0e260cac2db401199e6007c003806115d2041c53d803314fa012c48e828910be008c50580a7021608640148011013d012e32b80c917f21e0436c843918ee0a543ba8d4b02d6278431f83391cae01846638d8f14f600cc3b68dcb1c12377c02e8cb1063627f44658c5502ae28745e982cb176e379c0898c7917d20c82021c0070cae278431f82ff00c203246c78a7b0066377c02e800713c2195c19c8e571c12372c18d88cb102219c453d803302ae2a4c50e8bd3036e2edc6f38b1d04ee212c42780c50bca0d4411c8ceb0b321a4435687df0cf619fc3ac40298086105200fc01f009600fa00fca7d14f601b400f885f0a5a001c40981d7007e055423781d5100201bc26989e1007a2e2459b82290356027448e826f07ee0fb41fe8b8d028a13cc2cc802916aa2b6424286a90fae2a9a036c06d14f5029e57086570c7e29341258bdd0e9a17340a5409f949a1b6c37c8ba30002047a02ec1bf064d007e01f8a7d0a5a087c53e852d099e027c01f846b02aa00f45c48c35023629f4296800713c208a43c28dcb14f6363c6ef801f1af6057c704833d02d601747348563010a1bf437c81d7002a06ac43e880103d22a4c2cc8029004a09f466b827307fa287416f8e5717a612bc18381ad18fa0a2c2278187055e29dc5db8de7163a065c06e87de80bb00fc53e878508d6055401e8b89186a046c296800713c208a453d863f00c2086c02e81ab03ae10642698801004a09bc1398b8d099a1664354832f0d8e1b343e685e50a81027e0368a7a810b0acc0ed406d800e00fc32b803314fa14b44f08155007a08a440981ab0db607540eb84d300f6166443e8b8d04de01b203dc95b0d561adc340867d09ba1cfc3a085d512b1019e0338a7a803f007c53d406d82e629f2031c55f1a71013e0ac81190c82060435e86ae809729f4296812302ca059c25d804a803f29f4296801f039e15540b3816502b9012e53e82790a5a13cc09181670e35007e003803f14fa012c02e8baf0a5a007c4788a7d0a5a21ac4338baf007e194432a8385060618e40be81d709a613fc114803d02aa1be40d5804f1719007e279817d04c21b6c0ea81d71532134c27f803d02aa007c3a78b8d0a1e1664559405d88d614b43c28c3502aa204c0eb8801004a0fdc1d8405384de0092025ca7d0a5a012c36d8812809729f401f846b0a5a012c4858a7d0a5a1c2c4818923083223ec1aa805304962aea029c0070cae278453e852d007e014c51280490aca32dc43e405393c2195c5c989bb020e242c12c850f01be0b8440481e50542131c12d85bd054a15942f987f10bea287c54483d50b8213f2025c785045200f40aa881303ae200401282e504e60cba024ca7d09e6270c264816306861be201fc053007e072c025804914f61434028ca7d09ea073c3968241079e02640268b0f0b0e03840ae823b01da0d6c28c84e10edd00fe0258a7d00a6001c024803f14f229ec4858437175225446ad863d175e21ac036404b94fa014c0e7804914f200fc6e58a7b1af238240038c771b1e1cac19a81050a1a033c4ab85431bbe395c5fc847d18ca13e404c82410db20a54484822901c20bd40258e690ac601445d7834706ee13bc2918519042e32c4270887f045e224407b882501ea09f446588e5031e02ec0c3806518fa2f4c50e89bf0376046c093842f013e1eaa028c50d048202644f086691216240c47d83d31716)))) (q (q (q (ReplayFast.packedGroup 6 0xb41e782d70ad602540108b5c803332c4021856314f6001c0288539001a00fc23d8e57007a08a400f8cf314fa00d400b85230a32013463b83f50146105c1238d4b003100d60038c7703360fd402185631cd2377c53d805114a229b42fb803f00221e1472b8dcb003e33cc53e8e090eea352c1ce826b0636232c472818f0176061c0328c7d17a6287411b81e8802f29f40e780170069010e53d8011007e11ec021800c80a3001c0088a7b00a200fc114803d001a217c03787a508f629f402f80710a461464026811b16ae19bc119407194f600fc0068051000e08a401e885f007201be2e789210f4a13944f081930b2e1f74036c13d15c61f341ab405f9242217c28b801f00be16dc03681990fc62dac63588870ded01b62db89db0dde2672028c00718ee0044632805119620ed435d8cf3015a04aa028ccb114fa158c0038c77002231941da86bb0a8a003401f87851cae007c67984170536352c1358237003101364f0819305e617ac6368c6b0f9a1ecc05c80ff061a142a021c0070c7e276c28b87a5007e00f411480c90326165c337866d0dde1aa469a85b718d60e143ea87bb0d96332407287cd111e221c50085c504c900666ef8a7b0a2e38246c78029005e27844928e69134e2eac29b8019039205ba01aca7d039e13e42c483450fe900ae53e802d05aa12ec27987f480530324492837880370cec53d400d802231943b68cf31962003462a8be90115003601f8a7d002232c453d802910be11ec3c2803d0452006c562802b005a12ec1eb81c502fe00344e188d10a762fb437282fd045a09d43c6402b94fa1464291800718ee2fe414a86d919e60a6c20b8d4b04d629ec014885f0eaa2ba472b803f002200f41148c651b96007c7048d8f03d224741a780b112062fa46bd88cb0f9a2a4c23c87b300ba2d7c58e822b01de2f942708bd3045e06dc0e380808037001c63b8bf9052a1b64679803f14fa0044658829b082e352c1358a7b00521d5400f8c6515d2395c114876d1b961d146638563007207a400d8e571c1229ec01487551b96001c63b8bf9052a1b64679803f14fa0044658829b082e352c135803903d202c4465891d003e27846c782290e8a331c632890915d21db410384110b1e2fa41288c7902262f945e982cb176e20d406b8a51142e180a00dce690036044c63c8be9096900a60038c77002231945fc89090db200fc3c282290eda33cc53e8cb100522b14291802b18aa04ac4fe8c8919162e7466381c3006900ae53e80290a32148c562801f000e00fc0088785046e27845fc86d918ee0a546588cf3082e091c2b18d4b1bbe3194484847b1cae00f4114876d1b9629ec70481e904fa232c0218e571c12377c6e58bf90db231dc14a8a7d196233cc20b8785046e091c6a581e904fa232c632890915d208a40158c8919162e740e181bb143a2f4c0db8bb71bce044c63c8be904a200d4663402b9cae38246ef8dcb17f21b6463b829514fa32c467984170f0a08dc1238d4b03d209f446589e115d208a4632804d198e090428e866f0c0219c44b9802b0a6e02ac5f481c6809b395c7048dcb0db231dc14a8417048e352c0f4827d1196363c632890914f6348463c81131bce069c5e98be9022a06da021ce6911ca063c05d818700ca31f45e98a1d03422a3466881bb1bce2d7469a81750226082c3378153023a046c63c84bb16e613342658d21038a1cf41c08cc7138616643088706806b090404c851d01c2054c449823a8057158410a88328053001c5fc86d9007e29f40088cb119e61e143b682290e8a331c18b801f18ca2ba40148c7917d212d2014ce571c12377c6e58bf90db231dc14a841714fa08dc1238d4b03d209f44658d8f0eda29ec0898de7034e2f4c1658be90229008625d8273050612dc07c8368803738240588be500510046008801f0035004e53d885f0aea229410e4011803e008401f8011009a01e4015801301320a441e78a7b14fa13d442f80070012195c4f0859700e2204420c87950bc9004e53e851914fa09e4021801300a100ae53e80790a32148c0268a7b0042001c00480110066195c4ed806f000e18fc17f8a4d0482217c01f83cf03a202641718b0f0b02310c35c86b5006a03b4391861700561f6c1a8806c80f301341dc8a7c80e32784083885f0cae1e9449085cf0b2e0cb426a85fd0c221ca45178a99056101be4ed86570f4a01e415f88df09a217e430b402b8e5a0c7c12083cf013200ac1718b0f01c2184c35e8b5308e204b2036c509118d01365f4803f198e0084008876d003e33cc0038c77080e028c0ff84390eea352c026800714f6008400f865713b618fc17f8a4d10be002401981070ce2127c40884190d0a1a3c4b48a1f151217940ad404d9cd2013462a8cb113f901362b18e5714f61d5457483251b9633cc135804d18f201bc32b87a500d901be5fc8cb1064101b65608670809b382413f84650162232c472818f0176061c0328c7d17a62f9414285431af500e653e8279005a00e416a80130981012e53d87551b96382409f8b1d17ca090c5db883508b60d3c6bd4043848a0f3c0268b0f05ae10d424740218022001c3b68cf314fa00fc13c855f1962008462a80a313fa331c12084148043001c00f80110cae32c401f8a7b020e29f427980210ac6157c13c85431af6057c6ef8cf30086090420a4043998e) (ReplayFast.packedGroup 6 0xf41148a7b002e217c015800504820084003800d0cd2198c4ab8d09123a0f7442887dd052e1f3434a87610ed204e423c87b30212184c1158ca5138609cc17e827b099613dc30789fa802f00ac002824114fa13d4003800d0cd2073c53d803f013203844f08663019e255c23e8017005a0c0c131802f0052001c002800d0056033c53d8669048227844ab802d04c61a140174029845200f4014897d16ae0b0c0e081c3037a148c54388930852025c2428b330a2500be35786ad0eca166441b837e805b001404c802b048229f427a8007001a19a40e78a7b007e278433180cf12ae11f40178785045200f4014897d19222d5c161880b023a148c01980990482202c070876116f200b414c81c3037a04e4113403386fe0f4c5b08b67097a1212017c00d0ef6001c0158a7d000a033c4f0866914f61a14347872f005b026412084f5039e1d9435786410ff207da015c005153629f2010c02b000a29ec0068007004100ae53e8a9b000900a653e81cf042e1b8a010c9db0cd2141c1bf8241106e166431f87970d4d005e1d684770a3201f2002c00d000a174c00b401f829e013a00bca7b000a00fc23d800d000e19a401e82290f2e1b4c4f080cf002e245442f83dd1a121d843e687b302122d7c23c8613045632944e1827504e60fdc17e84cb09ee176c68e4017800e003453d8005002e39a43b68cc718ee2fa40ff866115d214341a6810d07662fe42b18e571b9600fc0418a7d1c12377c00f8ddf0eda331c63b81ff0cc2043406789e10ac629f472b86690f2e1e442a18b930d0a35ec35785b30c82056411b8d8f02de206c6588d20803f31943c282371962363c0b583211036055c13e88cb11ca063c05d818700ca31f45e98a1d00b60b9a00bc9e10cd21e5c31f86af0cd21b4c2838061019e1cbc127837f05a21df448c85d5143e05a2002c03f08de00f400686d3000e1e5c0028a5314fa14b453d89e1003e05541148669002e008453e84f3007a08a4310846f166e0554296845505720acc0c586f902f2130426d80770a8e02dc0988135170a290a010c461040a009200fc94b05da24ea00bc4a10c7e1e5c369893902a20f6c5bc886b0b76261447d86210f9a1a6a002ca7b002e0034003866910be24540aa803f08de29f401e82290f2e09744f08d0913f61f343d980f10c2e007c0028a42802f1db4663800718ee32c41fa86611bbe29f40068e5702aa00fc237852d007a08a43cb8dcb14f6020c7048ae9002e39a412e8563010a13cc6c789e1014614344fe8bf9021a05ac3348be90642206c0ab827d1196239400f809d0c421e1457b8b73166228745e98c7d051602ec0c382af14ee2edc6f38b1d152635ec01080250d3a200415c83450e35008617282731485007e003800d0cd229f42968155007e09744f0808508de00f411487970da600cc03d859910fa1be402784c0802f29f40068155007e11bc296803d0452001c3cb863f0cd2276c50886af0b3221f400b86210f0a119c0de84bb1972007c11184db0492138c4498b530449007e29681d70df2014c400401793b619a40b686851351004e01283f7166d00464f089fb15fe038a006c00d14f6005c0088229007e00f452985cf12421e9442f8597155601b2008c01118ca1db46798be900263154658808a802729ec00b87551b9600fc00f800d145a00840098d7b02be33cc5748bf9002231940038c77076a02b40d88545045200f40158be90276352c13587b5016229f456280291cd2217c004876d123a08f4331841912061b5c33787cd121a088402e8b5f049609040888cc71962012a010cae9000e08a43b68cf314fa1d146638021003e0044114803f007a003453d8a2d002e00ac0038c7718ca0ed405681b10ca633cc2a28a7d0e8a1dd46a5826b0eaa372c0098d7b0f6a02c411e86d7000e0044114800d003e198c33781ab002e24745f48a7d0e8a331c0148e6915d22fe453d885f001200fc01e8c650eda33cc63b841912061f344868cb100ba2d7c088804a805729ec42f81950f8a22a417e402994f6005c00f800d045229f44ed863f149a2f1c18e8b2a804331545f4834c802f29f4006801709e629ec529803f007a08a41408a7b03220004433819518d60a4c3e687b301a6035469f8414803319bc6b286ee802f32c4008803f08f61e14003801f001a294c53d8a2d007a08a453e84f3046e278400c8017158a198c337866d16ca2d5c1108385023a0fbc1fe824b019a10942238293050e19040ca82cf099a33dc4a6870701f632b200bc0191cd2007c003803f00221e1453e823718ee2fe414a86d919e60a6c20b8d4b02d613cc006856315d2377c5298a7b045231946e580170052331c00a81e904fa00ac17d8b4d070a0fbc1fe80cd084a0a4c0ca8020805708d453e40218eda382411e83a91af62fa43d680868033003453d801f127a24e45f08cf700c224e45298a2d17c2268c11e8365070a16f44b189b1083235b2006c007045200fc01e800d003229ec42f806f00be29f4028853908f600842918519009900860038a7b001a006401f8229007a217c01c806e803332c4003803f14fa007c53d80110f0a0034010801901461db46798c5500a227f466382370a2e139414e802f05262c445068273085a219c03a8100805313040a986fc80430044028800d000e29ec28b803f0f0a00a453e82790056)) (q (ReplayFast.packedGroup 6 0x29f4002800b067e003c4ff819f074608c41148c83002e19bc28e8a5709da005200bc00b14fa00142b78a79001e27fc19f819f0716001c0048a0314f6217c0b189c30b42075c0ea8d531a72004c00840158ede142a009c27503c50046279829103ae075437c8d39059a0f9c4f48d4c8013002c53e8005001e073c00489ff14f6217c19f819f0716075c36d856f14f208a412581ab0f262bfc20a8153159209d426388cd115622b4398873d014a01244d689b70881003e0028332801b29e41d2803d055612ca005c00514fa0cfc0028007001a19a453e89e1078a003c005830f184600743698797003e27aa005c007001a19a400289e1045229f400887fb0f2e005c0098117134226dc2e9800f0da6255c53d80191b9631dc3b68cc70016028c2a2841b196227f4086824d1cae156c3958ddf1b1e0ccc2b18035002a35e407a8a93017a09f458e845d1bce0e9c0d6818f089e061c0328c7d1cd218fc339850700c2201c4b88735051e211a00fc503009d007604c84f904822d9a00cc9e10bee00b4491864c80270034334800513c208a453e80110ff6005c1e28a7b121600bc369800f09e606bc401817d138607540eb820900ae010465c814d00721184012801301660fdc01b803102f62cfc0da8c46802f001c0068797000a19a44f083c514fa08a453c803d006a16bc15a82b7134211f4260801f0f090046006814f02a6084c260400f801a29f400789150041003e48e800d000e19a400289e114fa08a400787fb0da6004400b8a7d006a00aa00bca790dda05c428d801a801f2474002800d000e19a44f083c514fa053c0a9820d04261b4c0ae8797090e00440b88a17008a256453c859910aa16ba006ca7d000a0cfc53e8005000e003c4e28033045219bc0d580170cae278400e81dd03c20c3c39e86330d8227ac0ec85030136003405086a9199225f401880190cea015200ecd8f14fa0014003800f138a195c00a801d1af22a4c53c872b1b962c746798c7700661db4663800b0cde023c1ce816b06f6206453d81a30046395c11481ab002e199433689e100860e144858ddf017a379c22e83c50052009c31f80610c8614440f886ef11ea24644ca89ad136e0edc50f809b0e6a140c1b38361052621042fb82e105ba270c5224027800e08a453e8033001e19bc00280170356007453c802314f619b43328385121631dc0478d79138a195c00a8d8f0086377c05e8a930e56372c58e8de719e61db4663800b073a05ac1bd88190346395c22e802918ca14741e2802713c2139406c88c30681009e5fc89090472092465881d703aa39a42b18c8311ca00e4026818f14da113c690818718f2019401381488073244c2368bff09021a72014c657033a0c1c39f85bf0bee0e9c014864310621bba014ce571cd2158c0b18c7d11ca270c6da828b0e0e09d4227811d030e01642368064804729ec516801d14f226cc003800f0cca19b4337865704520ea41c281eb0dde095c194401d800a29f400789c503ae07545978cf0801f29f4002833f000e00146798033198e1db401c8a7d007e32c40118a7b1b96007472b8a790086377c3958d8f1af2028c2018a93163a379c63b83f50cc2352c07a81a7001615744488c690346117402589e1005201145fc800f078a242c36d84f3009e0132007c9e118ee29b4326858f12461aac362800e809f0c3c1388a690b32026c52f404d9bbe372c53d85f7147a0e9c63282cb121206cc413802718f22fa408140458b2e30ea014c04b000a001c019803914f2008c53d8c770eda331c0058cf31af215746c7872b112229f401f8cb107ea19846a58c691b9603d405184031526068c00e8e57163a010c6ef8de7034e117436d81dd033a17dc1d382cb0366209c0138c79005229ec48589e109ca27cc14984f30a360114386402997f20c1c0ce81dd14f600e453c890b14fa00fc65881d703aa1b6c0028033198e001c4f08c7709e6058c4e18029008a31943868909050e1c0a025c005078a32e453e803f03ae07540aa8abb122611b434e8a57049212045ff40439502280c101801a803b27845958007004629ec01c8a7912161f2c5168a7d007e278c02186db006608a40aa80910039010e53d890b1406019a011cd8f007235e401f8a7d000e00cc3d28bf90db2100c5498c770eda331c0058cf30aba29e4395889119620fd43308d4b18d2206453d81a3000a1e9c3c9824b1576108c1e280431cae372c58e86db045206ac0a98ae916c2242c0118ddf1bce069c22e89e109e60a34024870d008a01a4007ca7913c219c439089ad136e31943938909074e348400782c6808b29ec39f8ab50b7e262c47b886b0e0e2674338854b100a3382011cdcb14f629e43958d790eda331c4f08d8f18ee2a043aa885f17ca01242b1858508ba2ddc5f4832118f2009c41a83a7058e06b40d9818f0b52113c63281870af20194011814680872784595403f94fa13cc3fa4039806a0ccc0024035800a29f40ea81d7165e33c2019c3b914f900be1d282b5125900b60fd8aff03f601cc31986ab0b1e17da015c005067e13cc3fa4029867e0f140228a79121604a2010c1cf0e21005e36d87670df900362cc859714c100160068a7b0a1a2784002800d0dba00fc01e822914f6005c42f802b0cd2198c4ab8d0907ba097c3e6876108f204245af8cb50455001601f847b14fa) (ReplayFast.packedGroup 4 0x6ac3d287a70f26002420a8b610cde2b941b0800104da2b2404d8275002e262c31f8b4313b629ec53c801511ee21ac15d8399025e25c44b98969135a26dc2bf8731071a2a2417088d90fd9006600c8ae506c2026c0d2856d163625dc2a482bb0182290437785bd1b6a09d46a98d38803329ec0e786db10be29342bd8a031426168200bc30f09960cc416f401594f629e406085b1098e078c4d689b70bd21ab2001c005001629f419f800f14f615bc53c83c104520d4c14884f3002a03f457283610136005c0ec80190cae19bc3368665070a058c4e180c10006184c2858a7f018e01d416f83f100fd00660078a7d000e13cc002833f00160a4400b89ff033e0e8c118801f001e29f400384f3000a0cfc00583c1052200541b0809b002e076457280fd13fe067c1c58a7b039e1b6c2b78a79045200640b189c3003a0b843e388dd18ce14ec06580c30a1e316a00fcd53048a1be40b18c8300220b342cc84830ede08e4675401d94f603cc54c898b0c8209d401286288033000c2c5861313c2353200bc00514fa0cfc279800b002a2b941e080fd0522003c4ff819f07460e2c53d81d7046208a4003824b03561e9457f8415028219bc0a9826d159209d40b18c8300920b341f3898b13d2120c3b78a7f16a633ac2cc80470d5a0b7c2588088802b))) (q (q (ReplayFast.packedGroup 3 0x75c4ff80110036004c69c400f8ade0f0414884f306660d841b581d513fe026c0ec8d5300c609d426388e311ba058c17081e3002100362b78a78800729f40e7834714f629f4000800b04520014307800d000617b44928a2a8007073c1208002801b29e4035800c80131e5c00040038462354c11487fb029e14141e487a30e5a183c27a808d06960b7c2758483136a024c3a981cd04d9000653e800f039e001400589ff14f6000c003863f067e067c1c581d703aa1b6c2b78a7907820d4c14884f302c6270c00c8a7d001e073c002800b13fe000c19f8163138613cc1488353033e0e2c0eb86db0ade0f0411480070496) (ReplayFast.packedGroup 2 0x29f4002800b0ade29e2001c00114f6002453e800b04520014369800311ee217c4c283c109e603f40b187f503aa27fc1098d5300c602cc1f883e707ee174453f40038002001c53d80090cd229f40058005001a242c0078a7b000a002c53e80010006001c006890b001219a448a8d530552058c199804903aa)) (q (ReplayFast.packedGroup 1 0x29f400580050006001c39983c1054e0a44279803b18f5001e53d800d1216000c0048007000219a442f800f000a1cca007c915021e29042e389d4801b) (ReplayFast.packedGroup 0 0x29d45398005000214bc53e4001800a29f419f80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040800080084000080800010000000000000a4009000000810200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040800080084000080800010000000000000a4009000000810200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040800080084000080800010000000000000a4009000000810200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 59, 84, 87, 98, 101, 103, 156, 175, 183, 202, 207, 219, 235, 242, 250] 0x4040800080084000080800010000000000000a4009000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j18.mp hpred)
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
    exact (j10.mp hpred)
