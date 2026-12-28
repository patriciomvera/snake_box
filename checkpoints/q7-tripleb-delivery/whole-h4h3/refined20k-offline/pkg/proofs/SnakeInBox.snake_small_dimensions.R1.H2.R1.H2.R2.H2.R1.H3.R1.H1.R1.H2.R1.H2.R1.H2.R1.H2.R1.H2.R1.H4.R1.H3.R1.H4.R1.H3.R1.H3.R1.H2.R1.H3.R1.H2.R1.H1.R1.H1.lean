import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x10a16f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0x10a169) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xea1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6989b)) (.fork (leaf 0x14622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466851)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ba36c4e89b)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8dd)) (.fork (leaf 0x16224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13623445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2cc51833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x10d197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda19416825)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1de3ac578ab)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45688d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x130830))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da394668c5)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x10416f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b45282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15629451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c169) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x72064)) (.fork (leaf 0x1622bc5582f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b42682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466891)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba354668c5)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x13224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x10e1b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10116f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f879) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac5d8ab)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc5388f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c456891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1341680d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5a034)) (.fork (leaf 0x1622bc5588f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234466891)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x17a2d4598a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc56891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x124898))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107c5b9842087b707e41244397872e2c421ecca810da22a8c53343d795d2299a1e9c82910f50f16586858715021c021e0c29d052e090a1c9c2a707250efe356872c877b093c34986d50d1d0eee1bc8375048d0ece3e083a4875f22845e988a4874b22c44558248873b14ac0c7820887330f9c277439592620e521cbc1ef11fe0e5649a824887270a84121439182260454123438f958e13aa1c6c51109c50e0e271835f862e0c5412141ef962223ec0f788fe86b70c341858242869f3e647d442b9857238021a6c2b91bfd0d1e15c8dfc868b0ae46fd4343857237e2137c26f1a2d0cde1378d14866b09bc689433384de3442198c26f1a1d09d613a8d08865f09d4683432d84ea3412195c2751a050c9e13a8d0084f709ec675432584f633a2191c27b19cd0c8613d8ce4863f09ec67143078016336a17fc293190d0be61498c8485e70a4c64142df8526320216ec28518c90a2e1458c5485ab0a2c629428d851a311a159c28d188909fe61b82b304fe30a2167c2b318490b2604982c787a20412162c31304850b0639d86990e0d0afe12685cf11ba171215dce13109a385215ccdf5000237da15bcced0d4233ba147c23d0d621ea2012c105004a042a144c07700e10a1e62e8c5f05031764587427b99be093c670427599fa1acc67f427199da2d6c67741819a32346c0c086d3161909be68582531a1903d66658cc916aa3282076c0ed1969002e0058cc5196a03ec00582910526331407a8c77190e32640058293050a331407a8cc7195a32bc6508c95190a0adc63a40fb99162d4c64640f5996a31b45a38c6e80170ae407a829319120a4463d828f18d60a2c62d80fb04e209d413d828104de002c7d38fa517d5002e0058bf884df09bc6034281850e304213dc281183d09d613d8c2e84e309c461f40fb8512313207ac29305220a14145828d193a327c6458c8d190e31dc63c8c6d18ce315462380f504fe09d46138c291846305c07d8c1481eb30dc07a8c3085730a4c1488285196232cc65082b51932321c63c82b798ca31745a08c5e856b32846458b4f19190ace1598c1304963052159c275182d0a4e63e825118fd0a46142828f18d10a161488293050a09fc13a8c39187630cc6138c291846305c07c8c1485270a3462442918516315a147c28f051a0a24625428f85163162146cc410006310a145cc4f049a3142144c271050a30f2138c27b04e230b213dc28104f63072140c2870502303a143c28705123e947d18be88513002c5fb428784de3012142c27104fe30aa138c27b04e2306a13dc28104f63032140c281050a3e8c7d08be6850b002c5fa428184de300a13fc27104ea3062138c27b04e2302a13dc27b04fe3e847cf8be484ff002c5f9427b84de300213ac271181209d413d8f9d1f362f8213dc00b17dd09d61378bfc84e309c413a8f9f1f3a2f8a13ac00b17e109c65ff826f96122fea005cb0517d900260048b99001509960048b970015096e0048b95001509660048b93001509560048b890015001e0048b6d001500160028b31000d094e0028b2f000d09460028b2d000d000e0028b2b000d00060008b290005093e0008b27000509360008b250005092e0008b23000509265858b071639091e5848b05163509165838b0b1631090e5828b09162d090657c800a84732b64005422f956e002a102cab50015080e558800a83ff2abc00541fd935e002a0fcc861000d07de42f800683e7217400341f190b6001a0f7c859000d07b642b800683d7215400341e990a6001a0f3c851000d0796427800683c7207c00141e19036000a0efc8190005070e40b8002837f1b1c00341b78d8a001a0dac6c3000d068e360800683431afc003419d8d7a001a0cdc6bb000d066635c8006832f1adc00341958d6a001a0c6c68b000505d6344800282df1a1c001416d8d06000a0b5c5fd000d05a62fd800682cf17e400341658bee001a0b1c5f5000d05862f8800682bb17bc00341598bda001a0abc5eb000d054e2e0800282a316fc001414f8b7a000a0a6c5b7000d052e2da8006828316cc003413d8b62001a09dc5af000d04e62d68006826f16ac00341358b52001a099c5a7000d04b62d28006823b15c400141038ade000a080c56d000503f62b5800281f715a400140f98ace000a07bc0070aca0012078c0070ac60012077c0070ac20012075c0070abe0012074c0070aba0012072c0070ab60012071c0030ab20002070c0030aaa000206bc0030aa60002067c0030aa2000205bc0030a9e0002055c0090a96002a052c0090a92002a051c0090a8e002a050c0090a8a002a04fc5410011027629f80088137146c00440998996002204bc4c90011022e262800881070f84004407d85260012036c291000901ae147800480d30a34002406785160012032c2490011018e123800880c30914004405f82da001202ec16b0009015e0b48004809b059c002404b82ca0012023c133000101060518004807f02840024037813a001201ac09b000900ce04c80048063025c002402d80da0012015c06b000900a60348004804f0194002402580c60012011c061000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a04533413f849e0fac0a2813e8ad72c3439f856a811b0934054808d00e1127658a84f9093910de58a84368a1f10dc58a4501945628b4287850084ab095449f89b4887f093421f42c185822c32147c233051d0c6658a8319071919361b78b4506d1192e1058b5f041d1926587878917521e1a273cb1509cd029e12880a689d713ac58a44e389c62c52276c4ed162918de3c28b0e8c6b1e0c58746338f122c3a19cc339162118be00088208c5b096455c425b84b62b7a29ec2650a7917fe12885fe8c53240458842578002095a2f3c0951616179a313c8ff162116e600185b88c4b093c09f433b86762c421a0c34116210f8e12a83e28c37094c3644609849a01c2302c24b005d0a560028294899b096426641af835e2c320d4c1a9161901be001806e834b069458641ab83562c320d6c1ad16191806127868e8be71c1458645438e022c32272c26515e900260048afa86471e0458742f389ca2c52158c24d0b890a36004854281f72c343688a810e0902c619180b119a603d46648ccb19aa19bc65a8cb9194a0a3464580c9191902c62f982f3196a03ec2f980b1051a329c64782df0b1e0a1c16a82b30b5a0b3c6108b35184503ee6508ca501f60a32058cc8b01623232155c2330429069e0d38b0c818b0aac1588242817f031405f82428bfb1f8c2eb863e8bf735343a18d4e87e30fc412145278012149c2a145738496167c2b945f9927e251459045f7953e298a2d6c5ad18690bce1798cbc89f713ec7b645f589f63daa2f9c2f3197d0a1e1438c608b1f163c63845f1961e17542f7cb0f0f721e122f6c4ad09362c7a176ce6305da39922f5cd9f0f7a36822ecceb5126e3ada2e1c2ad12c917063a881db0492001412345bf9bb608f46ec45bd9b5a367c5b58da08b77398c4598e648b6f250459045b586be133c1b24567874a159c12445b3818e14b410a45b1926624bc590444584ce111420f45af84d613e420d4177895605dc23b43778afe21ea183c6d50db2091217cc21b04150bd610d820a85bb1ac439642b58dce1ba4122429387da11fc20d4291849615ca142c6e30dba091213dcb0f0f122ee43c242758d2e1e02138c6a90f6e1eaa137c8dd11b60912087c109168a043a076c37706e62c7a073ce6305ea3992005c2710b5e09bc13a828b19f609ec17c82dd00160a14148829319b6332466e8c8b056a039c6468ccb0c4a317a073cc6518f203b46458cc901ce31b2076cc8718ea321464d8cad01da330216ec2dd192a0c1c07a8ca885f30c1c07a82f9195a330c0058cdc8b5f060469242719a7234dc2d78d2704e234a22d7c28b19ee0cbc19b83258302348a145c3250b5e0bcc661828b05f232ba2d7ccd905e632f465a8cd719962d5c66442f3851632ac65482b5051b09fc648428b84fe0b7464b427f85e616bc2d8828b051a16b413f45b1850e318a2d7c58f18e516b661885a31865001e6f380071bd116ae71080051c4516a677583d51dd1169e7a48a831e9513ee58a8f6909f63d9a2d2cf8904ca3e2a17fcf9100123e4a17cc2dd19360bfc2c7829118ed0b7617c85a5050e0b722d2c58f18e9164e35887ff0f5d163e636809518dd16366648ccb0cf619d412445799cba39c47398e631cca395c5bf8e4e8aef15f443d45718b0e21ea2b7c2490adb0944123456b8b021c222b4c6a70e65159e41788828acb1ee43db83a48ac722fc5904561913a229c2cb855d049222dc590455d916a15722afc787161d114e79784531e61157645d82488ab729ec534455994f229a22abc3bf04891556398854d029a09222a9c54b0f860fa22a8c8f91621153e3bf8b0e8a9b1cb40cb87308a971f143e483a48a930bec17b82468a8f2014355872c8a8b3ad475b8499128e2c422a0c7f107c10b1618782c48a7f29945e28a6c89d313a458a406786ca019c1b5453b937a26fc122419d8e062c320cac195033a1cba29bc6690491111e2228447048d148e05980b50485147620083ff0485146e46488d30491146658888ff179e2402289c8fb1621143e33b8679164114065188a2d145628bc12486710ce62c82270cf2f14663cc226fc39506ce136e4a18949049113664e38a6289af111c0a3841e89ab08dc0b9821289a31be40d58b5d0349030604780c1021510de18084368997265c4d08b20899319f433f8b20898f1d5c3aa8b20898b28d451d8b20898727144e1824489830c64188860712d112fe6a98d68897b20a448044bb905e092225cc903162112de1f384428967116458f44af94422f4c51244a987d221f2252cf5704b23d621edc16107b512861188208893b0fb427644999d6a0dec75b44959e5e3cc45208a4304911236124848b905e240a243c80510120422241c30109d111f63688a6888f73a1c74e447583be0912236cef504aa3bda226cf730899119e1fb84e288c72e0c275446187da139222fc84703be288a207c40f1ef911362078f7a867b0cf4588444b945a28ac590444389f213b20b7c1e302dd11063db87b0887f18042e2443789f2139a19fc7650d1d0cf619e8b73067d10ce39e873488531cf43a08b20884f3cbc2248f30882f2c3438c87230e05104e49d8b20881f3ddc12d8f78881b183431d440b8da229ba203c6071346259a0b3c167034209221fcc72d17821cba1f4c8ad115e2c821f0c63b175e18e21efc169049105be0b7824487bb)) (q (ReplayFast.packedGroup 6 0x18ba157c2af0552090a40ac22d0419204e34982449023086c0b9820c84432c3c3db8220901f35343a48d4e901b380c1368e049013380c41b8e048ffb1ac454f82dd0fef04d439a47ab8d92196c3698ed50daa0d1c3d547eb812a0d923e9c7b50fa51f9e1248567105e2e7c44047178f6e1c5a110cb0f0442086c2af869916191f5e11b81048fa71eec59047cd9d5a3b0a039c0730c111f2611b87c5831208223e1c2330411022e0458b1e81f703ec3e0cbb503391eb654f82dc8f571b64784878d0f2f3c5c3cacf271e6d1e464258a9d114d1e3634185a9081e17d4192844d066d1e2655080088f0f086c26a47858f7209223c1c7b90bfd1e0654086d1153e299a365c6cb0d9e09123bfcd7f1b251dee2c28779950221f23bac599154622823b9c69906451dbe41f82488e37160c43e871b02962e94320476984122d741074763829a06723adc6a50f6e1eba0cdc1bf03361eba3abca79106a1d5643d813d110512365888397072a175424647378b0619a4320472b872a0924417862882ef12040bb4729962220d45618512892f125c23b47238b0e1c862eb87ed0c751c7e36886e505f22c3238ec2190456084a366c7e70d9913fe56384ff16211c6e0a5813d0c791c6633385d10c7d1c5e35487ae8e2b2a44388ca7314d91b3636687dc847308e4590470f961a06a45ac81ae8e1b2c44134837506811c262ee86670cc91c1e55282dc8e0b15f414846db8dbe1b6c122417b82f6090a057c3c9015e0e6a2aac89d1142079c2aa47038afe0a42380cb110b9e2b0c58888350a25110635484408dff09241d28841114d15962b283a50dfb1a7431a46f9937226ec12246f79622175431b816b0c4d1bce3d88bbf0f591bc64148650896f26e425b4689945e28c412444b7905a19421f8c3ef07e1072625b8b14838b07140e483ba82b7056c31243fd87fa0fec1214681838a0724123465f818e0f241cd4617961a010c0e481aa83c7185c15841e183c6078450e465b9d863b1424c8ea91d163a52131c26104c6144a2e0cf111e410d167828ee1068916fe75d8ecc8b5b3a4475245ab9cd239fa003c0071ca5169e71f8e528b4b38fc72c4343868616aa2cbcda51b710cc61988d8e8b1f35ec6c7456f9af63652193c3271ad1158e6968d448303060469f432b9a5a34fa16ac2bb0d0239aa15dc0070b7e3952003c2bb05aa0cac0038e0a85770aec72042d58ac60b5432f8dd08ac7158c32d8dba8ac714e42d68da68a730cc42d38d9086630cc42d28d7c86630c9c2cb8d6a864f0bec1988d5485f706041938d4085130934009835b0511060618f81811a5d00be007800d049601541e0802e80e30934059807700e10bde17d88b911860bdc2b745178e92074c2e0433f8db626ec12786ad0d2e0cfa132c7ef04ca2a345608af489f72bac3ad40818a2e0202098c539026109fe13f8688856709fc65c82b30b1e334218fc27f063e158c65d44a5894a13ea342c4a50d091a0e34186848ddb3cb479e46eb9e563cf2373cf2d1e751b667958f3a8daf3c2c78e46d59e163c6a369ced906991b267598ec88d8f3ac476446c59d663b1a361ceb11d8d1b067438e9e8d7f3a2474e46bd9cbe39d235dce611ce91ae67308e768d6f0cd472542b99b8a0ae235acdc705711a8e6ce8db08d37366c6d846959b3a36ca347cd711b0d1a366b98d888017002c6b0468b8016357a344ccb9063d09fe344827f19251a266478ca685ff3e0417f43379efe0bfa197cf811f090c967bf8f84816302c46a442cf8162351a005c0b10016352a145c2cf1a6102c63448325066e0cbc058828b19f11a261678d348d0f0b3c69942ff9f060bfa207cf75081d13ee7b284fa8d0b3d8c27d45f59ec217d2252cf4709491a0e7a284a48ac33d0c2b045a99e8215821a6cee706990d1e772834688db3b8c23685a91ddd11b62368efa8d0339442dfc2bb1c790cd670883348667383c199432d9c1a0cb22d5ce0906550aee00385bf0b56381c15d8e168b5716ac71245bf9c5e38c215ccdd705710c866ea832085bf374c16f43439b9e0b52003c65f0686001c6e685bf1bb9001e0038dea8cbf36dc32dcda30b5b36342d3cd790b4b359c2cbcd51066334f4193c1811a550c7e66782b28303163c0c08331064e33c4666831e8303060468e458f996e158e6478ca2850f308c143434f98420a1a17fc34f05fe16947c742ff85fe3e5a1a7c34f0ac616947c6456385fe3e52252c4a51eaa169c7a744a5894a3d722b0c5611ea6169c7a64561894a3d6a1a6c34d0b523bca1a6c46d1dfd0d1e1a385a91de10d1e2368efc868b0d142d48eec868b11b477c4335866a0d1415d8e1e868b16ac71643359c5e38e2199c333066a0aec70e43358b5638aa199ce2f1c6d0cb619683330576386a199c5ab1c510cb67178e3486570cac19682bb1c310cb62d58e26865738bc71942b985720cac2df8de48657001c6f94321869a0c842df8de28643001c6f842df868e0b7c2df8de085bf001c6f742d5868a0b542df8dde85ab001c6f642cf859e0cd40588cf506590b3e0c08d2085670acc199832b064233ca159c1811a3d0a1e16f858f050e0b5415982cf0b5915763da87b90f761edc2b088410492165c450855d0ac50e0e58a850b070516de75a8eb70a8a16da328c001108e20822e4c17f05f1171612685c90b8915a639d85688c9f) (q (ReplayFast.packedGroup 6 0x2b0427249c990861ff412449c185e618244da49bb8a6214b44b549b9819e09124dac3f307ea090a4c0cb0f13020c8a1dec3cd0735033e07080cf0ebe0ef24d9c0bd0186090a4d8c10b16720432343c6870da90c9e17d8327097e20e469d49af9d7e26b64728ed108d9216631f8b9b0c811db639f88588ed71db43b58244935706dc12449a99996048466449a785b6393a4cfce63116639922dfce6316fe39921a2c5bf0689264e46f83011621264658a82f3170a13aa450c9a30c47168445046218c461884261498f934625b24c6ca8314d906be58681af166e06b227fc4ff161d262e36e8a9f138a29aa30ac615191a03d465a866f015a328418f49898466042a4bbc60d0b961d844bb498782f205f41214985953e260e1428a6293032f242a7406d80da091a4bfcd8b0bd6364c6d44543961a161c2a1479791b21e5a4becf370b5125ee30a89648dfb1bf4588497991c2238c122497791c6178c15849758616097414b82788b7b36bc2de8d8b1b2525ce1088b4d041125c63448a2492df167c367c6cf0af60a422b9c6cf0ae5256605e895289673cbc798845309651a866cf87c71b410766586821b035107560ea81d9163d05260a486a11619254e047860891ff116c1238a4111fd25367618f371daa3c9c1a3894b91b23c5a49ec2830c9924ee0828b4b020d24a6426864c924b0dac5ba836886772c441a08b3f0675248e5138bbd14412486049836a92331a641244913962220642e2490f8fc6175c31d4903961a1214481400380060e141234903808a069a480c943049112f658884bc91ff000c12448fd909218ba03ec07d084523ee0ea81d901d9218e54f886291f32a0453748f7847a1eba47acb0d029206aa479c10900660412478c5bb1cd91d56441875503e60922477c1130112042a23cc479092d0e3658a838c91db0bf405c83c7074d076e6a68d4f03a6076c12348e987a2239e04983648a6f199c29b4855834e01740d4480d822e046458f4461962a13e423047ab807a1c0e0be81a68b3b1674381478d84a609221a7c34f10a91b4e1a78edf101a39cc7428e6d0f551ade1a7878c8d0f3b7c3694345901a3b7c1a2446d9dbe11b215bc2b70d0d0d0e4048342865b2024196433390120cca167c8090d6d0aee15b82ce85170adc14540b1856e02c2143c2b710120a1c15d4007850e0adc404800686630adc14383308a730adc143853885ab0a1c15b880905aa39fa0c0c287056e0602193c2b7050e0c9a17dc2b7050e0bea18fc2b7050e0c7a07ac2b7050e03d2347c00b0d1d1a36005868c8d070d3c34144a5869e1292342c34f0d0915861a785608b530d3c2d446d7901a1b5a36ac80d0da90d1e76f8346869b3b7c76d834c91cb203478348d9901a3c2241bc60b0c1e0912136c83704da2c4213ec27d06c900a60d380290359234e0c281870485180e30186e30e0923460c7819104851f2e5388a7716411f1e3e587c70491233e12486891082288a466c3d10216042404780550485232e17383e3163d205e423881686ff0dfc034824685ef398c17b8e64870f1684552889c86ff0dfc1c38b1e91930a7c1528242918f05e417c466f999619bc664484f96223a3424c884e8463062411882108a871fb42a148c5846602b410748c1850e0adc17d85fb097d22f6308896485cf0b9c1748b1e9157266c4b648a585da395c71d8e42911f103c2fa844d111d227e3d48bc90f4d14be2978b14911b0f1c17e83648d1729e4536400b856e1a2c44f8d3b11322234005489f859e002a44cc8391a4d203678089c71e050ade6768cef101a0adc587480d82922c321a7caa31ea10a1e143858b069d2026404880d1621223e7c382fe911b0a2c058472b8e562c4230cc6190bc20ac2408c0ad046e2042445c57f06ee07b443e488982fe128e2518476910f17ec69448819622175443fc9490aa1072658a850b03910ec61d883b9163d21e60c4818b14c91e1e05687869047208c41e862e83d707ac51243a7874e0e6a05dc0bb0172259243bc283078e0dba436c6190c3a09123c4cae50f1103ee586873f0da203ea1dec24509861abc1de486b9546227209ec669027a190239bc6690b061cdc31ecba50c7921a6335866d1641219e4638a731105219658888370dfb175c289455f8abe2e9437e443f8bc210fa37ecb0f0f6e1bf22afcb0f0f6e1a742af48639502102a430c84b1451217e55185a11139217643e81ed10f5216e2c585870c0a1dce0be8b0c83430c8c0d086368b732c3c3f6877284f309e412b44c7807a18120a5c14b027a18e2043c4c70b7101ce043807283d707ac50e47e7874a1f9a3d5ce831d363ab43d542f185e2091a046c07701191f1611887c490b31cec1244857849e091242acf290dda1e34429cf371e72109c78f8f22904b209431747bf9b3e1efc6d04851961e1ee42ea827e89fb13f429e484f9d2a0ace7548ebe84ff2c3c31a8bb50c6d03d613f80f5056520fe7218e5690772c4403c8379067920e66a681cd1a9d20ce75a838b1d6d20c63538a25036e1cd23b1c5850ec61dea3e0cf131e4517ce3e085f28fef0b7435887f6905735343a88d4e904f35dc6bf41b58d4a1cd40da87b090431a943d781b50e69207e458877a903b04340338390903720643d844db9d6a136c75b481982c2055c313416382d6058c31341658972059428948179052) (ReplayFast.packedGroup 6 0xcc229cc1f11ac614e20c0c1f103010bee0f882fa81eb07c407a44bf9ac612fa347cd630d1d002e6b1800b1ae23622207cb2b081d1136595844c968329247414b3f9ac635ba59ecd631ad92cee5248e849673162c31d4b3789861abc50e4b35961e1d743f18ae70c261b843ff87dc9663160c2be8249098607aa16ac27b05a9154e58a84f10a0613b21d9c55307660fa2597c1ef02cd200e401859b14190ea63538a3107511e163db8784805f00f40174a91828a1892455cad113810b5631b864909fe2a420aac1550c49026e353809b1446068c2a741bf95ce184c455419995ce184c3ee409b833206fc511408b883e022c20d809b083d0a1e6b18a4903e20a1c2d585bf05a9223e5958685111d2cb64d18966879f2c340228b0d028a12440d3428d879e0a322dfc5bf1c9d2cae7b78ad31ee11a366b18d6f0d1916f66cc85bc9653059c31f4b278eca2c962858ad313810c8e2bd881282cf0c8c0b3863682b705140ad4b23962223543134b1d962a13e418482f296372c541888b198a221d9258bcb150a520c242304765962a1d94271402b8056091a589c94b1e4d2c2e58a83ed16132c54288850e960f2a0423e4b0595ce2c0e37085f6852709ac149417b830605ea57fc6d114d116262cb8342812309ac57f40498b120124586407181220c0c0384b01846626cc3b44aff89f2108a57ec61112cd25be308896e95f721044514af986da2d241b74af783e217ec58681db13520c9a57ac233018e1da20fcc23302fe086c056852b042907a60f481f912452bce0a381aa95e309144bc862e863f0c7c0f8cc8b019232320f2c1e503e2248a241c51109052bbe28883010dad2bb64d188a88ecf239472d4765971613a2337c7650ece091218fc31f01ea19bc65a4aeb962a14ac4c9846116222c3c3af826e95c72a7c4db8a688f9f1fcc3e786a28753288c5ea8a24873f0e7c1d44703961a00e4381478d870a250c3c648e78b3e2b8a28ac51511cd2b8e308870495bf0a0c28a88e895bb05244c04adb818e25ea56cc2df1b5236f256bc9ad1e252b261b28b8106cd2b1e42789ac94531ac45144a198bde2862562c1450835241619c803f068120262eb890482bf057c09f42df90120b7a1a1c80906850c8640483208d6b202435a42b990120ae2143c809050d001e404800685ab202416a4abb89f20f9c211498f8c0e263a3c6c78d048d2ae6056811b02152ade54e8a6c956b18dc19186390266059a559c36b06d20f5442688a6809b013402581ac8ddb3c7c2368f27069e1bb478986b71e1e138479b4ab189ee14f2118c52b04612abe40286b10bba227a4c1caa313050c1618288df162100d61b7803506c92ab61d182fd07351e5e2c3863a8d7f390c72e85790d723a1435f8e990d863ab43438ec30db227a43cb86b69553016c3eb4aa781c603842d08a0c93a726fc4e948279b5a16f42f588269533016c08749cf874a159c2c2887c8f8f16644e747c58f8e2c3a118c231169a1f12461ce631186399254ac59f1139291e50e8bdb143d1ece40286b10f6517067998f3509c23c3c2e042f19e5e3cc45218a4681cf398c73280e705e12a460a4841a951b1fcc351414982922c3a544c5990e7e1cc202fc05f084523662cd88d88943062c2504a6f94e62a4c537451b9cc6146c7324a858d321edc39d861a94eb1abc3004a6b84661da252bcb1513222c3c27f84f90df909563398254949f19e42c186388cef19c433b84949013372c3f98dc8816320240588a4b1a8502c60588d5a949735346a78b651a75292673d8e79060a237c5884a479e5e23fc798418d8c1a0afa0a9c153031a09121d0c39b075a0e8458f41c78396071c58f42b18b9a0ac2522cb210f762af431b4a3b94da2f0c5314a35936a189241ccd290ac62c346ab8d59107234ec1954a3384de2592516c99312c9286e56680088be317c450cc1a104912856569850b1439284e414826f0c5d2836142872c9273168446c45d99d7e3b042ec8ea10b59104e49c841294172a7c3b686d10e71276e54f83f893831ac454f8a1c87530ea458f48d9900a0b72351c20b16a2084234ac6a30d2a367c6d08d9716d6362a36bc9b509f2139a120c97b041108e612082388dab270458a45658aca2c3a1a6c34d0dad0cb61a686d485bf0b7c19642bb8576356a404c0b11ab91b5e46c86d688db236478c433588da3aec76943338666202419a8e4c93af0ccc72448e58666391a236c46d11c90d1e76b83468e9f032c4eb474b89322c4426d874f0e9616da3f9c7f3161d14ee29d89da84f3005413c4a0981ae02dc4c246f78dee2c3a502c1df108e117c5df8a268abf157c58747738fc61fcc3f6877304191c7e370871e83c71d9c2e781e28de3236c3784443962a271c2214289801a0a22067c0e3019d25d61fd89748ae715fc2b948ff88ba23fa2e3c7610b8e176c15844b791b612da03dc281160a01ea2b1c2b70ac5280e00f801907752806225850113fb1fa431f49f5847a08cc44f49f3821a2d44083485d950221724f8c83514f221ea4f7c139049127b658a852b05e527ae41a8ac3120927a676a834693cf16843964605938e0bca02cc0590c09276e12282850d561d7c4e9427987fa09e24ecc23d046e2a8c142859f0aa9275e066824293a71a5c30046038b36180a421ca2f108628824e8c1eb0491273e39f8732939b)))) (q (q (ReplayFast.packedGroup 6 0x90a5f1ce6d16812f8602281d897b708fc16445c58bb617125ebc32b097d2f563068a328c331d8430c42bf8ec20afa172ceb51d6e2db41c4838103a90a56172829497a7023c1b24bc794f226dc3e58bc714d12f465ce8f308d531aa4518869d0c371edc30d46b7817e254a17bcea105ee000c73886c316761a1c74c86d91d5a1ada5e7c4bf1b011a2e3458a6d1506106a5e6c4bf0b1d2f2e75a8eb710661e325e1c6a9148612ba5e0c3270b5617644d64bbd9c8a395a3c6c9490f19155e1428556977339b45a08e94813f165439740978fee2e7a031c09f012e018c1cf46538ca618fa5dbcd4d1a9e076c1288748976b181c5bc4bb38dca1a8a5d8cea11b2e209c6e0832111ca364c6d486bb1cb636f473882df1676390c360894d9cae1b4a35bc94d0d6d2ebe002858c911f252c7af888e8f571eac5864bab9d5226ba5d3cdbd05bd2e9625f8d811b25223e7938f370b52223a5d1c12b163d2e8613b82568f9726dc345444b94ee1f2c2258acb14492e7e41889d08f2b1b644a587950d6d1e265668788973b116c22e824696af1d944ea8b56973726dc2ac4b37874a2cda595c7531641176674b8ea90bb22cac75f49b1811226c22a5c9c3102d119631b86350fe611921d9c54b07652e663548a43143d2e5e18883ab01720e6a5cac09312752e4e5608abd16410bb600382870b560bb471d472b8e562ea4246481b8f72206a5c8c5a70b552e3641488fc93930c441d5865e907b2b444e489c0904b20a4366c75f08d31d8412243e19b3e1ef46d04061841201841054231961e08c41f08b0d08d2033c308826e88d308c43068b0f07c22c342358469019e1844122882914ad16e658787ed0b721bdc1244601907a2092057c311075602ba2f8c6ab0c0111be06387c886472b9c3ff87dc84630f8458682310fda2c3a118c3e1161a2c3c11880cf12de09ba118cb0f07c22c342eb846b08d2264427f89810d322c5427c862703de0c8c36886cd046211bc55586b10be21ac44c884ff162a0c442718ad317221ff411e80c7041117c64b28a55170217c41248b9102d21e645c64b918bae189c0f782490f0a20640b487a90c7e08f44b94323961e175c3668b1507c22c34234846b132213fc4c0869909f22e445c988dd11b60c8c39080ad0f912e4e2eb81ef0c4e05a412487c90b0202b43904b918b0e1912366c3e1161a2b9c3ff86cd0eba2c3a516c311145908c61f08b0d04621fb4587423184620f84586846b08d20c643688b15155626441c68b1b161213fc5168b0f14aa175c5c082c10c4e26040f782490be205a43cd879d171b1914377873484632e3458a83e1161a08c43918b0e971b0f845868ae70ffe1b343ae8b0e97131a7c4c04b83818e1f0a5c0cb0d0e7e16040ce4b7f8a762c3a5bec5c70a752dee30987c296cf2efc5b34b699a762da25bcc9a312d104e609c863e84eb2b0c13a49d38dba1aac4e94b77909622aa5b4c18116d12dd62cf829096e7167c5064b6f8bae1ca25b6c833048e2dae75a83851d6d2da625f888703e106fe46a81be96cf03ac0788b5c80073ad475b88330006136a43fc5d310fd2d963f9854e8e931d243a8824896bf211c1424b5d8d12289c25788410d5209225adc84714192d5e56984ae96ab2d54320812d02761cc25aac13302821cc25a7c6a9095d2cde43e85830acd2cd63f88aeb8fd22c820b1c1ef02c6092256ac8590c82162c0d34ab5800e16aa1f0cb1507c2237c59a846908de11ac5558ad505f21da4105823d161e1fcc2eb8b3113220c0452b8aeb09fe07bc41485f10b061f2431d8ab50c1a1ac45064aeb8ebe1d8457544c19346130256acb1507c2237c59a846908de11ac58785d713220c541808a5709fe07bc4148ad50fe61a8a56acb0f019202b44d98b310c76093c2c182450ec228624efc7850f61242e18a89b28f9f1b8c47346af947228fc5904547966e0912232c149035910962d0854687c32cd45a78b1508d21194237846b15560bcc23084e309fe13d404e8b0f0bae0f8458a846908d60bcc58785d709fe138c2308b3508ca11bc55580c90a162b4c21280c90bae11a4237846b0ebe1d84575857d0f9d109635180ad0fe617bc31d82d50342160c2be878503de2374357826e87c30be43b4820b047a01843f9898102921f241f085d708d2119446a8ad516461ca420f842512161ac44fa43e18a162b4c48986b1113e02541f08b3109862c94512884d13be022c1e186f106da28340418b4a966318442be863a8d5f1abc59847cf815a1f3c31d4aeb95d62d4e122882914ad2d3e234846b071911062f08440969b270c378490b8bc62b44488890b13822974261861112d92d2e2d189f29227175c306876111ba244c31d875b03de160c1244b49922e2c8a1f0c6b10c0e0f8438c85e10c7e2cc432381948457085c1158210887f1d8421f482d905a1bf25a3ca41049122e645c8248968b23544cd89689687052420f4815842e2052595c4991d1522de3dc87b70fa622dc12445f582761cba2e0c59f0e09141678f8f230b8111362fa844c89d72c54278850509d52bde27884f5163d292627f8ac308351bb66b18af68d7f292459586be864f2cac37641f19ac607c4193434f96560d3a369ca4916561b4a460cd6303e2230235bcb2b0d6d16ae52485aa8d832924360447b949211ea003c1f11ac6001a198c1f11ac6) (ReplayFast.packedGroup 6 0x3c7c5868f3f049a1d84306818d12d2171c04a83d501b605e40be898706be26d411c8e4f03a63cbc7988495148623fc3fe823d11dd074e6cb85eb1b5a370419089d70d76396c7388b3b0d8235fc7878ea10da62ec472b8e3b1c8a12441a185970b1e12fc6a68d4f03261d242d78a4903dd000e261824514d2093c3af8a7515060524348870306be0b447278e5b1ce22cec36081d31e5e3cc422e8a4108b6000c5db86c3097e1a1c2c785970686391472b8e6d16823a6c756865b13d20c9c4d68ebf1d523a5416941d39a520a2c058868d167e360c34a82b91b2e36b46e083210666275c35d8e5b1ce22cec3608b0d04361c0c6bf80ad1e1e3d7c75086d31762395c71d8e45008a0d0c0d285970b1e12fc6a781d305a60bda170ca79136e29a216ac59f09850b4e74581fe85a32aac0568b1512150956608834282130b4408441ff962a13e417989b500ee254a0e0cf2f1e62125422e845b0ad9036e05686b1161a086c109823d05ba1cd42d189f30226036c28b870e837307fc2a58b0d02e62c3c2eb8205023a2c542988aab0372239c16981ff037a07045da8aab040a2e6c7878d29051602c43468b3f1aea360c34a8db50572362c6cb8b0f0bd636b46e083210666328418f8839167a35fc2dd8b0d02e6175c08e8b150a623d7c7658f1f1e7e09343b0860d031a25a4461809507aa1f5c0618c1d136a0c5411c8e4f176238ec12a42d3848a130c3af8a7514d2052454181ab0b16303a12acc0f10ea295a11cc2d3174107fe6da8d29051602c459f8d751b06362c6cb8b0f0bd636b46e0832119420c7c41c8b3d1afe25fc6de82df13ae175c102868d0d2a0ae4199811d162a14c47af8ae515c23b2c78f8ea1161a2aac79f8d3b06560afc78785bb0a9624e447386bb196a1bb42c78597068639142bc8e5d16761b040ff8b0f0bae3b2c78f8f3f049a1d84306818d12d2230c3698e570b4a393c71d82d31136225424887070f1e1e8c4e089c705aa302454641ff848a130c3af8a7514d21a4453982390192255455488e7048a093c2618b15161a2aac0ff817d06be242a0ffc2e105a62aac47384c3048a1d7c53a86910bae2c3435181ff047a1da20ffc7f311ce130c5348245049e0afc7878f5f162a3c7c79f82dd0fee225c44884db164a1d947658ea106020d7c74584c710b638ec31c86bf0cee125412a81fe9553393c72b8e6d0da62d047978f311d36117422d8a411d5a000c5db858d0d923b0c0038aa88473130c3588b150a623d7c5708ecb1e3e3cfc4b488c3132e1b4c72b8e4f11362254383854714461fec11c4aa98d0e2f02485c7690eca08f4592889705b915962648638857f29e45714205961a081410d86e5023a2c5429886a2840b152c102860d050908166da8b0f1942152c2eb811d14b6294c58a85311ebe2b945708ea11556230c2b28969161e2ed42a5811d14b62c545728ae1161a2aac170889b112a08144b4889505b20f545da854b0dca06f41428b25049a0afc04a8aa906ca030c4858c1a840b0f542eb86b1050a270451182bf15961e8c04a872f13e6081426584c9183d15967278565050a2c3c4b483d5176a1d8415f85c7012a34a414580b10d1a2cfc6ba8d830d2a0ae46c58d97161e17ac6d68dc106420ccc18f8839167a35fc4bf8dbd05be275c2dd86bb1c9e396c7388b3b0d8232d458686e51d963c7c7508aab1e7e070435881bd0e4e1c944f987d718423c3c60e86d3062a395c72283430b2e163c0f88ccb0cfa308c4518c2513811596694828b01621a3459f8d751b061a5415c8d8b1b2e2c3c2f58dad1b820c841998ca1063e20e459e8d7f12fe36f416f89d70b761aec72d8e7116761b042eb88c3176a32d42a58ecb1e3e3cfc69d86b1050a0cac3b085c70dda163c2cb83431c8a395c36985651e1d309656583e89847213442083650b1a2b4c38b4c21961e175c2b2c83515861594442855f0b06233a60fc7e90c7d307605e80c31366306e0a28a34823b2aac4b2854b16fe047436e8bd505091c56536871514fa1f4a0b8ca2f1082289a0adc17102b5306658a852d0ec930260bc817d1812261a075c0f701d603c44674653996a2a343294c1788b6108a236c46d1e4d2e5e1e38299172d07fe7978f31147e07fc5904215842e0852234c6b1138a270c4e38b150a5a1d943028769163a2b4c27f823d03de0b743fe87850b3e11a43d74c15959621a2609c9b516392f064f48bc098232f342cb4c0f82e608dc35187690fe6032431d4beb8fe626025bfca6312ca22f430684c293fb18343088b7e8833107c5c584188ddb32846948beb097e001437648c39e623cbc51f8a3912ca25a457084cb0cee27f245cce631cca230c45c4c0d850a302e423838698130d7c5d04c07946e21a2329c6070ca625a207ec0fd0c75301658787610c1a300e50c8139827218ea045c1470115300652188fe97ff2f9c12349ef8c7627bc31f48f191e22d025fec0b905f1185641c831f0c2a1c7c6504bfb9cae2f8a553c6ab154d2fe675a8eb717ef0e041c48b1e97eb0a145314bf3845a084a3d5cb0d09221eaa5f8cdc1064109f61c5878c80db142c121835f04f900b6016806c97df355c59e4bed94ce2f745314beb994234a458684bf03e2203c2c64be982f2057a13cc3c104f12f4e18b8bd297cf02241c5836697cb145c6a746198b9e186213cc35f04f2)) (q (ReplayFast.packedGroup 6 0x22c11b824d0ec218340c68969012a0f541b28315130e307410442d3930e1a8a162c2e1050a173c38089eb06022e1c326408b8f9e0a14261824514d21d7c04540079e1e34a414580b10d1a2cfc6c186950572365c6d68dc106420ccc4eb8e5b0d7239c459d86c11d323ab43648687194203d45868d3b06561bb42c785970686391472b8e6d16823a5432d8ea913d2252c1a78f13135a176475f85ab10662dac2d381db1c76001c2488ccb1992135c0938b6c850f03845ea41c9961e2dbc18081c884af166439941ff835223d45f5410982a635d45878bb5196a3b2c0018439087610c42858b0d1e7e12c41e88d3b17a607fc71d8257015a042418a898705f109e62118b59083904262eb810884af34a414580b10d1a2cfc6c186951b6a0ae46c58d970bd636b46e08321066603d441c8b3d1afe25fc6de82df13ae390c72e86b90af22cec3608f5f0656142c7508b0d19421bb42c78597068616941698b411d363ab4364865b13d20d3412b8f0f086e252c745834f1d2a3c4c75489ad0bb23afc75a8eb710662dac0ed82871996332433d81270f19095e2eb850b04ae2dba084c50b086e02b41e884ad0936139c49e855309fe13d4313880d07022bdc40a822d0212302212bc9eb06022e1c49e41ff83fe0c5414b825683ff2c3c2eb850b130e00bc13c8625071e1a8c0a48bea805f030c0174153800610ac2188aab0a622594306896b1342152c3e5896503fe2c3c2eb88bd16fe130c1228153131a1c540b6842309fe18d20ffc99712d507560ea8246811729d45418b4280072c540ff8ae700060c4404582c503fe2c0c4e3838c875b271c58141e38baa2524313409b89fe13e4289408b83fe2b9c001809b161a022c10d8173046e16ca04ec48f09ea0eb4111853c81172c3c162809b00062aac0ff8bc70dc22c0c5338a8303c61b8455587ff05ba168c3fe83c9161a271c35887ff0eba0c4430280db037a13d404e87a70b2602543c289f3000a022a0f1c9c30d62078c40184c28117045c08c808b07210b16001852d1629078e2f081e283ff2c3c2eb8b0d0136086c00180b9155607fc4e38b15062214b41c68bfd0c961b9423441ff961e175c586809b0436000c05c8aab094213245fe88c70ed2192c372817d047a0b1458d81fe8993000c25084c9163507fe05c83c90d622f240de82dd0ffa28943d488310b462e7c04a83db0bba27cc0ff80d50c4e13fc36a44c9961e2aac58680030136128405c84c9047a1da2264cb0d0d6213640de87af0f72132226cc21b01722ff432586e50fed132638b89d0894314b458a432799920bde0948ba285a716ec73642d18ce60472102c4ff09f22cba04dc09b155608143ed860f0fb2182c11c4205961e026c3f185d7000617f431d85830afa0b444e389c3162a19bc188852d04090b46582809a8473130c531420585e62c7427f8b2e83a709140808a0c837b2b4c06d411d948a2c3a04dc09b00062c3458a852d018e08dc3b440db962a0c443b2409b961e000c5868aab0136036c297811d162a0c444e3838d018e175c234411d92c214bc58680c7161e29a458a83110bae2c6c3b48765047a2b4c3588b55113e2e7c0f5878502b205843d7863f0c821dc4438880881b72c3c001809b0bee2aac26c8b0d162a0c44296838d1556031c2eb846881372c3437280031556026c06383c9161e2c54188852d01b62b84572896114b6047206dcb0d00061b8c06d860d050a130c40b40db95562c5437280c70a5a1f0c18886e3161e036c26189c7162a14b43b286050ed2082c58e8ad309fe08f43f9891281b725b458785d701b505060a081330e5d04763e186b10bae1da4105823d0fe618fc31d85830eca2b4c51281eb113e056408e8a37049106e612980e6823b02540ac8249147a06dc2648b4b0e5d036e58a86e5018e14b43e186b106221d94593876904162b4c11e87f3113e28940f5863f0c7605642c18249036e224c397409b92722c3c372898f0a5e2b845728a5b15ea181c39b85d70c320a14000882910461ac458a83110c0e1d9452b8ad307ea2abc512874f049228dc1058a3d0fe621a431f400380062b9c4b286211605000e586811d162a14c400180db023a2c542988003161a1b9452d809b0a2212843b28315037a307206dc0db0436231206dcb150a221d9418b8b0d062a261c58785d70602152c47386a316021fcc12783f5048a0e3c0f78c0481372c34555809b0436231204dcd3b1a520a2c058868d167e35d46c186951b6a0ae458a8615167a35fc2de8dc106420ccc58686e50a223d7c7658f1f161e3a8479f8ca10bae0c7c329832b0dda15bc3b28301062a3a2c3948f0f0b76152c5d982850fe61834580863f0c7625a446183f50b06295c1c7882f10ea189c3508e3b02d236a447282491b7a1aec04d82df08f622547218e4f1cba2532001c11d162a14c458681b9102234a414580b10d1a2cfc6ba8d830d2a36d415c8d8b1b2e2c3c2f58dad1b820c8419985bb1556081449c8cb501ea20e459e8d7f12fe36f416f89d70d7634ec19581b9015a152c15f8f0f161a086c08e8b150a623d7c7658f1f1d423cfc4738003161e175c6da8d751556081449c8cb501ea20e459e8d7f12fe36f416f8d3b1a520cac0dc80ad0b760afc14580b10d1a2cfc6c186950572362c6cb85eb1b5a37041908333023a2c542988f5f1d96) (q (ReplayFast.packedGroup 6 0xd92593ca790a7d2bce69d8b0d1a4e17ec5eb47bf8a620bca020c9b70081173e19887bf0b110da6426884b06d109fe2e7827e95c721344744add954a291a567cec113590f7e09c83de83ab0e240ea49538226254a247c51111d10ee61dc848e87af14c41eb8a6597be299212ec25d07822e8255dc7f3043618ea559c6e500832a7c534403f8a461da2018c03f00620daa019c04100660daa554c75f0be101664698058904f35fc6cc88268f87086c3e14aa7803e006404483bb06d52a3658787ed171129f62eb863e948b266c425889c93632c4446a8b23120e25a2053c3790112044c053415782ae058431348b5822626c2337c66f1e5d06b60d68b0c90f738ec45a48019326142c27647019622237438041db83b617ec586402b8e1e2154015479787760cea27ec36b07aa22720e2cb0d07760714579448f891e13f230ac485111117362408888861f187c1874527951621ea284c5cd0f2d015e2c3819c8097015c025841880bf017c20d43cb87961424293430f90021852154c30f055128e623d86c290b3173442c4a17942e0e1251ac76d0e71284e0c4853308ed12864d1896685130254144448d891a0e5425048b388a2133211fc05b047e284a1f1c11907c50b8e17188b31105289e2838b1e942f0ddc137428d8a0e0a32509c3d11729192e3258f2e94230f1c1cd43219b520c8222acccb1992049c22a49eb938e298a22ac9a908aa0c9a448ca27177e288a235c8e508d503ae4db80ea8dd30224374460f8c1e22424ecce710d81274e2c485eb161d0cc658783310bd616224e8c0c709a9272e5f08b0c81fb03f4137487b906a21ea16ac2d5130527263f9821b0bae2cc23fbc6b10fee066e3d3819b0f5d0aa61548ba0931b02f43b448b7966209ba45ace4f0b762e420cdc15d0335146e45a88b6815f0a8c05740e781ce094428d497f847a031c3b449558f9e09ba0ccc7ff0dc20662004c99d159e201c00447b188922aea0cdca2503d6066c124432f8bba1ec217fc32f05fd06663f1819892a70224086494d961e1edc3af86910c69078e0a981e30491228e1d288a28eb71ffc3ae875a864f0c9c665438582ca1d5425c41d5870a07521a3cebf068d250e2ec83468f7f1efc2c6492193ae396a489cec1068d06e60dc851a91471664451475b8d4a1edc3ad46df8d621fdc4878acb173d166e1af895285bb1ffc36f859b05b9174e0b581610f522b4c27444bf8ba612fa487c6b10fee1cd444982489217144449048158c0e2de236dc6db048a167c3ff82dc815302a440a48ff8d3a0f7a19bc6b103d50c96192833681d72d9c07548e78d4e287a3adc7b1175a1d6a461c97f174d224e3a28747164122462be890e90e3168c399485f8baa177c2ff485b971e0bca1dec9c716390a6614c83bc90af1664396483d81ea0caa235ce5b071739c43c443818622142c27141d587160e040ea400388d6000a41cce3b1005208e18080ed06d52056047810c90233abc76148099a9a075c6a748038b4a16ec5f147db897212865d486288007128400147d997ca35323e1c98704251e8e6a687491a9d02de06b80b713b11e3e0098a348d6b038c5094287816e0a1a199c6b506650ae615c8332859f1ad4167440f85720b3a197c40f065d0c9620783248d832cec360478d96763a6a3c4cb3b1d310aee15d8b3e816302c459f43219b860c823a7cd5916791ca64e58b568b7307bc2dc471598262c52376c52d1391119613f84648dd3249455946d78dae2c52350c6e90d41078e0f18b1082a7054c58846d5900e1e22369c0c916f518662418b14844b1fcc112451f91ba18620adc3f502b5027628f809c8d931d7c4e9443f8b9610fa35fcb6f162117662ec884e8d5f2b7420c402f82fa00ba350c59f0ffe1eb2346c93707c514f6568853c8cdf1abc79845ab8b4e16ac74b445795ce259213ac275161d115622b8455048d194e5e88f2e8c9728e4798463995ce298a215cad10ffe10aa312c7ff0c2b1d743ee460b89fe09e22f2c9b505e516ce4cd87908b2f183430882448207040c122457989f226422b6c99b12d514f6418883c8a5f22c42cc88a88a2b0a1410984d98bc627d226bc4f906b61812264c1b7143d126e53e849a897f24d431444b1897e15ba17ac98705e912b611987688943266c4dd449b8fe22732234c52d15e9046e08d810e88770e3c4868b2288732b4442489c3138110c656885e5100a10ae358889e85670acc1a343cf942e284444f41ad835a2ccc0d5434f9cde2d02001c34f161e000c3ae87e30ffe06621a7c6e100050d0e2968b9686472c3410d8179079d0b7e37083228007000c58a42d3863e204465042c59346217a0e4c3a5114106364028aa6827f332c0938cc8811720a442b400787a22f4a001c003000e022c218852d06220e32045c007000610e421d842b08622c345558233011614c43e5896b04f20f54269851481171da4061838302f204fa003c003087210ac218850b161e2aac003831107920d9404a854b058a152c0454153905e250c25c410993ea1da2045c08b0ec20632003cb0f000610e421d842b0862142c5868aab176a054c0848e4f000e086c2a582c5011609343b0860d031a25a404a83d506ca0c5416940079aea36d46c58b0f0bd632d407a8839167a35fc4bf8dbd05be16ec2a58ecb0a163a845868f3f03923d7c21b8e8b000e) (ReplayFast.packedGroup 6 0x3612005c2bb001502c60588d828f4f02c46c2456f8162002a0b5c16b0add163e0b5858e8ac705ac6c0431f863e158a15bc31f056d03d607a85628d132a2c344470b81de1c2a2f8caf90f4d1556303855480b31d7402c415f930e057a12ec6cd0be1029600a825c81430284052400f854a003a384ca27161d131e1e084c68d6f270c47e45338c0e1c22233c2ad0a6501260a48048852f0a5c233439986020e6214ec3f5152100ee14e803a88fb11fc23e43038a222d8a113c303044d124e07288a286270c4c35b43b5876a124a0baca7f15c21fd2070c0e102e91f1607487c48d131a7c3448835158627da385c76d0d321c2a057c529015d229e55188a085a71a5452742b985a636d44538d8505722fc46ba882695632fc415c4a4f95620ae22accaa30ab1274e07a82b691d7362c2f58ba8914f002c6c2869485cb130c53141cf85ca073c0e88bf88fcf2a743e5437791d60dda29cc53913a51ab63098b88877f0efc3568735026a2e7a36dc67b0cea1f9a1f8ca4f023905ee55286da804305ec1f8401d80420072245c05b17b5006e58882530036092413e848a80d309cc03483668fbf0fa426588a68f2f2c4418087968fbb1d743ef87dc9327264c58a4a898192184c10445f1848a1a4c2f845a78d622b721a7cbe3069e16fc2d34995932a25a22adc9b70ab51bfe1d283af154a166437f42d381620aec14582b71a760b4c6934941854614a423b46b7802a004c35b415f82be090a299c53311d918f631e86408f8f2a245dd87c68fc31fcc3f0820e8f8b03dc3e243719d6a250475b401d803a09cc1b846638cc2198c3964bc796222f1c1184bc98d621ce25e3c26d0a251c264028708978314ac2e447a786da193404a8ad30f4d1c262d089a30e112efe27f8626976b34ec2fd87a09563209c5f841a9845a0852013cae70dc2032458787e30c49008e0118027035112d627f899083e307c42c7428d896a0a321fdc01700222c541fd8382952b212c5528a948927087429084931561292658a82f3138e0fb457f46bb8602090c11346b98d721aec2df8e5a913b268c423889c92732a9449c436587a2024c13b836486570c7c1954113822618a22aac5a1100a268c3848554822709b45244111822602240884bb3962209bc35f4bb1839a1ce242cc2c51546079c45047a19a862fba3cec60d10b108d63cd879d0e5908a61148235163d1d0e58a852901b507760ee874316191cc639887a10e6528865108bdf143d21762c3885c975b2c5428583e7086d069e14d81a69753365c6d640579502015a5d1c0c912f62f644b34a858d4a2a125d0ce4f0b762fea5cdcad313cd2a5e6a68d4f0e9a1d4c59049e7936e2a7c51247479546279a353c6a7152e1d1c39c47f9829a1ce23eec7f90fb92e5e2eb8644860b2c541c0850b09c60c144b44b9184de25a2514ca9f14512e3e3448890854f0a9c58a40a7962a142c0534b8d962a0e345c280a6952706645874a71952629c45344b8992ce2f644b249798d3e1c2a37dc9790ad915e62bc8b1489471184588439989f20e620d3c47f0945012602486fb034d2e1e13082a896ff11fc118847682ab15f44f84143828605521eec4f9173a09a41ee8b7b828e091a134c269182d17c636585f096df17ac2c4437186020eec1b844c7936a090c1af846784be2e821ccc50b07310a9e28584668307060c15384c682bb1ebc0ae87a694db2b4c3b2413784921db409b87328a4f15fc29343cb846a129c1e548e79486239a30dc6990c35217e3c2839510be092249ac5d50bfd0ee64e183b885bf08f411b87fc816b177c49a892c80b31f8431082de807702d401d80588bdb17b418389ca8bdb270c53640ab860e130c53440a5815602942f6828c88fb1244541847d16192da6122884515e10fae0a283eb083d17ce58686d10eda17ca5b3c2331729083611e87ff04192d8e56986b1113d021656887f680eb01d4042860896b3013c0874a2f945e1e121f8c24307e22a425aac98705f12bfe54e8a62874f08f411b870685fb0bf41d3485b962a216c2744af385060f441b84a478da20102442c6770cdd12ee569850b148d02fe4178884801f004400785a3017e131a25ccb110972055c25d4a279622184c3f185d716aa17f2460c503144d07c618f8af282d723040f88b0c82c305ac0b087a89567168c2d0823302092ab63f987e304152a3e1e48aac85770aec6a680b1051634a46938b631a9d285e50b8b1088972f74225448d891a2c4202cc01100b1228e07488a282eb038c0ba478f87da271c54f8b068d6b2a8c57f44bf82fe2aca231c4bf16210e061c08b1483331d740cc43b991ae2e32059c00f0f1d029e58a846309c501e603c80a680e70c5c05980728447088c1dc40d781ae1ad200cc01d0032076a00fc021003e076a388ca8f0e212b5631f87f315a91f6e3ed8b1096af0fa426583ae96ab04e45974b4b89fe0bca5a1cad309c52bce5b48af28feb1fd427248f9954623e20bbc3ed02ed05d6586830715022d0a081c175020517be2f78b0e96871a4c2a145cd87ca14cc15685cc8bdf17442f74b418b3e2a8c44e4a65953a26dc51d49cb94ca299a482c9c707da2a74534422780ee2562112cb0d090a272a016c905005a0d02040c2250102089a59fc3d1020d2cf658a831118312cee3e9875d0de52cce471856c86cb005c008835f0a22))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3475a8bcb06a20d240968086869738ec3b185bb15021d9c5e581c114d224144ec84d7071a138c1c18e8b11863c7c1c588450d8a3a54408832d0db21a0c192844d0b523cdc58983471d520cf475040879572021a19eca4506c60d742d1893a816b212c4cd80b4867716242d589ae821f232437640dd8b76275a069c5bb13b1005656b8015015a14ac3e4401596222b5c3c38b0d09f2005454f8b090c32271c5748a3a802b2b5c3c38b11060208dc0568b0d002a084c0878a99058e034c06e833d06a21e3c21b410f821e3a8458884991d1a2b5c6da8cb513a61e1c69380f50f4e23ac5f88ab1046e02b400a82131aea35fc46186b908f61b0c10f871d175a3c7c5258f3f161a26b43e6833b15d214b42928a651d963c3c34389e916261bac34182ff089a16a40dd8f3686772b5c11b8972837712cc32983c3116900565888301046e02b427c8185030e1aec00a82610dae0cec0dd8ac4821f2c441808ad7046e02b45ec82130696016c08782c701ba034c1aa833c86972b5c11b80ad17b2084c52285a3021e0374069833d06aa0d2c3eb4bd995ae1e1c5868a8103160f5c5888187030a0d6c27c88b10c092f5e3668634939f2a042f9488f9e1e273a252cf0f09491c2e29c888e894b1c2c42985a9089a129417f4bd587a20d8c49d497d889a0bc44be488f90723a544474a1b8d06286a5e8c44d0649223e3638ea90d0e1c144474bbb8d860e2c34387cd111f1b644f4888e939f3c4c4e747958d861f3434387949437286c1924ba19e6e0bfc50dc5a90899273e787870b10a616a42268325094b12944a5c6eb0dce109c78f49259e261c2a47cce4f0b761af219acebf06691b9e4a586e68e17252c79447059d5e3b12363cead0d8d1a6e7568ec48adf15bc34d400b80161a6a34ac56f0d291a0e7af86828d0b3d7c342444d9ebe113227ec92509f9166e2618a1a801b00342cd44f38c221c1207bc0f70e150f9618084f28243048458a41a78da223e2032c0d300c9028e1f281a68143028c05042b191ba0ac20e8c48903a105ae2b1816a853b05e414e403b801a00ea3c4c7891359158e18f856280af015c58648b1953a29a23b1ca810ec5221623d86c48587124416148459c762e82337c99b108a22a20c1c8850ce619ba029c053030504461e8805b0221161604782c68a8b2a044e7437192b2023c069810a810f15141b88bcb0b0a22c4043446b9c76393c2dd846a9743390c5d04bb581120d9a1a2cbf906892e1e1dd836690ef142c43b41f99d4207e232dc3d5078e259a0fcc65b03f23ab25b8cea10d8e1b0c75684991d1604d25b3ca9f066d07e64eb81f90f191d2e2a283710e951fae665867b19910f3e3f583ce95f70e9457d82489127332c664813f0cf62f2a3a5c8930e952b5e57387e30c262ad24d6ce4f124226b227ec36909f92ad6370862491e3391472b88f0950f16ec55a484f909e2b5a3e2cda10f8a367a4d6c5bb071517662ec89ac8d132144344432f8f720cba3cac9e91ebe1e5244cc58b0e1d12c62588a068de70d3c74a44c99a8622620ceca870339065e0cb84c88d5b2b9c35640a58f72176c37940178602005c1f980a482ef0ab4294817687e329cc1f84239953a08e219ccbe30f1901de58883b700ee0ce23c4c9210f1104d67218b66825b04d4096819c91af235c35b4679979e12c2099c1330cf113b61f98b86820f041c12341218a160f9c2764107811204840834b67949e098a0c0c13f03012b161a48351020922961fa8ac48cf304b4321463391ea18ca33bc39308ed0d06588826b09f20d0213dc5cb04f50ce6588826b09f20ce2239c9c70dca11cc53143a39a76115c0c08b7085330c241d182988cdf19dc24a86790cdd1e261c588a50f1103ee2c280fa858709ac1614a45953a29125b0c457179e2dc44d481da89e7140c27984e695f323ac6bb882695bb390c5134a9b8b462b721b3c367170a0db250dc245056a29d2509c2371531143e1f6850e93b714b457c45a59c8a16924a0c8df09c522ce5728a9b14351f562c78bcd13521f620e8c1d111651f461098b61041d1c2624289408bb33a842ec46c193b207e4360468f863e2ed469444579a761a3a131c38b0f1207e62df8e56804f009c2958b148103024c012405580aa0b22013cb3d162a0fb4013831908ad009e5858b1107da0c642888b0f071e009c30f87d10faa122c38483d103f22d9c3588b0d0b46276a032c03700ca02020f4c26305510206040807a83cb07a40f2862889570ab42558a12974f0f4c1224b3d962a144459e4b71979e221c2b14b638a560fb423b4b5993260a9a5a3c1490d3e13e41494a4b822a2d623a7ca1f11ce2d1a18fc31f17de1d3c525832a95f3031c11b8208940f2c3c2f58ad88b5716ac75449ff89fe13a244ccbef113203d24ccc99912d9240e5e688990b1d08964ff8a070e690176112805d12052b7602d872c925b142c14180068edb17e43b642c780b60b1a28dc51b0f09220e41a888291c7266c471892c856318341584a8d961e175c5618a8c852b099c14a441d88422dc420e40f581ea2fbc3a78a4b10791a3e4e98d430e9e2ed4694883c85a71a3c1694ab18ade1e9c34a88eb15611e2673987888f1b39cc3c646c19ce61b024ebce710f191ae64eb86b8949f275c72e48e591ca1ae2513c8e51cb9228e6d58ba685770aec6c147f58576) (ReplayFast.packedGroup 6 0x289c72188c30ac62ebc5b040e78032007c415880f01ce0704092448b863e35d46bf4375936e2c9a030c52d163618942968b11066213e407183010732181454f8a630da234a43728f1f1e1e0f1c24c8ea11e7e2c3c4bf86b1037a287444f884d012a22341b3850706e60de41ba81db1d1a36d471d8ca1056e0c7c3d38695081e2be45f888e508f61b0c58785eb1b1614b458880cb0416018410e8d75096635fc4618e43026a1f3419686d90d060bfc22685a91e6e2c4c1a38ea91d2a200c2c48bcd06560ddc69d4331936e2c9a184c48b06ca26ca0dccf0f162212647468e3b19420adc3d38695081e2be45f888e508f61b0c3438d8b06562f3c4618e43026a293c3e689e9094a3c4c56388030662332c66489a9037219d4178812481c70c245c4860d0c22130c4c280e30df50c262968b11163a271c2fb8b110612189429684f910b61d945698b1d138e032c58786e5178a1ac421c820909b22fd21bbc52d046e276c3b483771619189658786e10fc62c0c4e289c3106e18923b1c2f117411d4643f8b108e3b28c45a74155937a26fc0aa82448e07180412246ed950222c2227c537147a113a1f7c25f07de2dfa227cc070a6d0e6e2278246860f3a540fc8ea9060d01ae244841b084201ac2288246860f3c7c78789e916261bac1cd83068bdb2a7454085ec8d8b211442746c18b0e1de2347c1d1048d0d1622983448d131d9c09244598c0e25943018508824b2c4474684991775048e7978f3108a6194c22c8123024916ae5888e8d093216aa1bbca8110f103d607a8d7f1942364c56c88a30f8a0dda327c4c70b0b08dc05e85848c3b25ec3e445e581621a521b1cccb1992163433e83628a4f184c4b242eb85d6149a284ca9f050e236c28445ab9e1e1e2472187cd1cae27a42528f13135e3aa474a85bb17c5131614384c30bee2c0c37286dd098a084a2cec4c30bed158654f843917121844306850989862fd208dc6d10235049e0288127167d10a63068508833b10a40ce8b20813f1d4404f4299818e0a62092c125163d14fe11e8a9a8a7334ec6508b0d1a520cac06f452780860b0a27bca830a7d13160648a328373332c66489a90cea06e221ac42f086a10821cdceb51d6e20cc341894912fa0c920c0c8d50ad9037e5e688870735037678786c30d0e38ec7278ad91c86211472b80dd0f2a037c0c081c0893f23c474a440395461b443e343f9954a1ac41fc43d7996a32843e6869b1d523a5447888930a7102fe1d280bf04910eae09f8538873732845e6880f0b1e1f54078858c871b393c54343778b1a163a066c5551969032e06580cd0e290dc658a83011491047e3588aa50b4220141fc4081812612cc1e189890102047c32941c98a6607221b1c67f09890d76569892886ab0adc347435192de097200ac01516290d2e3de88f686932a041bb4057961a1fb402b433d88061014381433b953a16841428805179102d646a80b4860f1b144d786871e261bac7918f391435005656b80150f0e2c32131c8470d9904b6570812c81bf3c3c3ca87cd038227a400c85bb111e2f345f1833a802b005406f8262816b2b4405a40df8a3e2d3418380df13710b8e53d8a4684c71e3c131852b0da2046a146c80b134a22ca131cb110af108fe2d08a34843f05ac56c42198a4213dc27441bb97f209642db418b9e7e16a20c3cf370ac1061627c85e4822f13e41f987be8223181c4b340878ac2021a06fc61d0b39021e3428bd080770eac464839a802b2b5c3c38b0d15020054298852b0da2272a00acad7010e02b411b80150426037c54c401595ae36d465a89d30f0e349c07a8087047e2ac43d388eb17e200ec71d88e5015a08dc6ba8d7f1186390c52786c1030a0a340888a4b161a00543298a81058e023c54c811707a2016c0c4818711a626d41af80010aa6062c78781bb010e2b5c0568237058e023c0c2818706be26d402d8bd509c506ee7508b71037609dc15482af074209b424f82e283773b2c3438f3f1a4e03d46ba8d7f1186274c3d388eb17e238ec7218a4f161a0e0c78f86d90d060c9422685a91e6e2c4c4f481bb04c63a2c2bc41bb8f9a207c5e5418b958626dc29387570d9a1a2201dcad70f0e2c3401d852b0da2046a01dcad7010e00ec0568237058e023c2638185830a25ca096c7ef1399046e54083d6821f13fc59140d389f20d6c42d408795ae08dc05680870a5614b429880150f0e2c3409682130fe62a740678a3b1386034c46e826f060e043c4a8811a81a72b5c3c38b0d002a021c298852b0a5a2a7451d89c301a504b656b8787161a1fb456b8787010e062c58685310a5a033c11b80ad002a04b4137810f12a2046a096cad70f0e021c2958b0d0a6214b454e8a3b1386034c00a411b8af60a445cb85a30235043e308896681a70a1c45e89b8810f2b5c11b897315ae08dc0568a4b196a1e1c69380f5057236d44e987a71aea209c5f888f91afe393c00a8b0d0312062c0c281871e7e0d7c54e855b1e1e1f841a58ad7015a08dc1078219043e1e1c58687e10312062c54e8185030e0d7c2ad8f0f1e7e292c65a8d2701ea0ae46da89d30f4e35d44138bf111f235fc72780150eca142c28385111e3e267c461892101a6021c05683c906e2043a043cecb067a3a840dd864f15022b845728a6909ae3a2c1c586c70d0e1b643418325089a16a479b8b1313d2)) (q (ReplayFast.packedGroup 6 0x1b745f88d93108e1d9c12289d901ba160c030408b810a2c4414387cf0a121674261881705090216042852d0622036c285808b0a5a036c0428027161e031c3b4823d0606177c2f18927016e0e8a045cb1109f218145bb40858a5a2c3c59e831101b62b4c2858a9d010a13e458e80cb0c0a0dc42398769155a08f41bb83030d622704371884713061b342e5814f0336050431f4085804e393c2dd8db51c762c3c59e85eb19420adc6c5856f081e1af429680db0a163c7c5698ea11e7e016c7878b111d1611ec0638769047a08dc69d835507b20c0c3d38af91a522fc4195876708d61b1c03488c31c8621140fc832d010a19542064085996a021443d85891aea037a042ce951d523c3c4a185ad111e2c4c19a86eb1d6a3adc419868312921d8a034cca106aa35d46bf405b8fce05fc1f6852b0d4615e43f98b110d7e175c4e488db04de1b3413a4055936608dc3b440339d421264159402780b62c3c019860f010a009c042852d1635009e29388db11ba0ad4013859c8067016c58785d700662c343f6842916620dd2019c08500b600cc02a88d500d214ac14388bd074501a65d184ac80ab11a40424033810a14446da805b161e38ec65082b7011605dc78781e90a5600cc0ad8459061100ce69d83550f4e1a54207821916123a2c08d8a9f08b234a465a832b04660d9404983d106e616f45f888e508f600cc064820703f626cc5168143098a019c2be86e30c7a0a4409385a3020d00ce042815f1e3e0f440498365046632d45848e8b03d214ac79f85210a4a016c1438ecb0a222c3c2eb8ca10592042c01280550066264c269831706be22f44c3824f1522011c2618143048a1a2c06b84bd00d20cc2019c3d101260cac2888ea11b6a38ec273848f00ce00cc6ba84f105ae269c16581db0246091c3b38e6303a212c41c583271c861c2a198c84d17fd057e1b2823315be24b44c9815f12f6015210cc2870a22271c26e898515c6035a0f4c5110eca0c5c18a8a2d130e1b4a0bbc08500b62c3c198852b02fe1b4c10c408b88d20216587819900b62c3c0428723161a07a429583ed132215e427f817703d214ac042805b161e1c8c5868a2d0eca141c56983ed13220a9c2a9865b02fe236c46e808b092e27243514497953e259c56988950a8d05de2e1886509b1022e27a848102fe14ac1f685d7055a12ac26c849716c6105455586b112fe2b54506889f0b46191c04a82f713e5021658781e90a560fb402d86110c1a022c46a8085161a03163f685d71322295c27f882910262602042c05b161e07a404588d50a5603243e4860d0c221da40bb896b047a0214587808b0a560fb40e9408588722a7c26186cd050a0212045c60d0c2214ac1f685d7132213fc29483ed0a56264427f857901921f2430686110bae05fc3b48aad047a15dc240860d0c2214ac1f68b59111224b452b808b018915de1df8a5703de20a4366828505be2862294cb0d0fda260434988b716a50efe2618a9f0bae236c4a088b70d9a0a1456985ef077d13660bf848104622d8a0f4cb0f0332016c0f4852d09b225943e7850889b3016c0f4852d050e184426186f113090e8e1dc82850b3907a602d83a309b20e8c51687650a162b4c02d8b0f0e462c342eb897f0d622a7c06387cf0a52093446e87610f5e10ec556877708e607a44c3452989861bc44c244d992ca1f3c284448b9726189a21dc5d714fa04e410286050335103654f86b109361cdc301851f051a2abc2618711130a289419b88db089e09244cc8a7d147a2baa1d1c60d0c22016c1d1860d0c22016c4af8a9f0986205c5fa43a3953e130c284881717e90dd658680e10b0e2a045d341d38bae142c053843a82ef14a40bb85cd0ed210e454f823d15a21ac444f85df0bc60a140e989c50a790dce650835507462f3c183cccb199226a433a87d884d31a1c114cea1060d086641a8ac30bae29e43ab8577050e28cc0aa86970ebe27dc517863483fb20d456185d71766154434b81fd140227da10acb0d0b0e21744e7405b80b614ac588830108c1038e1148215163d016e02d8b0d15021b444e540618b96103202dc0e300b61444588837509f23c3c0308ecb060218946da8f3f1c76328415b861916120864292811b07ea0fcc54f8d2908e60c7c3d38695081e101c1e8823311d226cc0dc89a7059106e65888bad1e3e0c047508db51d1a08cc48589b304260dcc10b84b3133e35d435e882708f6039e5f8868880b718946da8e3b161e17ac65082b71b1615bc20783751e1e018476580e31d423cfc7468b11175a3c7c2038cb500b618946da8b11161e328427c83010c0a046c694848b1186018431283751622038c5d684f9060218147878ecb09323a847468db51c762c3c2f58ca1056e362c2b7840f023634a418f87a715f22fc4472847b0d861a1c29285211e3e101c65a8f3f1c8604d43e689e9094a2c4c78986eb158e1a0c40182ff0b1211342d48f371e5e114c22a8d750b1d016e4318d29063e1e9c57c8bf111ca11ec02d8ca116222eb44318d29063e13dc2fb86b1153e3c7c27c8ecb06023cfc4bd80c3017a1b5c4da8ad3066e28940f08269130a2edc0a881b906061c9469d405b81ce3c3c58884990d861a1c1e88bad1e3e36d402d823709aa284c47987691aea08742928d7f0246230c72185ab149e16fc09240e79a760cac0dc880f01ce) (q (ReplayFast.packedGroup 6 0x161c3f68a810da203da0dccae10935068675084990f9905de09f858d0cea094c38e8b8f07760d72013c027162905be51b836282db175c31d4165996a00641d540cb9942032a040c2330101058e51b8a8482bf162c0ff40cb81960c1c2584155819229aa0a1c237151101a62e886670f05009e0138ae700d104963588aa50e71048e4ab86fe82372a7457d410b962216c42454103953e1fda070c16912310316285808f15e501a603480270a620fb42bc806901c22c3c58685870fda01841f680270a622c442eb87231662256c06240e78606036a070c06907da009c298857901ce2c3c034817f004e14c43518b1113921fcc07040e78d622c3c034817f004e14c43518b111392175c52c8a5d14aa0fb43f9899109fe039c013853100d20fb44c884ff161e05fc3518b1113922b9457087f312b6295c414811a81cf1c6c53e80e715a6250452b8825165d039e58885d7130207ac5128b2903461d7c3668249116e20a40b240e1961e2c440138ae515c20fb4298850b16b2295c1c78829023501a65878069161a03843f68587150215c403087cf08ea1ad2034c069161e25dc08580270a62039c5878069004e14c408180270a620f9c1c0410b953a212c56887cf0872151a073c4f90602216a034c06906023a2c6da8e3b19420adc0138531062a0c5c4c386a31aea179420780b1161e2e144c98b110a9627240918355104e2fc4472847b1afe1fcc0738f0f098232d41888ecb15ca2b8479f85eb02360e3c1f383f50f1e2c046c588c30a72042a08dcb110bae07bc08d41238d461fcc58885d7046e015454483f5027229f41c786cd165d01a654e802715ca2b842988b0f0eca2b4c285851102461f3c358806909f215e408b860507ea26cc5928769108e08f436687af03361fdc3dd87b50b06294c2544069961e009c29887650a2236d409180691186328415b83550f4e16f45f88e3b0b7617ac6c5856f081e23947218a4f13b22dc42858f1f0a0e2b4c7508f3f16223a2c07381351e1e049458885d70d621f3c54e853112ba2584063897f0a961da4366843b0f5e1c5c55687770dca0b7c0b141259d961a1c11488030b1204945728ae10fe6087410b8d7502861f3c4ad86070c1a152c65a84c304ba14e20a1c72314fa14e40c18cb50f2a19ac0dd41258d461b9449c8cb5024a1f3c54e80c912b618343b4854b098608f436687f6824b1c8c6ba8538824736d471d8b0f004e14c43b285110bd6328415b8d8b0ade103c2858f1f0a0e2b945708ea11e7e05cc115823713b61a8c3b4898d15123b2c3f9821d018635d40c289b501622c4474580e7132223ac2eb872314fa2ce478784ff17e22604694818311ca052418f847b1afe230c09a879517f2073c24481aa814f0ff4053411b9622175c36686f70c6e068450c87b507e22cda085c5891c8604d45b88839149e09a2083c6070d621cdc32c8aaf13561cba081cb1111aa25dc1f385d70a16016c0e98a57071e25a44148b230192184412289150ed21aac4fa40e7961e009c5888ae515c229e44f888830d7e1c042be895b02aa07f2065c4b10bf60f84694821e81172a94798849513f6124a043c209047a0fe2013cb0f004e184c3f18ab4810b35d44134027804e2c3c04383ed0a5615e40428b10810f009c5868587161e1fb403085ec810b2c343f6858700c2175c5988374804f02142958027010e0214295802702fe0fb45878b171622175c5c1897f0d622b4402d889e810f266c4b588d51326128a02dc991123e245c5df4027810a05fc01383ed0a562c3c02d8f0f1b6a16ec7278e3b19420adc7508579132235d45888e8b09fe13d405885e50bae103c35e847b1546022c78f8087161e02140bf83ed0a562a8c04585791622264427f8b3d06221d0c56986b112fe227c23786a30fe62724065876102a2053c21d40cb8d622c441df84c3102e206406e40879d96101c14381e9196a362c47586a30bd62fc43f9821713921d9c23589810d8e1a1c04385d70a561a8c3f9898107da08dc30e8a8911b625040b781390d9a2b4c19b8a18810f0d540658d7f0b12230c43d8e43108a3a5c2d685d903f23aa4489846d0dd6021c11d85071282090206ec285012d021e78f85d91e26214c79180871e660d1428240cb994207c429c8ccb19921a6436d408b87da14ac2bc8b110bae264427f82a70702022c46f828715b622f41208a5703de2ab411e8829048a1aac4c086cd02da215c50c408b87da14ac2bc8b11054e0e0446f861c810b009c042808b030215b4599899b16222bf4470891d12362eb454e8a45098608e40818a1c8117009c0428407196a3b2c79f8b0f00b63c3c6da85bb1c9e38ec65082b71d42022c2928521019612645d68f1f153a0f64694831f0f4e1a5420786bd016e3a34073847b04662c241f983f508e626cc0dc80dd0425039e7468e4f0b7638ec15b831f0f4e1a5420786bd1e1e2be45f8876713b21b0c343812508d63cbc22987cd08aa27a42b184a511861b1205bc7cf050e02da06ec3c31aea085c41384b301cd032e0428b11050e1f3c05bc59d09861bc4142408b9d42009c0428407196a3b2c79f8b0f00b636d42dd8e4f1c76328415b81e91b1617ac2b7840f0d7a022c27c83010af212641cc84e906e2271c1f983f51e3e1b9455b89b3155a2a043b48d751a5208dc058831f1a7623ac6bf87cf164a) (ReplayFast.packedGroup 6 0x13fc4c889c707ce0fd41f98f1f16ee015475083e080371ac45888b0d0bae006c750824115a22d24084401b9622175c09081ef0c4e092c7878ca1056e34a418f87a70d2a0c6c57c8db517e20d6c6c584410bd63b2c586813d196a3a2c6ba80f5135a0e34343824301921da411b801b1a9a353c3d187530e9a06e42fc424384963c3c0908ecb1d16328415b8d29063e1e9c34a831b15f236d45f8835b027a32d458885d703de362c6ba80f5135a0e3434386fd0c4e2c3401384410bd625944b48ae1132e090c00d81730d4621d455d43fd8b3e1b321fdc9e90b1210fc0f28baa87c334a46508d3b06563c3c7458b111aea032c29c89ad0b120e340f286871d521a6c4f4843f162626bc4a58eb51d6e20cc1d18949064a0f5e17883e0803732d469480f51c9e3a2c5888ca11a7614e41eb85cf13d2079421f8ea9159e26bc2d68eb505da252409f87eb00362db2182cb15018626d41fd8383130e307421783ea849726dc54f8309162210f446e828514d21ac446f86c90b2e09bc1258307129e2c342cf83a7131a1ca458a83fd060910f6588812106121b242cb8ac3161a175c28c89690dfa07bc1608769063b175c3648597081a1e1456189b7056a2ab437284bf074e278c2cf8bd6858311044cb86b1153e2d4405e8ac3136e0b0415a84bf130e1fa41fd844a86372c4458a8b0d0bae009c11984ad02aa263406185110eca26d44c9831514ae261c3518875157509e65888ac3095a090404980c3046605542eb851912d207bc1ea8997158626dc4c682c1056a05e425f87e900da112a121ca97128a1e8a090cb15161a2c4409080c70a5a237446d895d050a0b541d3876883cb393c24f400f962a11a456886b1018e14b454f836d0ed2227c11b85e303ca2c54296836d158613fc56886b1153e009c5bb886108a60f9c42d8449087a0c7418d8279053a090c4c3826d0496003c46b8556887f3c3c23741e593862dcc2614121962a14b4188843f09fe181458a852d062210fc27f8121161a11a43588a9f1622175c0de81e5143a211c21889610c1a260a220c9a10da910fe58a8b0d08d214b458885d703de0cec4e289c30b2e10c635880c7153e0db43b481bd046e10343c287af0ec22dcc366440d85be103409c433b9622175c2898b15161a11a435880c70a5a2a7c1b68769046e0cec4b0843f0ec210c45b986cc887f2c442eb81ef0d62031c40d843f0dca2ab4601443f85be092438b81bc86772c442eb81ef0a262c5457f86e5155a30144c1833a88632c5419dc1c3164a036a09ec13d162905b65d8872c827b2a7c58886b1027a1b443f680cf0c0e147c146812d14fa05b410384c304de091453486010dea14dc227861a83db1d84220413d962204f446d85a1039b2c3401384910a3e0a1430388050d622a7c3968739039a05cc19d866d0cd610c40f68a6888630a342eb8203172607fc2c584f30a821b343e98464867729f431e87f3113107b627984c2827b2c4422a813d087e10c44c7833b03da152c14241ed961a181c5888b790622263c57085a1051a10fc40286b1153e175c38381250d4e1d140db84750cda21a45c986fd0c4e07b422f894710ed11d653e87f313a10cee57085a1051a181c4028a9f1622175c44e828506761a9c3a281ed157a2d5a22cc691155107b64a685c1048907ae55781bc827b2c4421f8a9f0bae1684299813d0492210457681ed03d504f62d08607100a1ac454f813d08b22d7c576446f924a252c1d18325084f11341d5818b084e3c7c3e0445588aa14c429686071659116633485950c7a04ec39c44558a221154303876513262de222ac3110a223062229c3e7071d10ee6058244881b1b9455643f984de20521fbc5bb06710f962dd8374866b2afc19a438b87160f921f8c46d0dd60e8c17f844d09c20eaa1f2c6d90f9a0e8c4f4832516260f861d5844c8787115c4e984c883173ce40c543bf9e6e1a121d5cf3703150e8e79f868287332764363438d88f61b1a1bbc9d90d850d3e1a7878c86eb2f8c74b42ed85da0e320cec19d16190dce2618702830b061458a40d381a62c521b8c76b0b35028629280a0866b2b8419a41fb8a5607ea0aac61302a90db63ff897e853314b414c4363890213da0f8c90303e10036009800c80132b94004412d94fe04b21aec3e516290d6e19988f8868b0b4c47c423b805e12444528242814308ec0504337818e0cda004caa100110cde4648a8e866b29dc272433184d613e424888a5005e0d6a197c21717e50a462ba85910521031658888d50a16131c1af80c509ce24dc5df41fb87ee07ea184cb111586236c416430795460a145f642d7925a00bc26340cb9aea3284694831f1afe2c340658b0e85872c442a8875112010b0654486a30fe60ad658785d7130229f409c88fe82971fb42b58599029604e4349866f0b2d0ace0bf870884eb2c4458785d7080616e2134c46902aa2592120c0c701922d12115c5310a5a0602114cb0d162229ec5618228805b00b416141f98fda07e2114cb110bae0b045c08396843f234405142198b2e081e2bd872083fb1cf43a0876c813f0cbc04f824883f70a6c30a40538186014a0fcc73f0b0225e2030c7ed0b0e01820f9c26d0c15072640781c880d3177403441eb83e618a20f4c30114062a9c044836d109a2c920e9c6b1159a201c0cd41bb8e9616dc3fd873481ef)))) (q (q (ReplayFast.packedGroup 6 0xa5a03dcb15018602f44da899109fe07bc4c080e10c4d019e58a8b1880b72c442eb8ac30a3207bc4fe82b4809b024c1638871059100de21c884915a22a7c2eb802708fa23f4514826d089200dc357404b819e25dc46a8b150fda1b4454f85d7004e02d44b7814b06e626e4261824908721adc23e869904da00dc4c040039622000c3688a9f019e013446e804a809b013400187ed08522c42026c003162225bc2a589b880970554103826e80932c442eb88dd0c4e07bc3f685d70ec2012434c87b70f15012630683df0f3900de27f845307ce00a621684228037177c0048b1111aa2a7c3148931125e244448786e30dba130c5784003961a009c2488b11027a2c5400d802f153e175c1e8800311aa00a4298852d006e2c4446a8b150d622b444fa8927137500de01b8b1111aa175c1fa8145137624340898b22806f131c026824d0b0a02f404781050b4600dc46a890d137500de5918ac10d62002421c8285141a012c53387330ff62654101810a80532c4446a8b150bae01243b4898d0192031c4da896913222434087400380522c4400188dd162a009c00d8b0d027a00bc06e853111b60a141e88037153e000c58888dd11b60a140aa824f0b8209ba01bc4c7017a023c08285a3006e13cc261404d87ce0312024cb150d622b444fa805b1256271c1f388aa806f0a1457f40318a6212440a38a63048e271c13982670b6a01f41b340299622000c46e88db162a037429886b1153e08f411b82d51419000e58a802700362c3409e802f0396037429883d116222a7c2eb81610192183430884c3000613fc01b813d161a2c5400d81cb000613fc0938b11157a2b040b086110c1a130c013802f01ba1484292853107a212442eb822d040207d401886110c1a130c58680270922093c1fa829d028a22942cb841d009a00a40d7826d04ce0264317824706fe21345da4031898e023c02488470061012611b8233047a184430684c301921ac454f80270b2e0a143668aa913160b7c54d87350efa01240e9810d0406159201bc0370c2218342618b15161a009c248824f114a165c1368650806f0d7c263808f0c12030401280370096298c372832f00f601fc0988031109a070c1b38629010609f433d812e8097184430684c3153e2fd2018c0d71621000e0b086110c1a130c0648b15004e006c586813d005e072c06e85210a4a14c41e88b11153e175c31386fd10ca000c0338b0d1622219410280030dfa175c31386110c1a130c06485210a4a1ac4013802f07a2124454f822d006207d410085210a4a2c340138491049e0a740a288a50b2e012c20c8029035e133c26981c303aa288c1b58089173900c61af84c7011e182412181c3164a288c1b5803112920e245fb8c0105ce13340e881d480cf019c12788290b2d019e1af84c7011e18240608105004a00dc17281c314c62c94372800706d6019c19782cb05c10b96308860d09860a1457f42e18d1e2fda084cea90211090e119823d1622175c0f786110c1a130c3588597050a1b3422c82df10360922102c02709220b5c1f5842f0539058658a80dd0a5a14c44b24127804e124416b829d028a10d206ecb1101ba006c58a88df0eca142c56988dd11b60a145868027005e2a7c09383a7131a131c127895482ab256c30882e481f3025c3fb81590d9a03e43204127912e167c2a340dd803604f40e58b11162a2c34013802f153e175c093815501ba13fc4c889c707ea0fcc4da805506be26cc126898d0eca08f45698b2506060584308819483370a143668102832b211c44b855682c31ac454f823d081a066c3b8863f02b2025c423828481bb2c442eb813d162a006c3138b0d0396055454f81270d62009c0178195019218343088769098608f411b80dd1622093c2a5859681bb0d7c3b28ad3164a058442380dc832b2a7c586801b03962c442eb8b150c4e21940f78155004e12440ca8ad3170a081458885d7027a006c0f78a9f161a072c093843113860cea102c96912ca226c44a8b25138e296c14b83a70ed226344d98987028a1a8c56a84190fe605a447389ee832b1ac45868027092200bc58a80db0eca25a418a831706be226c44a89b5130e08ec14e8145083e1a8c56a87f3157605a44c08139040a162c124874f0f3207fc0d9819482ab009c2488b110a16114c16b83e710ca0a740a2842f083d049e1e8802709222c4458a85d7046614440498155048605e45f483f5028a1a8c4c88a57071e2b543f9826d0c4e07bc09381690272081420f824904fa1e7c5cc884d06cd072e1848b11136e2c540e585310a5a04820e5c30916222a7c0e588dd050a0b82160ca2b1669092e3b289d51735072e58885d70a320c243648597039625a456181ef0dfa2c34160831d0ed1090e1b28b0083972c4456189b706750486143898480372c545888121003614c405b4109935e03d6492894b0746109c17f401b8496328415b8d29063e1e9c34a831b15f236d45f8835b1b1617ac0908ecb162a04f465a8b110bae006c46f88d50eca3a8428585070a063c7c586802709223c3c58a8ca11a520c7c7458db51aea0f843bf823702e62b643b4898d0d462a244d680c3043a2aec1c689b50b161a1c4c884ff03fe072c0e783270f9a163c1fd401b961a092c65082b71a520c7c3d3869506362be46da8bf106b6362c2f581211d962c5409e8cb50036) (q (ReplayFast.packedGroup 6 0x124413583d10602013c00e86b1153a2eb418089b7004a2ba455b89d51122279c4268ad3000e1b5a012c9b70d6213e4180818509d2092c126810716490076452823b0c9e26cc126808f00ea010c5748525003a271c4e185af050a0b5401883a700490076013830100ea2564047824d07a20ed457f89850dca211c1978b25003a0dac4118bd306520ba416682d905d61a3a021c6b1153a009c27c8301010a1814274823d164a225c5ad403d80062eb427c8b0d004e12441358a9d076a0c046508d29063e013c65a85eb1b6a1ac42208d75007a2b64065816b0efe0cac6658cc9027e362c69d867d0cfe04a406080930a222c24241817302b60fcc5748525136627ac55b84d50e4e112c27e80ed038a0eec22880bc807b000c5d68f1f09f22c34013849104d6393c1da830119420adc694831f0f4e013c65a84991d4217ac6da8d75104e0d145f8892101ea01fc78788a501323b2c3438043199633244d487eb027e04ac33a8129092a1b641d180c9089a0eac58989e9034226b40798e8d0b1202dc57484831b1614e411b898d007a271c221809100be0e6c460403d961a05cc3e781b90bae332c6648129025619fc33e87eb08822eb40138491153a0ed418086f10d9a00f456985070a0623045b381c704b21e145c98464807b2c340b982370bae3324665867f0cfa04fc5d6802709221b5c01e80c30ee6071408e892902de2242021c0030bd6013c65a8b0d1aea36d465082b71a520c7c3d3882717e2009c135849109f201fc45282fb0086393c49083011b6a32844d680f31d1a16240f88d8b167a019c57480b6808706847878ea109320d14727892101ea1ac45d68f1f0d0e27a4589808b129609442e883a3019211341d5818b1e5e3cc432987c108ba116c4d78ea9008632d46948ca105f636d42c4816503e234ec0408d8a80870794746804315d214b405b4043961a009c02180191a52328417d8d7509f2124418084831b16037c2c48bbd07ca0bb469d81730d02185c0ff84051695022e5d68f1f1626252c1d180c9089a0eac7978f3105e2290c04586ff07aa07a204cc6b100062eb427c8a9d0602009c2968b3d018e2a3c19b829f049a0c4c4c681bd0c0a0db402a828113ea27044238983050a28344b080f880ff000c5d68a9d060226dc075807f199633243f5817680ff000c03f86b1175a0c04013852d018e2a3c15280dd049a06f439481070b4d01fe7658db519420adc694831f0f4e35d44138bf10602013c65a85eb05f601fc0d08e4f124232844d680f31d1a162404c81f080ff013c65a8d2919420bec4db84e11d42000c24c831f056e1e9c6da8d75104e0d147278bf1124203d45d68f1f09f22a742f589e9069a1b641d180c9089a0eac23689af1d5201fc2e887b9014e12dc4fe86c90f9e25545be40a79d1a07942c481f11b1608cc584848307ea0fcc57489b3156e11cc10989e513c22d9203fc04f196a34a465082fb000635d427c85eb1b6a042436489b7096e27f40538ae9141201fa053c5d7096e27f422086b100062eb418080a715c20384569876482133a340f2858903e2362c2418ae90fcd041e5af80408133362c59e806715d2026207ac5bb06ed03ce7278bbd07ed03864db8a9d12e212bc500899711761dd2053c6c9096e165c56185d70d6226dc54e8003004e2bfc09083070dca031c547824d0ec2157c15280a7041210344674085962a0c04017898d0309013e0018b15060213e40428ae90c0a000c02787ed01c2268c5d68a9d0d6220142d08a0b108203cc454408580062c5401380850532101a042c085009d03ce0fb889081c3181c38c4085953a1ac440286d110b214cc11f404f8006009c58680f515d22c5418080e1046e2634027802f0309013e4d18a9d1b6a03d4574800319420adc694831f0f4e2c540428bf109f2120c55885eb1b162c340708d750efe2b6435c817313b63b2c5d68f1f15c20a3430384991d421ac4402804f1142302c29985a11e1e07347468a39135a1a1c0d089e91626252c1d180c9089a0eac325849501e61fe2070cb1515d213e42418301175a2a7c358880501c21d94569830316ce041c51240f5962a2c3407a817313b6101a07ac003004e2a740c689390d6220142d0872f01ea0a6420340f5961a1b9437185a10a66268c54e802709220a3430388591142302c21d8749045e053436685cb00de03cc3c2803d0fe218ca037c805060209342f083030dad013e4d18a9d00062c5418089b7051a181c35885331142013c38980f50d5222fc467404f953a228416285a10a66201435889a3136e0a34303816d024a29c40a688cf16ba094c5698acb125221a41dd8665009e025403741058ec209ea07aca9d0b4203ce4028c0d0aba1d842f087b3182a1992041c1a11772020a070c4f90602181206ec52d0e29035e3e686d913d2035a037c027134616841c3862309fa21341bc83bb1592152402180f300dd020678f8093004e2c341da851106022a740b980c10eca12445848ae90a4a0fcc55b89b3065e020436c83a3019211341d58b131e1e27542048a230c2e0eec1b440d796260e8c1d5844d01930c9457482fe818b0c2c08b40339e1e12647508033021103064e38b08817b067c20c408393d23aa41a68082813326dc25b8120810726bc1f880828113169437940839e1e03d203fcae90a5a28ca03ec3f3062a) (ReplayFast.packedGroup 6 0x25dc425802704d6000c23f84c31452001c4ee86c916d1007600780031615006e3648a9f00020024358801b136e25dc568843913ce210c2cb853b050a28ac280829112e21e142e885df0f5217fc3fd841280371fc419a400f962a003c5888001000614ac12081bf0f91003e001852b16222c3c000800f161a1fb436888d5003a08a44bb80cf006d003e588800f004e000c14d8a9f0a562c3c2eb800102fe07ec012800f004e000c588829b0a562c3c2eb800111aa006c0008b11018e000c295802705360f3446a817f0bae0f2c25682ab0352087430985fd07da1364275847904da0b9c1cf80e305ee1a34314401b95a21ac44bb84d904da21945608abd06da006c44f402591aa2b4421c819912ee00241428025161e000421c89fd0079009626c802504da2194314846301362b0455e892f1262243c11e8a890ed2017c483800307da05fc01384850a562a4c60e89b304221acc02387f3084204e43a7403d80022c4402f899d11aa26542eb8ac3136e146401e89b11266242409c82c1124500f654f8b110bae00f4000400f9622000446a800f161a1b4458787ed1622000c29580010452012a007cb11000209044258a9f000614ac0bf80491622000446a802700060a8c0bf852b16222c3c00081bf07da2dfc00788648093060452281bf14c229742cc85b315a21ac405a8a2903ee09240db8735047a0822012c00307de009a000c0011629008653d8a9f0f7e102a000c001161e2b5c001852b07da00843e48579000606242958143161e1fb458885d7027229f4067807500f50086001852b004a2e142308003161e000456b852b0312009c58684851622175c11b8053131a01241508393004205140a186a31576162c0d981aa80932c34001852b046e263401380530bae0fb4242818916c62dfc12f802102861a8c4c881b1157613fc0af4025961e00045868003004e121456b81890a56009415081430a1e2c442eb87c90d46015460e8abb028a162c0d981aa804b000c587800107da10dc0018027161a12140c4852b07da2c442eb8b11071e2c4404084768003000c295805b00ce016c00180250a1e2c4458785d707da0e3c4a081ef0fda2604013847f10ca052420c869300921bf431386b1154a25bc12284e30002077c423831711a22dfc1c980b3085e281450e8acd0da205d413a81fd0f32089203ac8db043209ba033cb8500060fb403384ff13d9019e4b78aa5170a1ac40018461161e1fb458880490bae2604349826f048a1bf40ef88471429009602d800300ce01fc25a89c707fe10042858ad3161e1fb40018aa500ea05c4126860d0b9604143c289b311a20094099808680ff019c4db805b161e142c56987ed0d3e26042e886b10da22a7c53d81f912e101d64b785a70df2211c12e4067961e016c5468b1106021a7c3f689ff130217442e58003154a25bc37c82a706a2211c2018b8e80b72c3c0cc8067170a000c295846100062c3c2958b0d02fe0fb4013805b053611e403386a3043a085c46085070fe60f442428b630a22142c5c2850315a62c442eb823113da09b427f809b0aa2236c46e8bf7050a0af4465812b14fa184454486cd098608f40814067800614ac03383010939019e00183ed00b62c3c2958b0d1622250403340258ffe1f8c55286b1067e12ec423884102f61e142e5859902820092031c25503c9016e02d80030a56000c180846080b72c3c0cc807f0a162b4c586800302fe01d455286b1161e14ac02d860d0c222a24261823d142a211c0cd405b80062c3c2958b1100ea01fc02d83ed132213fc586817f0d4608743f98f0f0a163c7c5c285070a0611047508ca1056e35d40588355104e17942f58d8b0efe0c8419988f91d1636d456c89ad071a175c5528d3b1a520cac0138485157629f409c858b03fe073c3e6832d0106294452e8a5f09ca15540c18cb50db2037c2c481e51d520d1c58983bf064a11340c38f330f8226bc76582a30cbe031c15980630411020e5878b110bae142c5698aa50d6228545b38847143215f4366408192822f1a03fc05b00060fb45888b0f161a05fc2eb852b004e1214351876501b60e3c4a087f3062e2f1c43289810cee0524127829d083e10bc03f854b0b2d01fe5888b0f0bae189c0f78441154a000c516896914fa04e45708a5d14c2265c0b48b2f0dbe09243cc8bc280b72c3c18486c90b2e2c4456189b708822c34001817f0bae2a94358852b004e121435187f3157629f44c08139066a016c2c5850111ea1a745ac826f01fa279c467859f0e622b2c3388673165501d60018b0f0a562c340cc8233095a2634061851d171a000c587852b0466263425680c30a3a05fc35187f30da62bd42208511154a1ac401384851622175c53e8319071e07bc313813902ce09e4134886502d21e6c3cf830514ba29845cf4067800614ac013829b07da13641c7886480c30f0c3fa4025804a1cba001c003161d017e46a8968809f1264750883f0f12020a021c679140d000e0cc8002806f130c01b8244807b26dc5888ac307520e5a012c13b0c85001e3588a9f15a22ddc3d888608007001c58a8003060225dc01384f9004a271c4e289c30986165c01882990f7e2e22018c99b152900960018007175a2dda00ec611040d001e003896f003a0184261401d800e1b443764007962a2c3401e8a9d004e00bc00184f900fa))) (q (ReplayFast.packedGroup 6 0x2a7c27c8a0d050a168c4e5810d12a62a0c08a880d07ba01ac50f8147109a2e1a011cd3b196a20f42f58d8b0016103c030845715f22fc447286b109323a8476587170046057445c87d905e22e9456c8add06ee1a1c36c83a305fe11341d58b1313d2068409a80b71d1900e600a8bad0d622a7c58a8301015a003c4028041161a086c0378aa7086e11cc1fa83f304261aec07f803906d61c3c1bd811100d2145c330872e80df20143588a9f15a60c0c2f086550cb2197450681e112c5019e58a83010a56118202bca79015a003c58a8a9f136e1f2c205852b161a1722020cb1509f20c0454f86d115021e3c53389ec804701e41a588ee8037008c4f9400f801e29e400d8b0d00ae1b940bf804080af2b9c00d8051015a2c3410d820a803703dc00786c90036015c58a830115161ad43c784f913d9015e4db800e80372a2c5888ac3106a285a007c0510036003c5738b150a221d9418b831501ee2c344c380ad05f101462988b1480972dbc1a7401b801e006c5748ae715c22b9458a85110eca264c18b8301062a02b438f8b55161a15143c780f10baa0e3c31381fd00ad00764148384801f012c00d800f168a02b400a801d0d4a2b9c5708ad1077200d4586821b00fe25dc3e7859709861b343488a74801f3a8400e8015101e012c71d8d3b0bd6362c0058ae71b6a103c5728ae115d2006c7878ecb00de35d400a8d3b003a203c0258ae900a234a414587a1161a2eb478f84991d4203bc0748495154616ec71d85eb1b16002c5738db5081e3c3c76582bb11d62fc4472877f15b22b741bb86870db20e8c192844d07562c4c4f487cd067220fc2d28e4f0b12019c5e686e5107a003c65a406f9d1600d4694828b1aea1e8415d8af90efe2fc456c88e5026a0e34343806f015a1c7a037c5eb1a76203c14587a10efe2b6475086a5154638ec765806f179a16240448ea90d3627a421f89af0e9606ec53988af146e18b201ac6a515461b4458380cf150a15a401b89c3147a28dc4fc859f099626e4366803480a32c543c78578806b09bc4b4814f04e1007600d8035015a266c46a8aa3016a212c2a2852f161a0924417801d091900d600a8aa315d2006c3588083043600d437286e314a6296c37880ad050a1b3410680a5011500d6041805100962b9c6da8d8b0036005469d8939196a115c0308af917e235d45708ae515461ac40428e3b1a7617ac0058ae71b6a103c4728939196a115c7458ea10b762c545748f0f1d961dfc56c8add026a0e6434380350d622a8c5728ae1160e00dc2a289c30baa1b044b787ed115e22b4366811c806b34a441e87cd13d210fc4d78ea91772022441f85891c9e2f341e88d4d1a9e006441588090e9a1d4c0ee81c10bae1b9c1d18325089a0eac5898f1f07ce0a0c28580a1006a09442fc81db088e021c46f8801127a0df457b408b874a159c43e85990be9021e31481f30c4d00d63d187d9105e2f9c01a89930fb502163a5825709b5020e00a86b100962a8c5728ae100362c343688a81160e033c01b89c3008d01460258ae71b6a2b945708ae900363b2c04180850da2296c69486f11aea0a1428f8050810b006c0258ae915ce2b845728083002a36d47658939010a2c543c78578810b34a46ba8051802a34ec65a883d08ae088c58a83010bd6362c71d877f15b2014441f85a51c9e16241e88bcd1a9a353c00c801f101207741dd808504a2076c139864d0a0e140c46083b1010d021659b80850fb1014678784991d4216ec71d80151a7617ac6c5800b081e32d4030845715f22fc4472877f15b22b741bb8687107a02b45d686b11e3e2c5418084f9067206844f4843f162626bc4a58ea907460dd4192844d07563cbc7988a4108ba116c5db8391179a162443d818307a2022c07287b90382014424389f30ba6025449a408b966e0214178408785de0f8a042ca4d03d1020e00a86b115462c343688a81160e033c01b89c3008d02064a9853f11dd01fe372851480f736d456c8d750efd014e3588a81019e014a03acad10d62177c4fa8768803b2b443588b1515ce2ba4180801d02fa0082037c6a51a7620f465a88d900b6198c30384591721019e58a8301175a00542bc89c707ea0fcc01f823d10622b4c3b2405f9e1e22e424a838a80b7147c46c84c2809714d4573804b02fe086c3514055819a115a029c055105e222c137805280ab092409b877a80a71d543ed404b94ba2b945708a5514c2296400d8015161a1ac437880cf006e011a024c1630375011e586896f0d9a2c342eb821500ae161c3f683d30b2e2e5c3a082d0807b03ec58640378ff610ca014cd3b08ae1e840e48cb4804f09c41ca4025818a2d5200dcb11162a006c012817d02f21aec062402595ce2ba405682f8804302b458a8769030a0a244fa401d95ce2ba417c401b95d22c4458a8b0d0f1e15e2007cb0d04362c5400a8301100a1ac454f84f915d21d1c3718a5b001e210442381950d9a01bc0f68039013e1c3a007cb15164a13a2003cea109322eaa001c86d0941000600180010a562c52000cb150006009c000800f09f22c3c00e89770042006c21c8293050a0524012800f004e000c5878007003a008400d833108c1009658687ed078900860018027001e001c1f6826b09f211fc0fd89750146087c5868191031e0c3426b84ef004200a2003c001161e003c56880310002) (q (ReplayFast.packedGroup 6 0x3c0148b0d0036004c0188a450b66166456886b1154600244bb85d703022d142618ae10c6218ac430851b03ee217c0d1854f0021006e58a8b0d04362314056800f09220c8c022801508722a7c3588ad100ea01fc00c802f07a201f41af84c7010200fc3b2823d13ea0b7c1b083530e6a2a6c495874f0a2e02a414a81a5022a2dea00ccad1087200c45228b771096130c36685990bc6009c471400d801a014400180b71621003600a8cb508ae34ec0078b15005235d46da8323161a003416b85eb043623146c5807b000634a441e80ad008a2c4400c8589179a203c415801b11ba1d84158860d0bb625a43ec811b07aa00e200dcb0d162a1f3c58885d71056203c551850b07ce124426186f1048a0a145548a69029221bc43987ab088a00441af81db05861ba200ccf0f1d963a847458cb508ae34ec0308827161a2c5416b834517e226b41c6868709222c440f28ea90e0a27a421f89af10662dac0dc87cf0032093446e87610562183404a896907aa01b43d5817d028e00ac00d8b6c803311043588aa309861bc4122828508b20212006c003001a014400f400d802a1ac40018a9f1a7600a46948cb5107a018422b80ad001e0c8c586821b0bd636d458a88c50572362c475807b17e21ae46ba8019005e0f4403e84c7007e1c7c047800d047a2a6c06a810c803f02dc58840199d423c3c7458b111d9626b41c686870082018c78f8ea11e1e3b2c00c801f105607045b680d680833c7c7878ecb1d521c144f4804b087d004e58a83e700fa00bc02080130705012e58989af0dd63ad475b8833074625241eb80c88053000c01480510da22a8c5318b11019e270c0274041815a0bd2014c003002a00a43688b11162a1ac449c804116222a8c09680cf08062a045838035138625bc2c389550b2e130c36685c5017d010600a8aa308060f4405686d1046614440498b95009a1f8455c8ab315360b6c39d82350f261e9426f8a810c9224d437780be80532c4458a804b005208ac4cd8b15015a005455184030da22c4446280410a1a114c3b2835706b22acc11a886b10a208843b74041933600240968b7708722a543c889c70a2226e4366851b071e09fa014c00300521b44551805114c62c4406789c3009d00a602580ad002a1b4402a8aa30bf636d469d84ad1a4e35d402080290085010600a80031b6a012c6ba8b150a221d944c98b110082114c2a5896f0d9a09d2020cea11d161b4402a8d3b0fea209c1a28bf11c9e1e241c689211546100c588812d1d963c7c2ad86b1019e110478780410d0e25bc07b8b070a96130c02f85970b8d015655180548097000c00a8aa3019e100c588812d12de09bc54080350b0e152c025404f92de165c519404b807a02aa024c5a30b4204644f9404180920212014c0cd1079000e014800f161a12140bf804503b2086c02e8003162a0fb45888b1509f209ac1da83b7060210dc3cb83410a0e23ea014c00315021b4458a800f16222d1c2a18b1502fe086c29586a28007000c01488dd11b6256c58a80ad008215cc52e825c805300540568b150006297452a854b0052100c067858701ee0d4401ec5970b8e02fa014c52b161a1722001c00f162a00a402588dd11b6005405680410d96000c0338b1500fa2f0436583ed0a5626e42b98101074e26444b9839d119a1f4427a803c8097005458a8029015a010413288dd11b6012c4a888dd11b615cc4dc404b92ce069c55186cb0d6211044dc803702022d041d7873313f6079c50788ad115e0ecc1f481fd1726096a001c00315461092020c52b161a172201ec8d100ca0032014c0bb162a14ac01489650a96033c2cb4029961a1722008cb150a16114a007c199162a00a40078011016e2c42014c0290a2214ac3b28315062e23441198972805300a458a40398b46254a014c00f002200a405b8b10805300a40bf821b0a561a8a014c011161a2c441f686b10a56003c54080cf007a00e44c988dd04de0d242bf888b0be61e145a187ed00521b3c322841702b21ea201cc8631386165c4b240298c22161c5d3402380b2218a008c0230d5a0042011c011162a003c01180290ac22eb2014c0ad0a561722011c00f161a019c3c040118022003c0118b0b075a2c22008c023001e02b4119807100522c2c00883d90f862c32014caef1629008e00780230072005458a8d3b15460f64694828b00521fd457c85eb1b16010437087ff0d4218e431089eb047210dc181815112c9010669d8bad1e3e16ec7278e3b00160b3c35e84991d423b2c6da8bf10ece0ddc05b8e8d00f6013a01ccb15060214ac23040238332015c78783d11c76005469d85eb1b16002c6da840f09323a840078ecb162a2eb478f8067007232d422b806115f22fc44728781161a086c01183f507e61aec19e8f2f0b7635d43bf8ad915ba0ddc34386d907460bfc22683ab162627a40d08135016e3a32011c0151a7600e465a800f0f0234a441e8b0d043638ec2f58d8b001636d4207806108ae2be45f888e5162a13e478780ad09323a847658023047a084c372817902fa272c35d8a8304c2106c6ba81930b761dfc6a68ad9179a2b742c483770b4a1a1c02581a10066022405b8e8c80472c5421b850715a60d7400a8039001e2eb43c08d29161a38ec6da86b1153e3c7c27c83011e1e02b4181809500461d8417985210082270c4238a148083) (ReplayFast.packedGroup 6 0x161e000400180050a5a2c52002c003162a0c440098b11001e005400286e1162a0024003800301722b9c54f801706860f1c59e875d0ffa1ac401187350016257c46e87dd001a004c588800b11b6237400a80050dc22a7c007800300122b9c358873500460f1c58a800701720b7402d859d06e20d8c156817f07da11e423b81490aa6129c0d681d707410036040800d078e1734141850b079e2c12006c01b001a2b4c181859302ba179c3c285170bd220bc43384fb10421d62006cb8b09c5002e0098b11002a000c00480050dc2005c59e800f0ffa1d741e38a9f162a02e400c800d0006002400a8005001e004c58886e1002e2cf400c87fd0eba0f1c54f8b1501720a0c285801106de002c0f1400d803613fc00e800d0e2d007658886b1078e078c40d85f10492213441787db01ce06f41ed8a2080371b840de86050205006637087ad153e2b9c146861f061e016c4cc896d0fca29bc32b8b3a802f004c588800f002a001437088d5002e000c59e40178eb610ac3fe85df0e55004e00286e1162a00240018ae7153e13e447682ad13d60bca007c7ff000b000c05c80070436083c11e80150e3e2c540048019153e06f43d686b10e6a001444b8196800b2c540018013002e2c4400a800906860c4405c871f000e086c107823d0032036c2838503037a1ac444f8095153e1cd43d685a30ffa02741e3800f00e6182400280030172001c10d820f047a005438f801300122c54188800f037a1ac444f80950c121eb42d183c703d603540864005812e014c124851700b600140868391101a03440a384890349003e0018013002a002458a831101721c7c00385c90436083c11e800f002e00640de86b1113e025454f87350f5a168c58887fd17fa05f446383c716aa0abc4da8277055228444c8836704da104420a84ff1102025c124805b02a60204086895d0a2e036426889ca80330f9c1c04017800602e40038bfd02fa231c58a800909da1aea009c0030172001c4638012801f005400180b9000e2c5438f88c717fa05f410d820f047a003c588831111aa005c0018b1507ce0e0200bca9f00ea29b43fe86b10e6a025c0738605122e24ac27f81970971003e1b680d3163a271c54f80750a7900260cc8008801b2b4c0054009800602e438f8b1500060c44004400b84a615340da85a3012a2072004c0151a7600242f58d8b001636d40068e3b081e393c2dd86bd000602e458a800704360db42e48bfd041e1d940be8ad30606142c28380951e3e1ac415f83c912721eb43fe8f0f196a168c024809d004208b422b806113e612cc5888e8b175204546ba8bf117961dfc2358ad9110a20fc5dc8811065a1b641d18325089a0eac58983471d520064750400d8006002458a8015000e0db400680151546001c00180b906da231c1c084e315a61ac41e487ad0076167c12684c3143a098c3fb400d938e2a8c1f380db15a62c943d687f7108e0ff2004c007000602e42564007961a03dc0018007161a2c541a18015153e02e40048b110da2014c096878f15021ac401b80cf001a257c2b9826e801b003427f8990801b2c3458885d50f720c44428801d02ae189c3b08b43048a039c4a2893f051e15fc40387e1033900262338b070779001e5868007002a2c3400186d115461ac401b8b15062202bc0048003079202e417e84710af100261f682f309fe2c445868a81019e1b44220812d142e20a40234007962a005400186d106221d940038b11037a00244e1860509fe0f64091896110a215cc36640098a161ac43688aa30f8e29a45318b2516ce25744b088470492171c4dc859f16ea1bd43994007862213e430286ec800706640048051000e000c54f87ca801300245868007136e086c53c84bf0d45002600182e3000f003c0048b15003e00340038b0d0922011410d832309f209ac1db8301002e01dc4c383c10e1e21540164007802a047c003400d800e002400d8b0d002a229c2d08aa310b22014358800d0e5e1d842f0814d0052277a00dc015023d001e003801f0012003c1db8b1506022eb41a08353086e271c5bb4007802a34ec65a806108ae007c7468009162a13e478785eb001e0edc0018db51d963a84180849910761c346ba807703b60b4c4138bf1000e002400f8e8d002a34ec65a806108ae36d40078d7505a6209c5f88b150602000c2f580770d622a7c3688037004e1e040124007961a34a4014801b107a362c72788f900862f343c48a390b12068434381e513d2001c0198051087d009e5d68f1f09323a847878db5162a3b2c0148d8b0efe2b6435c8a390d0e006c2208026803713e4135801a804f1b4454f8ecb135a06844f48b130dd60e8c064844d07563cbc798864b147e1e043768ae113f61f7a012cb1506022c3427c878f0f7d007e00a8025161a2c540048003003e014427c8483004d007e00f8b0c804b2c540048025000602da014c0ad162a0c04046823316120fcc3e14025815a01441138024804f033c4b7826f0da22a7c3e3812d006a152c2c38a81007a26e200fc6d115fe25bc14384c28037005c11d4013962a14443b283150a46004a004c0031622002425b801b0e020a1200dc9b70ab100260048b11002a2a7c49c818d0dc60fe2009cb150a222d5418b8764801b24e44d18c0c8013002458a8b1104560032004cb11001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408801800a400008080002000000000000020008000000814000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408801800a400008080002000000000000020008000000814000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408801800a400008080002000000000000020008000000814000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 50, 52, 59, 87, 101, 157, 175, 183, 202, 205, 207, 219, 220, 231, 235, 242] 0x408801800a400008080002000000000000020008000000814000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
