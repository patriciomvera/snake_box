import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb956b236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a815) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1a432845) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10813f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e871) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x130830))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb355f2bc)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1d239c728e3)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3a472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109153) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107147) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a177) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc568ab)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x20220438861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758730c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10218428821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x16228448889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba56d236)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x10d1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d432835) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c668cb)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x15a29451825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10615f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2022043c871) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642a819) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e25449883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5602c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da334658c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc4d82302)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x109159) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa25449815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c147) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8569236)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec578ab)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc8589310)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434851) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb1d5c2b6)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1dd)) (.fork (leaf 0xf21d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c668cb)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10a13d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc658523e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd219c32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x123816))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6584b)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4581300)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b897)) (.fork (leaf 0x108a0f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc7d8830e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5589b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbbd702de)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x115195) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21e42c855) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x105153) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 2 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104147) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc758723e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21842c855) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c4f89b)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f42e83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021c437851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8d6a236)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a18bc70f10310c4656a845d0a5a0c1a187c67704b50c2e4a58b6b12910c2636986ca860f13cc56a43059e2a061478b4169825e05a2181c89f12f9041e0838aca8603267412d42ff9c86395a17dceab02fa3ab2179cf3705e50be65a3857885ef11442b942d385a63d02179c2d31e7d0bbe22582ee85ab2a6416a42f18f121b2a177cad70b5a0a0a160caa505810bae3b1876715c50b9e77284c71dcd0b8e795859f1e590b664758b6511d10b56441894285a73cec0c68f3c85a31e843cf816c859b095c52f42c18dea1f4a14ec79d0f3605b214cc89f05010a3e4cc894885131d4c5bc875483bf077c4438ad2826304c40b84287951e2a5c571428590f62382141cad7040e0a0a0b4c16902e10a0e2c6857883b32b4c12b81d8850326644bf427f9076204a13ec79715ad09b62ba8ad6814319fc050426b889213e2134c35706a605aa133c487091e01c4261816e847f0d6c11f4265959a188c3b2872c82c7250c0b1894684c72b2415c808501b90986378875284bf21fc4a1425b92922e444a342599592024415c80dc84af27144e3816c84ab23d44778170848b254412242479312260c571424592aa05c2120c757047a2b4c22e853109f908fe1ac816a847b1d745ba875684770424085816e84732b24211808701b108de1e983d102d508d6218897a84670eb41d9816e84633d747b641c7838e36ea117c1c71b7108b60e38db68457071c6da4229838e36ca0cec19d19a5089e0ce8cd0844b06746674223833a333210dc19d1995068e0d18cc4842f068c6614209834633020ffc1a3197d07f60d18cbc834f069c65341f9834e32920fbc1a7194507ce0d38ca083df069c64f41b5836a31120f6c1b5188507ae0da8c4083d306d461f40ef81de308a0d7c1af1825079e0d78c10836306c460241a58362300a0d0cbf5034206945f341e383422f8a0efcac50665028656280a083b725dc5cb897a83b32b4c54c888313f9075e1aa84fc83ab26644ba41d38eba2d943ad41d18dd61d6a0e4c7610db21caa080c1011595071e6d780011b6106ce043807e835b06dc39641ab86fe00ec1c341a7993605dc64e41a3997232ec37b419f99522c54655419d998e05ec664400b9896002c0d481b51902067461a8c4518ae002c6418c5f18d106766388c6f18562c1c616400b838e07240da8c47035230e40d98c29035e30640d6819f0346069c0d5819d00163dac7b48ba88017002c5db419d833a2f120d5c1ab179d069e0d38bdc8347068c5f6419f833e2ff20d6c1ad1815072662d8c4a838f317c63641a183422f440b98bd2834306845ea41b5987605e461e41a981de06cc61340ef836a071c0d481a503422fdc5fc8bf117ca2f9c5f08bd501de2f4a0e3c1b1180d06d60d78c14836706cc0d881ad181106ce0d78c1683632ffc0018c00835f30340ba8c0e835b067c0d48bfa833f068c0cf8bea8347069c0d18bda834f06ac0d38bcc835706ac0d68f691ece2e9a0d6c00b176906ae0ce8bc28353067c0d28be8833f068c0cf8bd88347069c0d18bca834f069c0d48f671eca2e920d4c00b1765069e0ce8bc0834b067c0d08bd6833f068c0cf8bc88347068c0d28f651ec62e8a0d2c00b1761068e0ce8bbe8343067c5e381a103463d847af8b9e8347002c5d641a1833a2eea0cfc19f03423d8c7b08ba08343002c5d7419f977a06765628bb880172b045d5400980122d74005419180122d6c005418d80122d64005418580122d5c005417d80122d24005400780122cd40054005800a2bcc003417b800a2bc40034179800a2bbc0034003800a2bb4003400180022bac001417780022ba4001417580022b9c001417380022b940014171958e2b0c56f416f958a2b0456e416d95862b1c56d416b95822b1456c41699132001a0b3c895000d0596447800682c7223400341619116001a0afc709000d0556383800682a31c14003414f8dfe001a0a6c6fd000d04e637d8006826b1b1400141318d16001a097c687000d04b6342800682571a0c00341298c9a000a093c649000d045632380068227191400340fb8c86001a07cc641000d03de31f800681e718f400340f18c76001a077c613000503a6003861100090396003860f00090356003860d0009034e003860b0009034600386090009033e00386070009032e0018605000103260018603000103060018601000102de00185fd000102d600185fb000102ce2e0800881630d4400240af869e0012056c34d000902ae1a5800481530d2400240a7868e0012052c3430009027e19f800481330c2c000409586120002040c305000101f6181800080f70c04000407985fe000203bc177000901d60ba800480e705cc002407182e20012037c16f000901b60b6800480d704a40004069816e0012033c0b300090196058800480c702bc0024061815a001202fc0ab00090176054800480b70294002405980ee000202bc0750001014e0378000809b01ac002404b80d20012024c067000900ee03280048063018c002402f80c20012016c05d000900ae0188000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf566398231989a31820d2cbe1034907b65ef81a4836b08c40da81ed1ea506d60da8f5a846308c41ea81ed1ea10f560da8f58860b0c1478983d51e110c161828f1c879f0f3c78883d51e0d0f3e1828f1a87730ee41eb8ea887730bec75a422f845e0f5c753422f85f63aca116c22d07ae3a8a116c2fb1d5d08ae115822d079a376a116c3dd1bd108ae1ec8df6844b089411583cd1bb108ae1ee8de6844b0f646fa4223844608941e68dd6844b0f746f2422387b237ca104c20904460f346ea422387ba378a104c3d91be1071e0e38209081a367a104c3df1b5907fe11781ff081a36720ffc3df1b5507ce11681f3081a366a0f9c3df1b5107a611581e9081a36620f4c3df1b4d079e0f38225036232c410441e7831633720f1c1e3044607fc0f98cae83c7062c66d41a583d20ee41e781e7034a078c1f044c7808a2b2225dcf0b07ea3c3219ace951d260cd474984251d290cd64c58ad0840b254c4a783350489055e2c685a114c902760ba809d040904ce0bb818f02ae04ca25cc001114e21f442c44b782ea196432a43a18ec20e8203fc175010a01fa227c83b101d04f60bb844f027a04ca25ac1750176027403f430982ee0c221b6c36d15ad07260e48acc86bb0d740ea43eb8ede07d46438c850d76104408d8ac8837f0fac56a41bd959a06f458881be817305e405c44b38af22b5a258c57115ad12be2bd8ad6895b12c456944ab8e5a2b321ffc3ff15a1129e0008858830b061452644a593fe2b4a251ca0715a506360c68ab0894327f4569449f940a2b4a0c8c1910bc1127606e8ac8861b0004186449b8006192a223c17702650ff61fe8ad08807100c568417d82fa111a24cc17b0e15125e0ba807e81af035c56440e181c22b2206cc0d91591036e06d8ac881bf037c564449582e600ca242c4b715a5070e0e18acc88fb06f456641b983722b320e0c1c1159911ee27d8ad488f313d456a447789f22b5223ac4f715a90bf60bb86ca800f001c17e447389fa2b52238c729159911be3918acc88db1cac566446b8e4a2b32004c009157d119e52f8ad688bf299456b444d94c22b5a07fc0ff159503f607e8aca888b15cc56b44438d6a2b2a220c1750ca910fe3578aca83ef1acc56541eb801217b20d8c1f703d6323c6488c87190a317c564811118de31d463181b1189507ae0f58c5f18c606c4625443d840210ee17082b0864f39bc1938e70887320445be8814837706ec566439795ae2a6c3cb8396886f25d45ca897a87ef2b541fb84f8886b34243b48d0a886711540b5410382062b2a0e8c76103a110c611e81390eca05c2214c04b02dd0f861f08bf285c70b8c798442785c63cba0f5c1eb18f50f3e1e78c1e87730ee4617441f808201341c0435184ea09cc0b7831b06a20e1a129c24f162e094a20ec14500ee09421dace21076a388a20dcd590fd2356a20ace6f12ae39c2209c37f014e0e02208c77503f605c4002816e881b365441f8d92880f359c6ac8d5b1665101671088f71c45100656480d91612035a1fdc83b101d0fe6410881087ef22ac4ba43f5948a14c456943f3870e2bdc1c143ed8a5e0fae27d8b4109e50fa618f859d090d0f9e4a9894f15c50f8e56480e115ee037210fc31f0b16121a0d4c221043e05aa0d3c6f50ea5068e209895715a1067e2288509090d067625a8ad281df05cc30d400b833e0f8c0ce81a3035e32dc0d3800b189603bc6298c5f18cd002e62f81a918d231fc0058c9887c7062c670419f99ea33cc1f18ce3033e33921f1c1af1966085c11381f98316337a0d7c1f907c607ac63f81af035231aa1f1cc9503d631e46378c711926321c5878c8483d706bc62f8c668363068462741af834203bc62a41a183d60f8c1f381af03620f840d043e7879e30821f1c3b918610f865f7863717e10f7e6d080071b450f766ee80051bbd0f666f588ab1bd90f5e750899f1d3d0f5678083311e050b8e1718f2d0b1e3caa171c2e315ad07b67a681911e9d06d67aa80091ead06a60778c59036a0ee40d48c3481df07b41ea83cf01dd0f561dc8c32879f306c56480931839062e66a818b19aa1c5c66b418b959a335c0c58ad4879b373c4428dd0879309d4127808b15910f160b688a712e90eee2248266877330ac33f8c2c876f386c7178e311c42388c70a8b451c190e960b8817902dd0e863758758873b3b9426b8ee6824f1d5c09c812702e104e63a981390ead0e6e1e583c102dd0e6642186ef0ea50e5e52f8ad6871b016c02e824c83af2b5429681d6871715dc56b437b959620ec3574377959a061c28981bc86e71c9c566435184e209cc13b816f077a0d44570436b870e06ac2478487015e0daa1b6ca79137629a21b5c07102dd0b1e41482c715990da6441894a86c708ec0b7803f01c50d5e16580dc86a3140c1df8386840b081403f434f898613140b740c5818603140b5434d88d2119c0b5434b95a224cc5c5893486932b2c359812b0d5d0d1e1198380868b24bc5684169929605a44a1434384ea05ba1a0c8291592108c19fc09101b10cee15c82cb10210ce67728a131dcd0cde4b4896d02e10cd63b88ae28667093457f82508663143456a432f95aa13ec5a184f4865b228c0b642e39e563cb41718a7f15a10ca641b879710290c9e4b2895f02e10c966878d2484f3356413c8d5a86471c34130431d92962da44a24105820a)) (q (ReplayFast.packedGroup 6 0x144c0bf84768c2f051c30b433f9592010c211833e8bdf16742f746178086146c0e245f183da3b7c2f8851d05c60f5c308c2d3084e0bcc308460f8faa2dfc3e944d39426134c569421781222b22005c4bb042e185c67b86150c1e002a30bc1e7001518560f28ce28c272b5475b84571d7112ee6548149195507b625d8ad4834b069426381ec8c233d2c0da460f836206ba306c675088113fe0c3852d09fd15ae317856a8c1710d46724037959a00dc2858609828e06ea303ca29144e05c2302cc87022232120b2c165093d180e22180f1087d18064418a0886570cac18645ff816210640b7416582ca12822fecad5030e17ee285847880eb01d40b745f98ec21ba40e941c9959a1d8436c81c916be12aa2fbc76102e117d64a185bd129604bc0b845f38cf6250a2f8ceed1dde0b9c7698ed88bdf02442e745ed9ab21fb46ad41a198be06822f5c1ed008a06922f4ce011c29179e684877b1a1517967728a291dcd00be24e802f01b1079668481e51a15178e122831d04b621e4338817082ab1bac24f81550eb517864aa8671128d177e7638ed88bbb1fbc0b840f3834e1bd407945db9a121dd468545d99a5e34da2ebc6e90eb605443ee45d38dd21f6c0a8875a8b9f051c12545cd8b1a15f2260cd590fde356a19bce6f066e39c2106c147091905363ec814d0fa5082e105820d02d5026e04d80b8897f130425f42bd929604bc4a142b5857a0ad457045c98476036a079c0f30eb5171e31a8aca8b031f8c2c04121990e321408d812102dd171617e816c8b87399c73d45c19b7a0c846df45bf8a5a11ca2dec8751296059c47545bb8b7609144a345bb96d619cc2d340fb88d603ec23645b9834605ba25fc4bf15c116de3f281708b6b1bdc25645b38e1a1c440b645b19a6e35322a5c54b15a916be56a852f0a4504c6565867b128e058c09884428b3f2b2c4d3859e8b4f09140b888751295167e565867b0c6a10fa2cdc6e90fc61f6a2ccc15f029e1f6a2cbcad5030e2b54285832e8b2b2b5c10785938b2211122c7c6770881148e56a8193060d1406291850108e5161e37a867b154a1f4a2c2c51300860dfa2c0c6ed0fb515fe410854f8e1e206a0e1c58b0a9d0496566847d1626070a091c12502462b822bdc71d030e203a2bcc80f16f620522bbcacd0a26051c2bb8189037515de5668513028e0c542b881ba8aeb1c6c38c816c8ae71c7423c4571830605aa16fc2df0561058647088e502c2049a2b6c7150e2605b22b5c62101dd158e1c08b390709158638983088a4f2b4443685268abf26f44df816c8ab7064c0bf8acd10421c5c40c45598cde1f943ee8b770fb112e64de84b88aaf283c50881708a9f167c22644b990c612e22a5c479164611ca219c45308650cfe56482c3067d1526189830c8a8f2b5c2c8821307151516568859101120ffa2a1cac90586021406c42cf85760b3c40a41b9959a146c0a381b9163e06ea0eec1dd03c205ba2a0c09107fd14fe18f851b06fd14f656682c3027606ea29dc039032a125229cc09115a114d64e089c302d914c643d84a6884b262c2128ad08a53262c4c38ac90a26010c1c0452795a2261c1a245258e1e208440b451f8e36203a26ac50915aa11240eb40e19592038458080da899f14241aa8476899b023424e44cb9d8a3b5a116cebb1d2e08b2264ce731d0910467258e64881b392c72f43f99c4e38ea1f0cdfd1c210f7e6fe8e1687b30f7c1ec43dd9abe35ca1eacd5f1af10f366998d48879734cc6a7421b843634920c5c18b1a010f066748d00874b062c67d422999d233ea104c1e9081a38a20f4c1e907ba384a0f4c3a503d208241148dc4874b0f346ff41e9874a07a426a8d8a874b0c142678d74860b0bd42668d6085eb0bd42658d4a85eb0bd42648d3485eb086c1f08d26843707f410d8d1083fb062c0fe8cfc836705d400982370365062e0f7818b19d509a60c9817f032e0fe45664033801e00340b9805104d200ca178c3cb11fa241c1e083a484631dbc0fa841083c71c644df81770de21b5c17840a385ea028a0d0c1a118ea078c1ea8c8c83df06840f7823118ed0b8e18282e289af135c171451d9dc63bca28ccee11de5145e7718ef08a1b3b8477845079d823b42282cec11d9d13f674783b889f739b474044f99cd63a0227bce6d1cfd13d67358e7e89e7390c72c44ef9c3a38ca273ce1f1c65139670f8e3489c708ac70441c79afe071a270cd81038d137e6ab8d6a89b7355c6b642279a5a34fa005c00b1a39085e0058d1a8343085c0d08c50842f313463241b59e8a06d20fccf451e9106be0d78d0483cf06bc681400b835e002c68341b183ce33b20d7c4db03f2089c10b81b1035e32d226dc1e719e113660f38cee836b3d1c0da42d39e720b4a171cf2705c5109e7918426860b3bfc18244d79dfa0c121e7cefb079d0f5e77c83ce87733a741dc422f9d3608ba17dce9905f60f5c75242fb85f63ac2206ce0f07bb0f346fd422b9b9608aa112cdc90449088e6e3822287b3370c10443cd84520f641ee8dc1079a374a1eec3dd1bc10f661ec8dee838f36440e341ff9b1e07fa0f9cd8d03e50f7e6c481e88453135411483df1b0e10346cb43df87be369226acd71099f3574266cd47099734c4264cd2307c3343410dccf903fb062c67341ef9916078a0c5c3d50316086c0fe8cad191207ba0c5c18b19b1) (ReplayFast.packedGroup 6 0x1b066848d0b165233da2e2c5350b891aee35d86c102e11956388830688c3080c230865484932cac12447598cf6180a358c8350e3a203a054c987084a1ac405483fe8ea3142418a837e8e9f28f448188e28b272b5c11b85928b7f11742df474d9592108c021840081731af40d9405b80c2019402d80b88e9733941e08acd1a2634540f28cf704511d1631a874485bf080416f47498122092a3a3c24502e221e44a547459086069a32cc99d12e9137e6ac82931ab5136e26f84db1ab2356c6a88b331a85141e15c820f05610c8e52183228a0b31bc62581a0866b0cd428343b98772141a111c3b90a0907ce0f9822283cf079c68b45c1835e3462283c6590a0d08ae32c8ecc844b08942e0822b1c151d0e1128e06898f0894702422f9d1a08ba0d6c4c703591c461fa8ad485970b2c564415582aa2b4a359c6b315a91506568859d0a811a1e17286868ad71c442b546178586185a329cad51492290c32984728c4f189c56a453b8f16196c22044cf899e2b52231c35b0a7506ce00681b28657118c195417b91fa0e6c483817a8c9b193456a44d589aa2b521e0c3d907811d06564810904b113362668ac8820b1e14082473f94fa117a39eca9d08bd1cde1a6830c8e6b051c566473395aa08fc396c50908f11cae745822e81bf2b2401c80de8e5318cc0b04727953a251a392c16502e11c8e3b2875888b7083c15c824e88b3116422d816a820b196c1a941039596040c57d81048e3f0cd4282471b86722b4a26bc1fd09ae0c940f28cf68833106420a8ad08d6f1adc1bf405d9596040c57e810680b7016c02e824e8e2b2b2404583e28e17229c45487048cbb39dc17dc65d1d0e0bea384c81310222e12383c705101d01960328069049d01860308067049d17de3b285f68e0b1e543c9816c8137008400f80190686026a20cce6f083239c2381c021003e0484564428f8cee0a3a380c999086d0b1e1638813170a2042264ce21168a388a116c4c904591bfe3878835102d1bf65528ad28df72b5428986fa865b229419646fb8e3a11da37ccec31d8d1bb64d1863511c91b9e56589a3087d1b9633987ef023f1f645b987d6823312fc08c811f069d018e125806304a11b8e6a1841b1a9a358a0f7cac918be07ba0f0c03d03c2071204dc23b01350d0e13983428dc32b2402182c301ad1b7e56480bf04b11b6e3758a430eaa2df43ac46d78ec21ba43ad43538cf21102195c3d106260d4c19546d5959202fc07a80e08d8f066c006835b00721b1a367c03906fd1b36168880e880f35a42038d431a991b2e4ce843686db2a641b646c9935210da363c16b018a1252362c5ed098205c213fc2cb057209fa361cacd057611f21e2c3c512e91afe1c18b3707010d462848346809714241a8403b8076012c06b46bd817602f40b5441f8826107c0b746b7884a25ea35ac6591d95060e56681830d4114e64c385390d611ace29b84ce895b2b4c29784ac89a313445098ad281ff03f458480fe8d6310944c384028d5f26644a146ad953a29aa355c8a709751a9e41b87d28d0b2b242ea8685159a060c02185130a79024e0498ac88d432b3428986a08d4b181c001816e86a3158c01f83508d471e5c54d8a6a8d0b20d434246a1808606ea1a3c355068d1a7e01f861a8d3b04fc125469b815202b41f94699863e0daa253c87f094d1a5e0ea8999078b22a41e2469582761a4e161824a8d23108c2c2468f827e121a346c4230c251a2e38b84768d131e3441084388d0f20fc342c7970af10da64cc83688d071c3c13f4681906a147a33ec9bb153229aa337c8350a4919ae410882508f904de09b814b088d199e7068e2b1c5a10146fc83e08ccb059c0b841fb81b2018406d41f59a12342c0fa81fb02dd184e18f850906fd17ae0dd806d08f901be125806f049d151e31a81f6821f04340878ae089fb20ec2bf42f795ae162c17b44698a120fa2166cad715360b321c2cad709fa11a41c2834c89fb2b5c2c884b3095e084411b4385846e151a0f7c1a103de1814637437d86fa2d041c244d98b220ffa25dc9a312e90e9621289a912fd05ee0bd8170843712ec67b8ac90bd6317c1d283250c16086a19ac33509f908b6309833504590bee19a82fa87b312ec26c43058b820f62111c5c10445069625d81a5060a35e2112c5c10449138e2e084e283cf12ec0f341b1897606c20c5c1a50976062a0d7c4bb035d07a625d85c1034a07a217ac4bb034a0bd2104c1a5097617041048e3a8cc7069425d83a48cc3069425d83051ae5135e25d81a5043507f625d81a503f907be25d81a503dd068625d81a50341089e005822683db07b426b42e383da0b8a1e7c1ed079d0f5e0f683d68a0f184c28345058c261412117c335045d0ee619a8e91077119763098ebc8cb3184c75f465582b6111a018c1bb00620702329c44915a5194638b8acd030e2b52327c199033605aa326c477164a11ca325cacd0576061c0dd4649815205ba323cacd09562dc41b941b9959a010c16181b88c8b38841788e228c8700e406c46418c6a290c470463f9ab20a5c6ad463d95a202442ce83fc8c772b5c3cb8a9d08cd0ca63cb8329106e2dec407412b92aa04ac4a34639834a12ec0fe84350649189e28981870c4b11e45a88474875f0ebc1d88ae08c4326644c043458122024c1a2461f930e25da30dcac901b62bfc06f461995aa))) (q (q (ReplayFast.packedGroup 6 0x3422416cd7b03fd134677284d11dcd1eb60a387ac8303344c3fc413d830204f232dc2311a15183632d860c905738ac3fe46c380861b0a414c08b0465209e4c381da873f0e541cf83f2877b0ef4138482584520c92411c211042605aa3c2c98712ed18363c2860c849b0934588824e903f0c9469c481d864a0f321fcc3e102f60fe240cce031c29203671587fd1c9d055607981549017044c3f8c0050d891b8e69c86e28f0707cc69c8d770dc7350c3718d4d0fe11c96731865c8c6335dc0f94611864a34e46a640838106125a162c3d70c210646162819088b316340a3851b08b2121a0aac1550e49181e28d820888c720d42fc442b9dca181c773404f809e02f423140ef82da18c40774033807200ca164c2c90856064221ec0bf057210f2347c58d0d1d14ee0b686770a7519c61f083f887931e0c3c2816c8603033c1228671060103fe07f8aca819b03341e4480795a621e44034009907a0022404c7970dfd0c8e31a8322888f04fc22342fd8dde0bf2218c1d102e218a421848079432129218ec8790639200e67b86631005201631980ee8a63218c2984803864a182c26b476f9356002236dc76f0db520063b7877502e118be317816c822735641498d5a81e303c408987568fff05e40b84047806a011a3ebc8e716c623aa3e8ca1902e1109e47e817085e7109c17944d78fa2312c26b45f18fae17c210dcc4b0fa2086a31cc7d1189618e21fcce3707f1069662587d1034913ce71b84f285ff38dc17f418b9896062a17acc4b0fa20bd2331cc4b0cc5198662587d10cc107f662581fc8343312c0d043258fa20c92113c7d1044d002e3e8800b1a5a3502169c7d705a50bce3eb82f28ffb38dc71f47fb8fa234aa3fcc7d11a511fde71b8e40895f123c24984ae808f011c24a47f595ae12bc59784448b6f1f8c2db4209828e163424341e98fa238dc62581e907f21f6410446118fae0b8c308425184f2350a039c07304a1181e26881790c0d1fce19083f28fe3359469783cc87ab0f540f947eb82a612f20ddc51b0375169e09f85a68fd32b2c4d185468fcf02c403b816e8fc319d43dc41618692058239fc73f15ad1f662648e0c8faf3ccc5558f34852f354c20341c38b162b5c2d081c3173a117a149c297052605ba3e8cd1f0f3234823e7c0410701122e2478b1709151f26024816e8f8f01041a347bd8d6a3b723dcc8a7115205b23d8c0e501a6155c50c85090f611b3e21186ce8f67108c3d9419f863e067a2b8c1890ae10f761ee830486a305bc01f83508f6f0c7c2c5848e8f6b0c7c1c347b3807e0e22219c4330c9e11e23d8c58b063e114424747ad8b1a09423d4c2e1030e0aec05f85d505611dfe228858d04191db66258acb18e218140fe4133827e04ca0f7c1ef18951dae2638e1885ef162c22882f7165e12ba106c50b041902e605c816a8ecf1e243c5816c851b08cc14683ae8ec72b542ea87228b2f2b5422885d50b2d15ae452856a8e6319ec4a6472995aa1424228864c8e47061c35bc51308e9048e087812303ed0bc60c982de85b30bc416c45879086161a1cdce210736388a2e0c1f31ac635da0bdce2102f6388a0adc42503b5019e033816e827b056c09e41f38b8207ca182c5c1060907fe2e081fe89c3170427041c78b82071a0f4c5c103d108262e082088d4b162c225848e8b932b242f585c88cdf142456a466d88462b420b0c9a302c1192e564803d01c1176638c844e8baf2b34021864a8ba70514262848c8b8b359c203841b0bb1169e2ce824a89a31344269816e88af115c56a459f8c5a1c8a2b9cad50a26061c23c456f8bae2dac2e9455191521ca225bcd090efe342a255c87512a20c2a09cc635107604e2250ce21120e388a1bfcad50e1e1db42b9433b89a61a92181c59f10862b2a0c8c58903210a1e454863311c1081656984a1173212920cec987113e25fa04cc7810cdd025653c867c81032b240008099012a01f41e887a913322b542a88ad106061c3c3d187ad12f610944c489830f4a0204410857f106220f428486b7008a067436e86470ec21d943b38731040a0a1c2e289470cda169a0cec36b02f20dfa040c0170ed6000404c8095010201f41e887a90e1e1eb419d899912f610943d18ad106062b542ae85510ade159c00a85090e6620d40d5870f101e0aac030836b14f219f4569834f092206740a481450dee05bc2e281d3000a12da1bfc5670132025456a85090ae601f42a8819f07a21ea44cc8ad1084a26244c1837f09561d8c3b087650ece0a1c2d34303930e0c0a3d7c81f104e2b8a3d6c7a305a112ae04a807d0f522b542a8819f029212ac23681ad16be1d423d5c62d0eca1d5a3d4c99915aa2b342898ac900861ada3d3c8c9024d1e9621289870b091ade38086b68f4702dc05a86968f3b00140b847918f1a13f2352c4d10d49018603087148f1f022c071461d959a1d9430e86468efb09143a3867304b51dee0cf85090ef301c424747778cee10fa3b8c7970d61026e045809a8e1b21e425146d395aa144c0c3832e818302dc060870d0da61bbc2e2476d8a262b323b5c0950132159c56a85090a9512b6569815d09590c0e4cc830284e309dc1388ae08ec705244158763035912de2fb866d096d1da641a875d8596205a3adcac905721c4656481090e2917066c282cb1b0506be2e081af0d8233fa0d7c1af1a2d) (ReplayFast.packedGroup 6 0x25d2051c193102d02863dc81d4813f267421b407f8f0220dc2ad4079832a21ca02cc35508a2148c5658ac9062a016435e818f0d6501662918acb00fe0c54564804f104611442c68055013e016403f852315962b24027853708a22ce4345888700aa154c555807900260214050836f06e210042ea82c681430eac4cc888080b309b4050805901fa073c35940a1862a2b2c564804f08a205ac03c80a70df901e618a8acb1592013c411831b08a2015429b816b031e04cc223813f01da01e42c684511596015429b80a7088e077c37b814b067a027411d80a3107e040c33f80a10c1e0e32076c14b075608ec148407f862a148c5658ac908a201fc35e818f0d6501fe22886b3110e17546b7852318e206841ec81af0016317c5658ac90c0a062c09b8d3d09b611442c685d10b960c5402788230a6e2ce4345807f0d8e37e4169809f04da0c7c722831b076a3a0c20a8e5b1e4205fc0c78ce302d63bd431c817500b234e46a98407105a131c27382ff09ea0734565842d01da35bc63881a107b206bc69e8d391aa6101c41684c71352105472d8055074623543dc88d70e16041c3778ad31da6196c5528ec312861c7c28681ed036a0bcc1eb8eed1dba1ad43958e7b1cce1fe41db8e010c621b8c0a983c2839b26a44ba41538f96208440b40ed9dca3b9c1ce84dd0fa901fe18a8ac90b96174422885550aa62aac03f86bd031e1aca03fc45100fe063c359407f88a20c54564831b009e03b40e6842d135214dc0b58881010a020c03f83e30cfe0afc4a1888311aa2b4c1d284bf02a60d42148c36f06e2186a0e6c37506f2186a086c295052205ba083cacb020e0b740e684bc820f041c086823b02321faa25ec4bf0979221e2288537167211ca3eacacb021e2b8416e805c826f0ca430a818081db03b411d87d502d6063c1088136890b3bd41eb415382a61212440c88500f2250c0b5867f0fab084c03f415f8cf6091443c8aa51299016e045805a829f053c0af87d490ff19dc4a1452388a20d5429b8b3908e626741aa853716721a2c291472f8f5e1cba35bc17f0d6d20e616580d88a4717544ba870b10710b2628782c886530f0421a8180813f1144291870f06510276565809f0139148e2ea853706aa148a437c5d5017e21ba194c53706520d5459c847282b3051419980770919029e0c7821102b2111a04fc09f014e0eaa356ca3508e514d63cb85350d5921c6139887086530ca456585690a9a159c3cb82c71022208456483150636013c342805395921af40b5807f00a601bc11d83e2865321fc2ea832890ff0d5429b8b3908e521ce0c7816a90e30514199486f83260b94283486d88a211ca226c45f173a1132435cd6303fd0a4e3f6879d05251f860f787e090b701940b743f587ea2b523b6cac918be1db23f8ce2f09e510162028df88fc30f040c046c38d862b3228ecacd05861a820b2c4510e6504b63e987db025a05921ccc4c10c7e14720b0c835159618d41cc87e102c10cde06783368c13171430485db03011b9e33c894c8c13359c3f8885a8b3322ac313449f858618220b2c49f02ca16640b845c78b8e1b9a42dcd670b8a18fc42d48698d8a000c08943eb8dd212620fccacb18de0faa0dac1f903691fde12b86a28fc719fc07f47758eea1d522cdc8350f02166a3bbc883134e190225ac83b0aea1dda0b0cacb1076268c0b04421884209c210ec21d0969166e37487e30b3516262c487f68fbb2dac3ee479b94f21e6a433c1a905760ac2432c57502da18cc41a81a690c717ac0b7485990b207523ddc7810b6e1eea42fcad30dea196a42ec6eb0949216e0fa81808fc32b2c3f086e690b32b5456688ab15921e940ed46ad94f21ab2078c0f102e1166e3ee8b6b0b3511165a9844490af068411448559c5e1fe2419ce5b081920062c88091049d1fde2c1810e8f3726ec35146c79332067232dcad3154a220c10243c39a5e34dc1e58832877b39a473d43059a5e0bd41ee8251060907c616d800783e2001a146c27107860ef2145c28d05160eba28ec65b1a110cee772833b1dcd138e68488011a150b161158edd05ce3bb428e82c4818b031456440c181961e6c06042258022003c36341c7838e0892270c4e109c50b4e0e384e283f30b4c0fc44f38fee13ca3fdc7f71ca91fe63fb8e5283cf079c3fd41af835e1fea0ffcd7d03fd1fd668a87f884831454120443388662b523d4c7f515ad037616580dc8e4708643d442f785ee2b5a379c72315a916fe2df8ad4806702f401941ad829206b22b0c793137e1bcc2b047e780d21f9a310c9870c41214e3ca8679106a0b0235dc085049504866438c850d760482353c67b0d4d19862c68444820339ec72d8e66813b08ec080409781120272041c09701050c16330830490972a9441a884a80132a8400448519ac60f521dec3bd068507ce72d8e62812b0b4404a41a5834a07ca3fac58b046e1fd22e7c58d0b9d213e19283ca86030354180484d954a19ec421884b8dea183a3a5c74b0ff11ff671687fc909331c40d0484784660e2212ac2550dd90fae19283eb1a15211611983f287d733941f58acc8d77001435d44a395a6283c43b84a2907b383470a4839906e203a250c22b1db9109e7108e230942109a333c7fd0992199a16bc2d704160ac2419c6e304f2358a0ddcacd008606ea08ec11d02310fae19284d707d6)) (q (ReplayFast.packedGroup 6 0xa7456b45258a1206aa166c5090c990a7614e82cc8a4717dc11e41859476061208cc11915a113fe55285f2878f200c1e344fb8bee074a276c31b06d50c1e327830689d72a644a544e9915611321ffc8ab0cde152a137ce71083216e203ac5f708e100c60188074823b2b4418f854082330c4c1ff41178232047408b834e80d3144c35f405f80d2017c13744dd934625d2253c4a715ad10fe21f81110d71133e56685130d8512d656b84a7813a2e6c31d449f8e6e05aa10ec0870439094628487b480bb3c7c128822b00ba1be42f843d79cd213ec38f850d03da06d417983d71dda3b7435a872b03e639f2226cad50a2a11e2217c181086a1d2a12ac89f04a90f1e67b8acd19c610d441243bf8a4214ac087439d85721644107874885ab083c2c8806e851b2184253428587ea1ca2140c4151c8d00b62ea802d159a0a043d0879f0d2d0a062bc8834840b2b4c521820484cf05bc18d826684eb2b2401f810b01b509ce4cc830a84bf042c1f1424b93320b5205ec999050902a673c82fa80e70b2c10b824a80cf1ee425d4053884a076a026c31f0ef501064ce825e806b2b242118039080100b65aa80410a160824016831f15a100b625a854d0ad2019c25a80410efe2d542858209015611342a6856915920564045816f010a15c4226868500e62d54020850b04120c842ea835b159200d40a3850b05860e740e2804d005a1c3c029407382d60214564406786ea2b22029c0bd0a522b2c1a28a57089d011e1398275051a0efc1e3816e8083010422685d515920bd456886850d7a011c5648043115608fc1408542808f011c2b88175085d011e5648041089a1af456480430a2615a425a854d058601cc25a80a91592010c2898047058615a42a6806102de104c21281da808f12d456482c3008211342b3854d0ad2007434280530d7a06241ad8046808302a425a844d0a9a15a42ea8acb093e13b427584cf0d0a076c5648041003a006c00c8513084a0e0420f8067037a02144d1816b12ea05cc45382d1107615e2267c1db1596127c27584ed0152144c25a854d0ad21094267841307022b2403382c3011601cc0b744cf80862b2224fc6590baa2d5424f44bf8a26006400d87c6893f22ac45388a905a21bec22740a9913e12fc2b4854d096a2b24161809100de20042b389770a7202a4034849f0d962b2a25fcad1130e0a6225ec2c30e9112d64cc85d50f1a12d42ea81db097a1e3441a8525099e266425f81db084a2b24021878d106a2c2416783c501ae024c1a944cf884a2b2402185130f1a0b3c1ae857b0826172225acacb089e1aac31a84b4897f20d42ea878d0e32203a25ec999086d127e11d844d0d0a05bc35e864a892f14dc1aa861885031094140449594f619f2226c44d15a212540488ac8892b113456885670a9a12541898ad0892b0ffc2118ac888db15d4227444d862a1132033cac9058601bc12686e10076019a226cac9002e005411f87a503b5111e2978618885f1e5c340853480af015c56b442d95aa17542b944079592108c0fd408f811e019420443d59a6e354c2e242b595a6290c42f40e195920ad407043c3863e10221dbc08506e90eae5658c710c0a198a1d2c449069e0832044c00d046e022424b41f583ea10d45664125824a17ac3e443a395ae2a64233439d893e2b3201bcacd058600da0b2c16515a90c1656b85d50b290bd6564809105861d32162cc5f15922b2c6388605060901ce0a080730389094676a82c515a506960f783d919fe06041148325078634bc17a81a504a20f521c7c51309fd0cf63cc820f0af10c76327843c820f29f43fb405586aa015202bc5ad04d901561c78509067a2b5c0838acb0d0e015402b81db084a2b241c3839101fe19fc54e81d513320c721c7c89f0c3d0e360a284c50911041e19e810686f321c402d4375828e1a4a1b8c13f06650cf619e87950f2602821b7c779090d020e0b588230d7a020a1b6c6d90f750cf619e84510e2e1aca19ec36d0baa0cf4410881086db114429b850908e50cf62288537099e0cf42ea8811067a13a42e585d10b1a015c1658ac906da1b1c1f9810d0666094c0a2882886db2b24274819508a2015c2b28823061a0db41c783f286db266421b433d88a214dc2848472817b02f424a427b933a09ea18ec8d512850b7617f84f48593140c1d883f2857f172c164429594761eba086c3ad07660432148c8230b2508d641b823485172a843b7427b8c0604c2138c5d5102508d63ca857883d7208436e846c821b043414541df8cbe1eea0e7c5ab085e07aa0e6c5f70ebd063e3f1894482a7208c330414b848a0c740b841378e0a1a9a02bc35500ad04ce56b878d017729f4226405b8686016c0b740578e1e015a04ecad70f2e1cf202ec36d15ad01665708271057e093a02bcac900b22b5c54e8797062a041c565846708ae14dc02b80bb00f2133a02bc05700b22b5c54e8797062a2ce418d81071596119c22b85370d921acc326818f0d7a26a456b8a9d0f2e117c53c85a108ce115c04e8425122e252c393867f00ba174c4418ad280bb2b2c11d835100ba04cc388409d959608d202bc05915ae2a743cb845f14f2041c2d0873f08ce0c5459c8acb00aa115c29b86b300f21a1c04e80ff00ae0562099c83f0eb9041e56b8a9d0f2e117c4ce867b0e4e245c4bd410384f60eba076c9a30f72) (q (ReplayFast.packedGroup 6 0xae42ea80c505bd141629b872d0a0a0f6214bcd3d1a720a5a393cd2f0e4d1cb643787230a6e338c0d847278f0220842a747079a86106c349410982120234071460990de33dc29b8cff159a18243918d431aa11bf641087810a9d1bee18d83f28df3002c69e84da8def2b2c638860503151b8e11d80e288df11bc5664695910613aa130c71904c10fee38c83fa84c320ec13040899486167a009c013011117d610388708b2b03dc2fa44bd94861eac0e88170876f02442c882110d2902ae00a800d10460eda01ec4bd058605040b7823b007901de03b8332806302ac018448794862192055c0ab090d0dce010801905720d0c045820104a5099656b82370b29072656685f70e1e20840e481710c4609941b981490a2a121a36cc0d3019e20d437a81cc8da32b3418c851310c511ae022804308d503de07b88e08ab31e0441b85588ccf199c415405795ae1634225820700ad0bf60b686d105f90c1e56a85d5060d1b3e2c886c984da00b422e857c8d87175418e43e190561ff43ec83e08817102c0b746b9812201ba2a3c54715a119b629c84b71015047656884230239046633681188b8f2b2c33a85c688b3084c411831508b11abe424832888e32a94398446f88de11c2321cac90122108c15c8642818f1eac5b9859e812f031c04b45d995562a6417c45c5818a203a2c3c31b02dd0a2e51f8841051516160a085b88a8f108c1d1403d807a038a2a2c1090f1d14ee35e80e28a6f33dc21a86c88a6b0f54416438b8b8a354421e8d4286630cc40eb426d87162d54136449795aa14dc5aa84968a3f14842958ae0878f0f1c1e642879106290c14344e791061aba272cad107a61512259c58d089612ca192c4e509ce1f6470c421b8a8e2b2a09bc6ef026d02f618180bd18e206843a58ce50d862b3410d81e50eda0c9210dc0bd18e206843a586c31592181410d40bd817a2b4c3cc82070b0d11b631a8a430e3215d41b0c9a310fa1ee4470435f94861d1205ec0bd159a2b540c3871d106a1e64407415b83de08a205ec1ef017904a633d89a70d7102f63a586c30dee02f46388ac90c0a086a05ec74b0d86339437b8cf704520c9456685db0a721b3c37c86e30db202f41af86fa817b2b541b08ad5159a02f41548626817b20d43cc851f0bb22b2405e86bd000214ec04f815b0b0a2b4205ec8150596176431a85351a1202f444f87b90c1a144c2038ad0817b02f4094846c86c30d641ad882286bf2b541af836110451bee56a852d0de51be6007801710451bde36c8acd15aa14bc3798ad506b62b541ac88228dc71b8c36c8acd15aa208c1fa83590de72b5428984768dc70fd436c8acd0dc60d6c56a46e395aa144c23b46d988a22b52367cd2f041e081c69b8d6f1a863534318880b1ac51b2667f81808d87083c1038d6f0f05101e56480430846101c20f430d86b20c322a7c8350a9d163e1ad86ce8853036c20984288253163c0498129133a0b2c564843f07c51276564843f09391afe1fa852f0e1e1d5a35bc3f50de5049606d81fb02491a9e4cc887b12851a4e6a88d668d1719cc4a3468795ae086419641cd8e1e07322b1c4b70ac5161618985848c8322ac1aa86408d0b26244c182ea8d0310944bd462b8c562b52325c557141114de29b8ad48c570d543b145378a6e0d5425845b79596034c315811511c5115618180bf159103de07b88ea84f72b2c41b867b04f5058e33d899d02c5114e0b885b70ce61f7a0a6c8370cf60532196cad70b5a0be2146c16d065a0a32207ce6f081e39c21d1cad10122164408c42ab88ae0e8c32540c585562b542298455018906ee566814703750aae1558acb017e2b2233ecad30be21bac102848e85570aac45589a312e919a61fa847a8a7f051424842af8846010c29f42ab855e0aac32f466195562a74259465f8e5a2b5232dc35506fd03c609c80f08b672b2c41d85c683ef1ee44cc88e0822b0d240fb811502e10bf62d982fc8caf0e8c569464b88922b4a31dc8ab097509ae284826a88df2dec2374639884a076a314c5d50af1187e09f801710461634031460f906a1c1a28dc51b1599180e56a850910d917ce3148765047917c650d885c830b24443b981848bdf19cc4aa894c8b932b4c5528883094916e61038332808319ec552804088872b2c33d899d106e110a2b1c5e70ffe07d2214c1fb0852158a29ec6ef106a16dc29e426f864e000c13745738a2a0fd423d456f848a21d4139456995562a7417c42c1858219cc55286f50ade03cc0b8855710f228222b3c25707450b5604882d48aab16842c5809c8aa722ac44f85130086104a2a6cac9057212721d4c0b7016a1a5a07ec3a9074e03f22a5c2fb106639e22a1c7990f1a1502222cad7088a0e2a18bc835062d098631a8a4304c1150616185ee89af195c3348440878f07bc1e3438d8c72135c56642d78ba62ce41c641578b1a055c56b424b8cfe092a0f3c1e71a1206bc0d88ce519c62c9c68542b385660b5a0a9c15315ad119646387a6888f111c56a408984260222146c9bd051901ce410807285930d5416440a788ca029a258c6b715a90026520800885f32b5c17c84b0843b0f4c10e4497892e2b5229ec7dd0fb50a4e3f7829284df09bc737432986521d2a29cc01d003207d229ac023003e07d228dc0430a79070602280d88063123401881c087d3051c28d83e8853b) (ReplayFast.packedGroup 6 0x8ac76f44d98d6a145a264c6b51dbd131e7348e7c896f399c27c41ed9e3e07b2171cf1f05c50bce78f82f2894b3c840f644959e420b8a227cf2105e5110604984408283050456641df819e077a148c29115ad0ca64108328870311441c043c189b22b421b0c0c906c10e363128ad4859b0b3456a436386c60e32136c0d304d90d8e0f783c0831702141b14181831606021a7c2ff09ed077e07281de855720dc2bc424b95aa092c569852f089e2b5c3c682ab069e0d742238477159a14542bf870f0929113e252824b15a61174227899912e9129656684a50baa0262252c4a50496017c56944a5959a064c04c44958e7207aa221c6791285092e1258443056a2b3456b845d089e26644ba444f9156111a221c9990ac225d455287b90cf2139a214c31f0b1d01e603c805e882f1e0420b44278cea0f7220bc8370c510fb645584dc87bf227c26e41cd8dd60732081c103046507d62f384b703e90e462c6839104cd0f5e7018e150ccd0f2e2c682d6872316342e94023804600841cd40d1819e0344213437981ca03a4213436d8032006c1cd434f95aa2b5c3c6826883eb1e740fa434181aa033c193411b8236110a19ecaa50cf2139a194c0d101d20db2192cad50ab6017a17dc84f03290ab61f08e4e85332a942c0424b8f1a1252117ce6f082e39c20acce0102b1062640f884e82b3131c279405f95aa11741f6405d95aa11442fd402b80be026a014c34f094900960cd8189159a1c7441a802b004a00a402e822f159202642c6850908a20b1c19e8159085210940ed422f913e26644ba42238b1a0de210bc435103e10d46b780ff0131065613c85c081ff34bc304405d95ae066c0c48acd1012017456b879f0f42028202ec4b5004a00a4564802b042e2b24014802500ba092c722405d882a396c07f819b1ade062456688211a5e065467181b10a6e34dc21a8cf702b618241e583d5105a1c7422782c51c06131c7278e631cee18c4761819b1ade062467181b1159a065429b83cb104234bc1ea882d024234dc21a8cf702b61824192871d089e0b1470184c70c42105472d84f5044608bc02e8e8305f5085e56882170d1a20e421282988497085c211883881ff066c6b78189159a2084697819519c606c429b8d37086a33dc0ad86090e3a113c1628e03005200941a0866701fe20f202ecef500b903fe284819b1ade062456688211a5e065467181b10a6e34dc21a8cf702b618241e583d5105a2b5c38e844f058a380c2638e45099221545688121064a18845648027004a00ac0b98ef507220ca406486cd04960ab441f80fe87232b447228f1f07ae261c14c40ff872203fa1ebcad305ce3b0c6fc83df07c2393c74183d68703115c2248656855b2664156868107011b4643e80f6829717cc0a544d981221362367c021003e0064165882100b62b2222ace0108a9078616181470a1605fc0f044638e1e118a360c2210c9d13fe4d384fe8d2f380c1ef421b8192032c34b42098a1608220e2cacb0c6a071410d46218fe2188426d468783de14dc672453599ee14d21ebced507ad19d62b1881c8c6339ec73384f390aa13cc310c7d91c29187e1d686fa89a70fd432642b1830e0adc1584383875e0e0a218c83b0e1e10c2166c4490a5a0d54166419f82921b742c5819e8097011c02544a58892122a114cad3094a08a43e841ef83de06043fa86c102b509be269826e8c2f26642ca45e18bc210c2304c84f0b8210bc2f8c2790a7909be17d826f1ced17b640e8615079901b6267806d0d4105060ed8425104e2b24289851d008611f40a084010116107a2b3c567137e02822b3c5670cf107ae0f58acc838f071c2af45b795ae1754343456f8b5a081c367456793de139a24cc7ed093114f66a1881c891b20d43e94489891a2ce424441a1834206043fa86c110ad14d63968cff0fea14dc67288568a0b2b3467184350fc1089e1e0881f086a3392090c2270241062e396818a89e738c43fc44e19c621fea26dce3109e50c963a18324898f1d0c70d44b3898e0c9222ac4c71c3507fe6b281fe885f359431841e783ce34ea0d7c1af1a750f2e0d78d3c871b0e341e543cd871a0f321e0c38d1a7107be0f783c087b307bc1ec41a183420f020cbc51507ea11ca0aac15515a5028e0cb80a285fb0f2417e436181960d821c5c0d10b6d0ca62b38ad685bf1e543c9886485a71e2429e42ad913e188214bc4b315ad09b6074856e845317c456941f984da2b5a0eec6750f2a11020e3c99d10fd003e007861e838b0d24078412189b60482024c1fb00921b4442341218a6a071a005c00b19ca06c40d7812109c20774005812105a6138456a81c503de1d2a0e2cacd1ade061c15d81c519ca06c40d78d3d052e1c1c1c581ef18be07e41148cf708aa0bc20eecd2f1a760f540f7874a838b2b346b782bb055a06ea090c00b19ca06c40d786f903de1d2a005c00b035e07bc1ec400b80161c9c69d84db05a613841ea8d6f038a35bc56a812118de18240f783d8838b2b5415c81c515ae1e5c15c8c7118de20dc4d180bf0d0207bc1ec83290a6e338c2bd84dd0e22154c0ee8616838b06841ec8329085e14dc67181930086144c62f86f70316268c381868109ba154c0a381dd0389048656a82df1a8635446b384df0bda06841ec842f0c122b2c0908c5f03150b7e16f85048e5b06841ec42df8326))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc56941a7959a1c8c1f68aca831f01fc387883501f62b4452186d7034e03cc31b84f5048a2a941c38acb0efa21e417089a9031d03ee568850b05a6166c0828ad715aa1754566882115121b740ef807f0e1e20d413681710bee18b407d861d0482273417e88ab0a610b4e1818ad715aa175422885090a2e2b444cc850b159a031416983f50ca606fc455829f12fe109413a843285a72664082807f08c61c3c41a87ab048a12ac2dd827305a62a4c551887b0f7205b44bf86331312260c175451780fe142c566870f106a2b445698a4301e61b5c13683868a172b544cc8ad708a217542fe88ab12e90fb61f685fc89ef021c0d980eb01c5114e4cc85ba88671d6c1c8432995ae1754194845285ef2b5c2ea8509089610a417b88ab07a20f4c2194341889e11c4250865d068202a21cfc35515ae142418f839f0e5113d65528843133a057c2f044f38bf216ea08acacb0c6a268c45586410dda21dc08a444b84ae2b4c5218ad7043217542848451063e0be45558883089508360d486c1006500c6285814700620832222c999113e261c4bf425795ae11742db41c795ae1644107844482c72a740b141698ad6071a072c0cf01ca0e1a044c6f5153a26641d48a4311060cf4044825702d1138619e83a904ad09ae1358ad489b722ac4ba40bb81762b5a14ec3a90539112e228858b089619f430b442788a2197a1bcc02306f2044c21344d9901a044c1ee44cd88e211fc1e185de866f39141dd8e63066d131e73184c70e560ee432e822b0942125225dc5c10cda0652217c7bd08e1058641a8a4302c10f0e1e18ec2832b06240ca853d085d044e011836d02250cde72283368013266c004416982d228220e2cacb134e071207ec67f01f90a1e4cc82868897112c19644b78d2e0ab21fcc41507f112963688170825704ac3a34337866e035405443bb9c1a0eea19bce4515a2197419b80a99c1a02a21d0c2e71da6177a0e8c3a116c20742137c7bd0a3210e40da844f08e211fc77385e504de177a24ac47108f6145a023c343008e1f3a247c5df08fd0c2677483ce844f1c1418441fd9a5e089c0fe415f81a603a40af42e39dde0b8a242ceef092911fe7778484879f3bbc1e7447b9dda1252238ceed090911b67648ed888733bd425241ed9dea07b217fc2ff096d0fe626d84f687c30f8427042fb87c239420e0c1c11591089e11382fa870f1e0421c420184020fe207fc22701fd04ce0998ad686a30e1c1a841e58baa07920e1c1c3159508562f683c6827b085409e42278302089a202c82d02421012229cad50cbe00943d444438ae21bca21dc9990f7225d21e4c9990b7a185c0b8887b0792047a04bc3d3012d0c26184816c83cb11740f242eb85d61d5a1c7c62d11c50ca60cc865e8303060419441e586aa0e3a07fc0ff03ca07f2184c6ef0611104656b84671736117a140c65d0502104208fc6730fca047a21ccaa50dea20d422944118822152a0f9c1f3098d10763f685dc825b2b4c41a86f5148604b220bc05519c90fe615b80c5087507d631f81f486c721a40f44063828e163403183f90c0d0a7619e829c8053142401441fd9a5e338c0f78d37159a0d8c0fe85c10c7e34bc30485c103eb13040fa43f98b0e051420e8488870f14241aa831b075a0e1a177c2ef15ad0b7e697867100460db41cd81130e0607a20b0cacb02c2171c23642c1856a20d42b384b905be0b021fbc0c70b7507fe43585f103fd0f5e4d2800887770f5c727436f9d9213ca17dc36f07760bec305836287cf136428c83391da90f0e173871a877706541b740a98cba02a420c83f908190a2637a8a430c6a210c14441d995a61bd452181d8873318b43ba41d990a607621b7cd431a9a17041cc860886530f64343432594fa1e1c54d8a6a86170ecc3d942a1959631c4302836284d32a7422141b9890606e20e1c99d0eb1057e4ce815e81472a94051415182a2178a0dcc47f07e5064e46d894280bf2b542ea8ad50326017a099c58b046e1112051c883133217ba03fc07f038604cc0dc807f15aa142441081c30f02114405185d50dfd028e4418999061601544108aa50f020ffc4bf89891232245c1948617147e28e433483e7105e028a0e1c99903861e243c587b912e9070e56a8ad30892142429781c284971f2c3e689428387266456a826907ed03de2c583c280ff2b4403f8acd01ee26644ba40f79156227c157407f80fe0a8407b824b0d96070a150cad30542112456a42a180fe03dc56a866f15a614bc410878d09ea26741fb40f780fe092c07b82a103872b443c681c3063e108c4cc8ad507021424247836f06ba149434c808d07fa17fc34a42a19596092c5698ad1063e01fc3c68ad5070214242aa848f09860dbc11d8325032614bc062842308f60a84266827507750c9603f878d104210e207bc999113e25d203fc24b15a22b542ad84bb0a1210a403f8ad701ee26744ba86ab11521d9c314883681ef2b5c56884510a120c7c34787a880ff267456b84510f0201fc41b84170d6606fc192865f07ea2b4c45588830fae03dc2ac82990cca11c225dc55b113e12ea27fc88309fd156e5658ad704962b542288ad1023a142418f804f0d1e08da28bc44f036906060d08615030113e628c84d905ce3b4a264cec7099113d60c987171021101670684ef080a12ca265c4cb1dd508ae115851689e7) (ReplayFast.packedGroup 6 0x4de0ac885502262142065c0cb026d05a62ab85f702e21bac24c41678dd21fb43ed41238312048a0a2caab154a2a7414b8ad280e301c40a2848882c30a5c55588350bf20fda0a5c951048a24ec49f8465071d050e1ea8404827b2b5c3cb8a9d082104ce56685130a35049616582c30249049e105869d02d5049637f8acc80c3190c017820b00c205ba091cd2f10d607d40ff40ab8e1e1c7428e40778b1a02aa038c07100ed047e56682c3008615da08cc471074211fa08ac999011a10da084c5d10a66073a071c47b0612038a083c3e50d2103960ac80e480d711442848429043e01ac11b40e58bd2170c406872b1cc60392082cad5037e11d41ad834c81cb197407240fd8d7e16d207dcdf9055a07cc731872b0772143421c8341036902761de872b077202741e184c681cb0ee4250822b01c9023604688ab03a9039621c80e4813326644bf408d813203ec046830281f72b4430680270f020fec0764099959602345688ad5004e02645668043106a1e0416786b10d4202ec1218400811b2b540138099159a144c211802701322b3402188350f020b3c40a86b1011a1d32019c0250065039623880e3889e06d204ec5c30e561ef404e85191cc610e440681b506da0344227842b08e1038635e8177014102ee4c581da811b19ac2f5808c813b09bc3de8ee507ce1252046c08d083d021e40c83b5101901b6387883b029501a62138ad480932b54281852108e5009e03480270f1a2b5404383550dfa2b3404e8ad50dfa2b342898187057601b40218087018a108c024409d95a202ec19284570859021e0348a4315aa009c3c68a99050e220c4cc83810a121bf456685d70286038456880e300d2009c37e8ad5159a1e3428485d7028620d44cc888315a2021c14c809c81c70c7c2aa867d013903860828106813b108c0218437063e184c1be88ab05b101a60728069159602fc56a8ad301c6112407081870a26010c15d809d085a216418d83650249027601380e314fa0272072c0270f1a20d42bf406995aa009c07180e1030e144c02182bb0f2201a44d180c50c760ddc2f5868103f6107a071c02701c20aec0218ad50a26061c5688303017e1e3441a857f06ee17ac21181090a2626641ae8437083d021e56a8ad100860aec062813d010e0abc44f81d481c32b3401388210f1a153a024c47d06aa012406d4087847208fa03fc081062a0c32034c89f0f09009e56a80fb004e2b5c2ea8087018a01a4043878109f901a656682bb0086189c0c3835b06b2219c36a8302804f2b5c56a808701f62b4c071835501ca078c07e806915ae2b54228802680d32b343918068804f2b5c07d808715a6038c56a835501ca078c07e8219022a01a441d870f133a067c41080c50baa108c17c85ab0b4a009c2698655032e143c281829f08d607ac39d812301b5009e043807f15a62b5456b85d501c603ec1aa80e5022a03f410c85d901c226743878ad3107617cc1aa8173044a009c31b865506f60d240e886770aae05c42af870c81c303840cc826481c3021c03f870f15a6045456b80fb01c62b541aa80e501fa08642ea85d905f216942d5819f1042108c19781bf089a143c281846b133a1c3c0628ad3107618d444181c5072a0e9c09184a30a9a03840b4817d07de0df2034c0c515aa175415d80430da618ac08f8043133a0d540b982250c6e0e4c1bd811900d1047e11c834c823319dc146411581fa03ec56a80e300a2069a07ec087109a2b4a072c18f1099038e5698ad500fe021c41d80fb15ae18d44d180c51486038c072870f15a601fc52180870c6a0d8413089a310761ddc14388830f721d9c47184d7061e059c09340e5959a0aec02187230a26061c036837706921b6c12a8115080d038e03f8a43010e031431a883b01f6108c2ac816106be0a2437a8651159a1d5426782bb00860424118408781f62b2c072811915ae0cac05f842315aa03f42ea845d03ca0d54296820d0cb6075c5668311060e1ab417c850f0a0620840cf829f010e11ac2d485a301c504660728acb017e03ec2118ad700fe2b542ea825708ba1e0441a811902ea021c11081b305f219fc5558999091a1a9c08f86ef0aea1ee40b68551100a0fd402281bf053e036208cc0e501f604cc56b8ad508ba175408c865e81c7043c071413381ca03ec56a825700fe2b5c22e85d511562d041ad8359047e193c0d481bf0ad20fd428d8781023e26642cd88350e1e1eac2a883c881fb2b5c56a845d0baa0c7c2c585090d4a046432f81bf01fa0f4c257411995ae17540cd8199054e04ca07ecad715aa11742ea835b06b2193c0d481bf09260be2072cad715aa17545698119043203ec565821d01ca01441a685d906aa0b8405f81c907a2139c07e830683930c1456a41a795ae08741a682190baa1b0c00b859280a30144112418f95aa2b5c22883288233039407d82b515a6212c3398aa50dea2b541aa8ad7063e162c2cb839f08a2142414281c9100e1eda072cad302321c640f186f101f62b5c03f8ad314862b540ef84510a12166c07287b7154a220c41a80f30451046603f8acb01f62b5c56a818f034e087404885910d860f4408c41df95aa0bdc44f844a834f26645698a430b36214c42586f50b921ee424386730f6212920c7c1db15a603ec48d8aa506d103ee56b8ad508a2175407d81a715ae2b542ea80fb031e)) (q (ReplayFast.packedGroup 6 0x422007c00f038d009e013868915ad021e04383ba82c7009c1b9416186b21d420a9c62d0db1053e56a807f15a5048e6978122829b33dc33181fc826704cc0da4027804e2b22046c08d159104ce179800f089d01be0378ad6826301bc56b411182222b5a060c0c115ad04b60078160824b2a7456b409d801e0272071c00f01c5039600780e481f7003c07d4115801e1212074c00f0871036600782ee81ab003c14840c38a862b5a02bc00f00ad02e600781f88167003c14b40a5801e0cb204dc00f02a5025e3b88ad6812b003c1414083938a2b5a040c9bb15ad01ee0d881af07aa13fc357407595561a2a037c00f09c20e5a036c8ab09b9017606a80e90399003e0078ad4806f05ac041818a80630ae404280c301b100be72d84150e4900b6037885a80271af4371400f8026003c3cb8a9d0299003e007802d133200bc569845d07fe25d2017cac9153a086c27083a9067a1a8c273836902da19fc0bb800f03b6109448b81c915a2013c41180b8801f00bc2288ac90026003c0628027057216343d181d901662b4416a80910061003e00780c080632b24181866f0e22097c133400f8f2e00bc2288ac9005a1c743878acd022a017403b858d033e082401b803100f6003c0b5403d8e3a1c3c0dd402f807a00bc0368acd0a2600b43b8835d071901b601e801315a61dc441a8797153a26ec37a8ac9024a00bc56680430a2611f40968a43073100f6564802f159a061c01e402f812e20d40368ad100d62b241ce8149041e164404882b900de0204569845b08ba004c54e802d012a1c3c3cb81670dca09ec0178331084601d204bc70f018101d60a482b90122070412c8401047606dc0028074805f01ac1078ad10b22024415c806f00ca108c1e9802f09c9025654e80bf1596070c4ce867b02c604c40a7841d0ec20faa040c8350e1e06ca036c79b15a602cc3cb88350af101a6565883b0fd1016e10383b3075a0642018cac9159a0b0c018401380260d7401680690ee1012628480a4802701b4568804915a62664564801312ae1a52009c06d15a2004c565806b041e012456982b9017e026c04a86c701760d7413a866f08a216342fa84ed00b501b60098acb00922b4c01680971592114418e801113320202009cac908a20ae40248ad3005a0314178801315a22a64180820f005a06fc31d837f05622b34036828503a1004e0248ad3133a004c0088080802700b415c820f00d620040628013033200f2009c013033600f2009c591041e05ac11b801304ba15f2040c4230122164400b808102e60d642a48313110a10244ab84ea807b00b4062803d0a0d049e36787088093012401684d481831e5c41a880e80d70454564406192a2254c0c7404983aa1e8c45382d10092117401688ab06fe0304453860e809300b422e88ab113e01241bf8ac9022a0afc10385ad0b1a173430180610cbe14ac035802501d62b440d380b302d602143b4824e816702cc1fa802d08ba075445585af0b322b345cb820f0e1e163432f80610c9e05d43dc86ef0b3e2a7441a84f281d7108402540c1805a1664566806502ea1ee406040b3805a07544558602814b1634013817d06e617d4422408988ba14241c8407f8e2204ca030c45d005a0d64040807f0c0612a4364403d841e0a9414d81bf15a2049c5648423007a049c17082e50f2e2a7441f829b041e2b2401381bf15a220040b384230392024416a8591054a1c3c321825900c203ac002831900260ff41e08089069a02942ae86e5016500f6566803d008613da059c0b315a5049e0df829b054a2b442c88ac90b66009c21180910cfe072406c80130072049a0dfca9d15920a6c151883f005a114432f81bb037e18ec1fa8acb05ca118c38787ab08a5072604083a2838b0fc44ab849f110a09ca0a6cacb029a09ea0d9c5f9011106b63e187c5128506a61688ad6834f080c1b8410b82161a7a0cfc2b9024904ce13a82d70265065e3cf83fa83230d0c161858500b5063e14a843082af055c1d241818a22064204ac4b9075202520bec2b90902120c18a820b0d7605aa0bccacb18e218140c0417395a208dc2a3417195922b5421a8acd030e0adc0dd414588ae10b20a0c1750f7104ce284826682231e5c54e845e820b290c569845d017e0ae428480030e220e4207ec8530ae901965648ad5060621bc01e806515a2175441a826d056a117423180fd15aa0c0c437803d00ca2b442ea8463041e033c0a2845281fb05c42fb862d0d7e06fc0cc823f0e5102ce38781710bee18b407e81d280cb02cc0328027041e0ae440080910b2200f41818ad5084600e401f834d020a1b0c1a183d106260c340528408820b009c437870f008a083c15c880105aa02fc41a84630f2e2a7406087410dbe05bc0888999000a1b940b885f70c5a1eac24d88cd04d20f12059cad50606009c437803d0e1e0e74032820f0572200416a80910b2202fc2ea80b300720192059c34d04ca0e14211801703322aac05982b3056a118c15f810506ae0efc0df4105807e0ad44cc814908d606b428a8573089a13a43b281050b7a0d9c229851f02e20ff40bc840a80cb024418180bf0572108c06c403d804e0ae41078303017e2b5456680650b2202441db803d113e075201ec0430a26108c11f84130a8a00f2032cad506062b340c382b915a204cc11f8140805f100c01780650c91) (ReplayFast.packedGroup 6 0x261c2948167097e2b241d683b100b6043402182c30b06162405083af01160b6c003816e810f0d5428980870586010c15f8109001a024c04583450a4e0c8416483f30706043c119810303e1021e0358207001a160c13b805b049a024c1a285270fe501ee2ba860e80d335bc6718c7103422b3421a806b1a5e1db40ca40638942146426680e8809b013434b405f830e080202ec159009b1b1c6fc404b9a5e16c40df81951ab2356c29c85db052500de01b80390ea500ee05a80c90c1d00e646b88dd12e900de46c88df12e900ce29a84170341009618d84c30921004e70680e480231744035858d042204fc199804b09e21184023400d80d600345668ad508a22b2403b818a801b004c27f800d15a22b240098ad5006600943638df900aa38346b784151cb6391407f8ec300d634bc7418acb18e21814027872d00c606bc671807b034220b40a1876b05ba1c7c008800d15a200cc56a801300aa01a2008cd430b62317c3b683cd010e04dc00840338026220c4cc800d15a22a941b482bd12a20462012c86f159613fa009c00d15a2004c5698ad500aa14bc22e8999033a37e402f81cf00d634bc1ec81af1ade383456884151cb639147618e8319c607bc1ea8143105a0b743b5871f03021cac2e1815910aa044c0e440139cb6003456884151d063b0c7228ad5002617540358d2f19ee079c1ec85371ade04841ea882d002a0b7438f81810e56170c5648c5f004a00342228ad0804b37e40ac8217038e0eaa00ac4b30d8e37e2009c06b1a5e33dc0f38ad315aa11741e5800d15a2105472d8e4515923b0c74180d91a86004c6fc800b002a35bc26a8e0d04da118c32284ef05ba1c7c0c0872b0b8621543b5882d0d2618fc434801d011100565698ad508ba163410786610e1e00345688ac913320c0c231812d020a16ea009c00d0d8e2b42008c1010131003656a845100762b24035809101fe1634284846908460c7c245813f001a0d54185801115922b5428484290066027c5654011846e03dc058802d04260712006cad508a211a409f831f0a12122c2c6804d1592108c04880ff001a00441ad803908520e241ef80af0025003656a803b001a1744035845108d204fc18f8509091616340268ac908460afc04880ff046e03dc0588025002a084c01b802d00ba00fc08b80d6804b2b24211809115aa1144234813f046e03dc01d831f02d60c34442895704e5003656a845108d204fc56484230122026c56a800d004a059204dc237013603dc00a8359038906b6697856306c500ee564811d00d62b2404880ff007615942d38701035900ee1e983d115aa114401d821110460094399403b959201ac04880ff0b4e094c56a84510b1a142408e84230f6e0c7c1e9823707fa08fc01c87e700760e220d6cad5159214240db811c80bb017456941738d8e0fca07fcac905862b3415c870f059620d440940e399c607bc566815b01c6106c2e084350c21038e6978172810f34bc10a80ff0bd2136404340b78a32038a020caa510a602dc0d680410c5d06b6387883b0602148a0c6c5090c3d046638784bd106902ae055870f0e690266395802f1d86132427c811901d101c6564808501420262031c45100e21164031417d8972157c0be41539486054a0a8c001035a0c5442c412f8122108c1098211047e2cb40278823046e0c4c0e2840882570b2c16183171599049e2c886b882031054080411b828e0b0c1248374821728345418953152205440c640cd8586278c4f283450b9d02862128400811b1c4408d871480e30784564406980ba0cf456a808d08a2163410380710a122b2402981db130e02840ea81770e2622ac03485090d7a0c543a880cd06d501a608580690b1a081c5648163024d01a62c3836a80bb0cf456584dd114e03b42b681db15960a2c44189a3148620ec31a80690de20e2c3af805d02562a44342409595a6290c04a8aab13320f5c44184e712960af408a87470b2a254c097862d0e9e20c412381da839f05fc04e418f8ac2063a0e6c885110612b20e4cc5f19c62b345648d6f011a34bc2e082a1038f1aac0d6c4dd11520642023cad30baa011c56688831332092c0d68578831f26640ed888312ea10ec38583531232063a023c08d15920b0c4cc82070b96174421b805312ea22ac2a98513008e1eb20a5c24b035a203a04ec5131332052a011c09d101a008c1b681ba838717a44068e630cba0cd425080e50a320f0c24780e8811b023444f899912e906067618ad31daa0b9c0c041c19c8e396c17f417399c62b340f7815b02e5055637a8154837f17044288d6f02e220720ddc207044506964cc897483072b2c63886050349004e0098aca82772b34161813b030506de2148236836b2b542ea8ad3041e02ca03cc07915a9069e035819b088202ec370419b80860b0c56880170122108c1db853a832f338c0f741918e0a0aaa0c7caa50dcd062e566811f041104563758883142208142b3860081c711b407181150786132c1e741818a1a10bc07441738b6212ea099c22b08e203a200bc011002e05ca018c03115910456099811505c503a609980e903d9052e26d8476806f1af401b412f825e052a0bec70f044d05b62218ad48197140456a407180e22b2205bc0b70195042e0858ac8828b065c56b4081828a0202019c033159103fe07f814c82cf172c0c0410985da))) (q (q (ReplayFast.packedGroup 6 0x33dc0f38c710a6a0f546b7817110ae048c0ac800b09662b4420a834f15aa1754107800d1d062b4c769833900ba163443881630736396c0118012801f35bc56a85d5001a0ad400783d107a6019432783550621000e6388cf700d6000c5668ce3086a0b14012804d1bf200040018acd086a01ac67b8ce3058a1a5c69781e718e214d41ea882d08aa0f8400584b300963a0c008800d00062b3400a85670e1e290c063804680232b4c76a81010e560ee40318019040e2b5422e804d1bf20004741802f096e391405280110add00667418c5f1daa01346fc80010d2e01ac6978cf703ce14d41ea882d08aa0f84080872b001612cc02583b900c61c3c21a89990c0a350c41a8019019e034c06887ab09f600bc17d81e90ce2356c70687bf0f82064a00cc04d1bf2000434b843518be181467b8d4300d634bc741826d005e1b1400c4025809a37e4000869700d634bc67b81e70a6a0f54416845507c2002c259804b1d06391c25b81f30e560ee45688091002e338c5668c5f0c0a2b5401a8e5b004a00040268df9096e398c302806b1d0619741408e6f1ce2103c117895f03462594054806900d602442c88ad5009a0afc006810900b20b2415a83db0add01a66a181ac804b0094039845d014a00442b740259d0601346fc80010d2e01ac6978cf703ce14d41ea882d08aa0f8425b81f30e56002c259804b077201a4211800d1a860ad42318025086a2b540268df900d634bc0f4863f09be0b7c1a88e0c804b10341168e6f1ce210641938965067600940a98ed501f501ce769806280d300341b780b71daa0ce4099402595aa117402684230b22142418f8351098a14fa00cc1e905f500460268ad50a120afc2118429002208da00ac00d0569000e0268df9001601ac6978cf703ce31c429a83d5105a12cc000800d1d060bd45688e45082a05641a7802506da006419c805d002a383403482f515a2009400c800d0006159c02340699da6396c07240479106290c0068aa50dea028c3254019804a0db4035804d05ea2b4472280011bf234bc67b81e718e214d41ea882d02b2002c2598415069e3a0c76a804715aa006c00c804d0086144c1a38638808f38342f4880d03e61cac1dc802f00c50096035804d05ea2b4472280011bf234bc67b81e718e214d41ea882d02b2002c2598415069e010c56a8513001a009431f84df04f2044c268805d008e38341a38638808f3b54000804d1bf201ac6978cf703ce31c429a83d5105a10547418e5b01c90096035804d05ea2b4472280011bf234bc67b81e718e214d41ea882d02b2002c2598415069e317c3028e8300d22b5417a8ad10a260054023845d00d60b0c2c68147004a06ea034cd43078e0f7425b81f30e560ee402e8ed5005e018a02ec00d097203f402e405f9486003441a8aa501e60454229404795aa003402384510156025202ec00d14860b0202bc04300d60b0c56a80770aed012e1fc81c0800301ac697800100ba3394025827900be35bc2e08ac918be0a82025c00118e2017467281a100d6350c025800100ba33940358d6f00ae05c467b8ac918be060a025c76d0095017e56a80011596017456685d500bd015e02e80bd159a00045658ad51ade015c2ea82e50561017602e800100d22b54006807302fe0ad422e852f013901ce0008c7100ba2b2c56486050111017656a85d5086a0004565800d00d634bc5648c5f057221bc41a81790e1e33dc1d581830312338c39180431a8606fc260805d00ca0ad42cc807080bb2b542ea800d06aa07945698aa501021adc0aa405b95aa0d5428485be80030c0c03c805b159201740398ce303620ae456a8acd0e1e01ac41d899d001a34bc4378cf70a6e01ec6a1867b0b6201f422e8635025212ac21f83e3012602140ad81dd00ca06fc1aa852d09821b1418384fb01e203e400086ef11ae03ba03ec2b5001901ee564805d00b62b544378073159a003415a82890b5a06d203cc05b1592017441d82b915a202442118635133a19ec24e407395aa175410782b10086267418180f50c3610944bd405d90762b2402d899d00e60174564805b00f101ce5668043067e2b4433d8635087e01ca03cc83b133a18d403c8043067e2b4433d843f00e501e6387843500d635bc4ce8ad5001a34bc6718505032a0ad40ad845d0b5a33dc0e6814a80e702ec30d405d907635bc56a8ac900b626746a1867b00e62b340718cf70c6a10fc03c812b0c520f8c048808500ba2b4203cc7950f2603b2039cac900860b0c33d883b00b6267419f8ad10c6a10fc05d80da80bb003415a807902a1016e4ce867b0606039c56480bf12ea1aac454870b032201ec0d38acc80af03146b7404d9332227c4ba4033959a11bc0198646806b1c3c3cc820f104620d440b82cb006900ce0a48072804704241aa806b057e00342c684510bea032c11980eb037216e200ac06b040e15047228e5b15aa144c1aa806b0b1a114403b805b002a14b403e8056802b2b54565806b1a5e31c439681af00660f543918d6f105a181424b800d040e1504003858d0236024c1a5895112aa138c044805d129e021c4f489df150602ac06682c30f5a1054090801505ba33dc1aa8e8315a63b4c0048023009a022c2fb8169000606ec0c681850c461cba045cd6f00d63394162407d82da01f40b940899ade01ac62f814c800f04241aa806b1316) (ReplayFast.packedGroup 5 0x4092401580020a72009c0010185004600084b4801f0004253400d8002119a005c001012d00260008026800f00040d440058002020a001c27d00030c0c0018ad51592002456a8003159221bc6b78e5b000201346fc800d00d634bc741800b082a015470680051c8a003c15a845d088e338c0cb81b1035e0f540a1882d05ba001c39583b90022396c0058415000a391456a8003159221bc02a804d001a0ad422e800f088e065c0358d2f1ade338c0d881af02860b747418df900020f544168e0d040e0ba40ae85ad005607341398955067605ec072818f1da900466a180111daa070c031833706f2071c3b64009959a04ec28982c3008605fc00481bd039612c45aa861880230034143885302f9003e455899912e900164cc8005115625d2002cad51592000c437870f058e2b24005806b15aa0134001812f001e0014211806b0b222b54001886f0e1e023c18a803b01c20232002c1270b2202e4211809113321c3c00682f50802011401f816f000a0c6420489570d3601d428a85f70065003e56a8ac90016000c0978091009e08dc0078ad500060134564800b020e21bc165868d0e1e003402286470e72204a007c06b0b4d002e5648ad50006013c568800d056a002c11b811c8017029c56a400380062b22003cad11c8a05640804003801e002c00380030c6a2b44211806b0122005c41d899d15aa003433d82b5087e11740cd80dd159a1c3c13880df01a9003e0038ad10016000c56a813b0e1e05dc31a8423012220ec4ce81a504fe1ee433b849c80172b5400380170d7a04ec0bb80c5000608d421d4007800620ec00580070c6a2674006867b087e071c05f80650176098a003c00b0e1e2b54001883b133a001c3148975006e00e446a81350f5604e40338245051d001e02d800680172b3402182c315aa04ec001899d001225ec02b87a480132b544558071047d001e001899d15a6002c003868312f6260c41d870f0be600244ce800d0602018412d86a9047a042c3424007801e2b345698003133a2b5402e800712f5003e56980030c6a0984521888303ee0cf2005c00b159a2b4c001883b001a003c56a85d515a60134006835500a2004421e819900910046001815f0081003e032877706460502005cad515a61c8c02e40038006004c5668ce30006003c56884151c8a266456a8d6f0baa083c0b8806b1a5e33dc0f38c710a6a0f540268df9001600047418857024612cc0ac834f0022396c080872b002a000c0078ad10e1e017a00aced5059a02cc7068aab0386118c06885ba802735bc15c8ad50baa003402182b50b32079403880648023000c0078e45000201346fc806b1a5e)) (q (ReplayFast.packedGroup 3 0xbc569844900562664181868100fd00160088005001600245658ad500060e04568859d1592000c0cf88350e1e2b4421185c5029d0016002800b106a1c3c012400b95922b4456a8acd00260e045668ad1001e0fa2004cac915a22b5441d8009159a051c009857b0a390026564870f04fe002441d8ad10b3a024456a86cb0cb2267445586810a120c7c0d582510c7a02b401687990af20e0415382a908f1001656a835d0016005c001800d000a0052005c00315aa0e042848ad30a5e09ac326800a803b008400e831b005100be000806e8057000409e402780020442012c00103662b5a011c0010289006600080c0802f) (q (ReplayFast.packedGroup 2 0x47c0b687210d7d000e006801f003600240008ad315aa005c001802b02ad0036564800900860b0c01e800d0476014c30d80c5003100360008ad315aa0074015400b9592002402182c3010a002c0ba806700a600c4011400b959602840ed4001800204c2004cac9159a1c3c00c80270b420314001819f15aa) (ReplayFast.packedGroup 1 0x2844515922b540008ad3089200241618005007a010c0058003159620ec31a806d09ba1aac0ed80531152001c3d281611036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000088080001400000000000020044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000088080001400000000000020044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000088080001400000000000020044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 154, 156, 175, 183, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000088080001400000000000020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
