import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc9d8c240)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f18d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x610a212422843084)) (.fork (leaf 0x110197) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20238440861)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758af)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d88a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf4de2258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235462895)) (.fork (leaf 0xce18c23827) (leaf 0x10760740c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10616f) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a626c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4e89b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfc5f13e0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3b86f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12589a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c31827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x123816)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc4581300)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef25c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122814)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12223c46889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf75e725a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea35462855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb7d68236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcad8e240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf1ddc256)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xced96242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728e3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4346)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6d66234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d81b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121892)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1be27c4781f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba24c)) (leaf 0x3703e0600b916c2d054038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11f80e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfbdf025c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239434865)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12681c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x79072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf85e925a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x17e2844f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10317b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x120810)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf15db256)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43b839) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb255d2b8)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4778b1)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdf5b736c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x115197) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e82c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xce595242)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11018f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbf57723a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4246)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x10a16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf225c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x130830))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3785f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x16e2644b893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe05b9370)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfb5ef3dc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf7de825a)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcb58f240)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x128820)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c32829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba16c2684b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12581a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0xf61d439863) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf25dd256)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb836e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfadee25c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744a88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de3ac738af)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c437869) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11b806)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f82e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcd593242)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d80a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfbdf03de)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1de3b4758cb)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd159b244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb155b2b4)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224446889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x114a27)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2102202402803004)) (.fork (leaf 0x10d197) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x120890)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7044ec449593ba07b424a423d98b608f462e449589fe13aa242c9db0626290c18743138626276a241c2830a5511fe27389dc88f70b1c160825688e7104420c807b088a0972225c9d90d4a1b6a21fc26b0d0e19fa21bc85b150e2162218c1bb13b110b646488cb04b510864d589dc881b1464271440b912a226c4f4440190c61002204c889110e27a2203c3a3071610161a2834704ad100e10588430803219c13243ff8a320ff604e822487f71a94465867e87f327643728a790dbd0fde080810304b90fd651b874487e7267c4c784ea87e32024406825a87db08b45138228841720fc105884286770cfc19d825687d70b2c193434386860d0412b43c986320c7c12e43c79cfa3a32175c2eb19790f161758cba87770bac65c43b985d632da1dac2eb19690a1e1438bd4875f0a1c5e943ad850e2f421cfc287179d0e761438bcc851b0a345e3437d851a2f121bdc28d17850de61468bc086eb0a345df429b85362ea21b4c29b174d0d8e14d8ba486c30a6c5d1435f85362e821aec00b17310d5e15d8b4286a30aec5a0434f85762cfa1a6c2bb16790d2e1568b2085670acc588433985662c3a15ac2b516050af615a8b0085472bcc15e82a315c90cce15e8ae08657273c3ed432993a617720abc9d102ad024e4e68092864f0e6c1c543258d3e1b8a191c0f713a90c2666787e719a10bae658800119650b9e0db89d8856f27544ed804f062600c407b402793aa03cc01380f88563255c4ec805913b50abe46688cf04b500be178802f05f10aae58c85c716350a6e5ce826b173d0a365dd8bbd02ab1aac0aa89d885172eac50f8bac850f2f2413d8bca82472e245c38a1916b9002e0058b8316e5002e173812305762d1415c8b37056e2c9c1598b17051a0a2c14d82ab055e0a1c0058e8b1d122a9a005c00b15690a1e1438ac2855f0abc56642ab85562b6a14dc29b15d50a2e1458afa851b0ac4584412385760ae415682b3056a2d645ad8b4716922d0c5998b3516522c8c5888b0305d60a8c1468ae315ca2b7c569812315a10bae5798aed01ce2752173c2bb05720ab45b68b6f16ba0b445aa8b43166a2c8458c8a0716350b465ae8b4714262d2215ec2bd159e099c56842bd851a2b4a15dcb3904e62cea15cc2ad056e2c92156c2b905760ab4151828d15ea2bdc5778ae315ca2b7c569812115a10aee15a8b0485730acc58942b7856e0ad41588b06856f0acc58a42b595fa000c57f42b3961609a458642b185160ab457c428b85360a2c574429b85560a6c56c42ab855e0aac56542af855e0ac47448e8715490ac60058ab2855f0a1c56042ad85160a8c573428b85360a2c56b429b85560a6c56442ab85560ab47438e8515450ab60058ab085570a1c55f42a385160a3456a428b85360a2c563429b85360a8c7428e8315410a8e0058aae85370a1c55e428d85162b14146829b1d0239fc54e429b80162aaa146c28715710a2e145828d1d063a0454f428d80162ab2145cabb050f274455b400b939a2aa2004c00914ca002a142c00914c6002a141c00914c2002a13fc00914be002a13ec00914a2002a003c0091476002a002c00513f2001a13dc00513ee001a139c00513ea001a001c00513e6001a000c00113e2000a135c00113de000a134c00113da000a133c00113d6000a132c9d3139e279212ec9d1139a278a12dc9cf13a6278212bc9cd13a2277a126c00b13960022121c9c5001508ee4e1800a844726f4005421d92ca002a10dc7f7000d085e3fa800684231fcc003420b8fe2001a0fcc7ef000d07763f6800683b71fac00341d98fd2001a0ebc7d1000507563e7800283a71f3400141d18f96000a0e7c7c30015070e35b800683571acc00341a38d5e001a0c8c67d0005062e2f480068313179400341878b66000a0c0c5b1000505b62d7800282d7169c00341698b4a001a0b3c5a3000d05962d0800682c7167c00341618b3a001a0afc59b000d05762cc800682b715c400141298ade000a093c56d000504962b58002824715a400141218ace000a08dc0070aca001208cc0070ac60012084c0070ac2001207fc0070abe0012078c0070aba0012077c0070ab60012076c0030ab20002075c0030aae0002074c0030aaa0002072c0030aa6000206fc0030aa2000206ec5490011036e2a3800881b314a400440d78a4e002206ac5250011034e291800881a3148400440cf89720022066c4b70011032e1e48008817b0f1c00440b7857a0012059c2bb000902c615b8004815f0acc00240ad85620012055c2ad000902a61558004814f0a1400040a585060002051c27f0011028613e8008812309ec004408d82da0012043c16b000901f60b4800480f7059c002407982c2001203bc15f000901d60ae800480e7056c002407181660012036c0af000901ae056800480d302ac002406781520012032c0a50009018e051800480c30284002405f80f6000202ec0790001013603b8000809701d4000404580e6000201ec071000100e60368004806301ac002402f80d20012016c067000900ae03280048053018c002402780c20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf141b085db193d0d862ea8cac869b0eec1a685db19390d362ea8caa86730ee419c85db19350ce62ea8ca886670ccc1d682b517660dea199cbd717b90af615e839f06f20d845d842bd97ae2f6a155c34d0b920aac19c82bd066617621e0c9d50782276a144c00105f200bc2c482888adf09a404e856e8aef09a42db85b48ac7276437485b08abf08c409c85810aed157602085a28a4709ac29145438b1e2772275c1470ac5139e48289070abe15721e8c00105260f4414443fb84d60fea23cc62914d618ba142c3a1050a11e42988542815f02bc059841482df09ec2238149038a04ec0b74199833228740cd40fb93ba13ac52784e681ef03dc07d40b584e602d2320c6df13b118fe27589dc89c7138c4ee44ed89da277231ec6e113b118ee37189d88c7300043e9463784fe25a2141c283136d18d600287f88c670a142a145eb84e617aa194c09f0651055e0aa81568b57000414443cb800616aa095c26b025509f613e83ca8c6309ec35d407f84d201fa311c26700650afe00282be8c4309ec0b744bd84fe12f20dcc1b913b101be001806e8c3f09ac33f4281800e0a02186c30d13b5187614289c0862b0c544ed430b8616276a30dc97f13b9002600489c88c3325dc4ee4617930227722a6c97d13b9152e4bc89dc81eb03d44ea40f381e62752272c4e513b90d8e13485b4869f00242a642b586c60d3c5c8812317262dcc5bb8b61056a2d1c3008b48869f0d3c5b942db8f1a152a16ac2d505b6095a30ac9dd135a1c8c2d04613818a030c12b46118f161714315460993b2051c0e281c08127171c049460798161bc4606460588ea12244ab89328c070f6412b40f981f22752192c9d90dd20c922ecc5d915e10d3e1a78b7a8a03140472845f98a02393a155c2ab163917262e48b2c8beb253c4994039808200e4179446f846608c412e829908de0be22f9c2c313b517c6250849113cd17be71589591c5917b609e808d040517a669183211a49179e62d875b18b917966b888691ae5178e17880af05e5177e37e81e504ca1776002825c8bb7325c13c8c948b3331a46358c5b18ba313c51c8c468ae70e245088392893f127c4ed444585f227ec17a440d880a13ba0dfc1bf13b10d761c78a4707110d464ed82c3076e16621a5c29d0a161042196c86510c227a2188c40d13b90b4614c844508290aee14e84fd08210ae624e817508d509e64ea82790f662762156c9d90d52154a14dc31113b50a361ea847508210a2e1338572850f2054408825a81c7348c1968d2480170a2c2ed8287051a0acc5dc829b06a20d2c00582ad05720aec5cc8b9b05a2038c5a48b890c1e2c6a071cb21166a0d745a38b871652038c4ea435d96862cc45a08b5716d22dcc5bf434b86962d441ae812316c90d461ae812306a22da45c0800b1735176e5eb8be085172fd45f985db05162f922edc2b3176a0df41d7836997ae2f7a159c3690bb60d3c5c082b306a22daa2edcb97069e2dec5b9434f85662d9c5b282d1056b0a8c5a642b385460d2c5a942a3869e176c2ee82b3056a176415145dd85562c7a2edc5c9165d17664ea8aed00b62bba2eacca3000e32922e8ccdd000a337a2e7cceb059e33b21dec9d51b560ef46d645479c42122471145018a8e39342808e4a8a8f151c4ee45cb9cda0a1473743579cea002473b435186962d5c1ab85c905722cca1a5c3510b960aac1a545cb96621726594809f1655170e5c38b890cea16f63378264837715e431341b793b206dc03a81ba8b6709cc12e45b18d3e1b822d7c00105920a4c14445ad9bfe113c70045a9927e24c2225c44b04b5169e41e8a8d108916960f389e68b4707940ca45a193ba25dc546897e8b3f09a42ce808300fd1676030806503fd166e038806b03fd13a627489dc8b33276c1e4825d009e12122cbc9dd135623044bb4595917222ec12d446f845e08c411a825d065e11bc4f3459183d207ac12b458d85f200bc20c8411016616322c7c98b116226022c6c07b04b91626055825c8b0f279c136822f045116161d183a50c59160650482028aff04e40e2819c8aef08c409c82048ae30544112446f88de0cc417c456f83d601fa2b6c47707ae10422b5c445088e09722b4c3e907ce095a06cc00501b2035c15f456790862a14422456587920bca2b1c231045501de112822900ee1586119825c8abf19c433989e88abb242c483890512120994335866d13d1156e6ff890d1c011566439887504c9155e1e483128aab07fc50282028aa71b6c4ec4551841620fc14f832a80b7016c4ed424798b6091c62e454f8cee19e44f4454b8e4a1dda261c4c312011526352825a8a8f392c4c88e4c8a8b1e343bb41bd944606f22a0c90f122a27a2296c8c51186096a187c30f13b514ae6088c26846f316c11b8c5c81f703ec4ea452987aa1252293c7e504b5149622a89e68a471a2433f45218d4a23da28ece3504fe38da28dcdff1c02246c48e826481fb03f44ea40f793aa282c07b4515871a29341c4409f813e2752289cd471ab1141e6dc827d1b75134e72b84d28a0b0f5427244f99032208c1c444b5896a3982269c4b51cbd132e483890513d1130e4d389a113d112e61e784b889831c5c33f44bb8a0613a225cc9dd0a32125225bcdff0892380225ace5b05063972253ca4f0721128e393872504b5126646089ab11ed06060c0825a8383)) (q (ReplayFast.packedGroup 6 0xe3c16980c080171d8c330800b17ee0732005c33300150f1e6e388c71b910aae1e3804705551e9e6ce88931b351e9673583568f3f125c23547998c0e2f9201bc03708ee04fc0cb47978fc218e208fc11f11fd1c3e38789d8887f096c29686a7087d1e5602a80370c451e4614f878f8b8a20fa3c2ca6b108d1e0e15385aa82d700ec311416782d6059c31246db8db6276208fc1f911ed021e043825c812b047c04a477f8a3213ba040c09901011ba637482648edf37e4357870b057b382c70684b71bd637ca151cdf31c0d048e151812305791db669687659a02345a0e6cc0b039a30323b1cbad02822eaa3b0c9d90d3e23fc0e1863a8ebf377c6f9475d8fc6099239dc73b13b11d6e1b483ae8eb3276415686a902c11d5e60586fd18191d566198c3a8ea704fc0fe475189fe13ba2accd710ab235ca3a7c13f082d1d2e16c82d304ad1d2660586f718191d1e65f829f19811c2622187088e771aa44ab82ad02c3058431d47398c3e096a397cd691afd0206040807e8e5b35fc6c946cb876e275202bc0570d950aa615485aa8e3b24ec4a089e88e1f255c156470d9bee382a2b9c3b70ae51c2e32b8655096a19641b484d3075d1c2622089e6871f0e3c524838a8e0f30ec62745b98b720d8a382c47705711c0e247846a8e0317143cb86268de3055447b46ef82d6059c31440c1817e030412b46eb88fa010c1784229844e288c11446e78516096a372c47d027e1b940bc81968dcb11f409f82930dc2065a371c2630ef51b860bb82568dbf095c2c886d88dbb04cc0a7812a8db304cc0b8812a8da70bcc51f82f68da324244858264886307240208198837b27640de84308c070f5c30146cf827e121c14e834b14a6103a365c037018205cc31141f783ee07d412b46c980761ada363c2950b551b160a6812a8d870f941f182568d7f121c09f86bb832a28a40cb46b9838a072412e46b7853a121c17846b5808207240cd41d783a6075c47b46b39c061602358cddb1be9197e6ed8dee877337346d083b88ca335dc6c5464f876a359a326cd4d1acd192e6a68d608c9334a469f46478612344a322ccfd1a25175667e8d188b9f17542e7464398c231d22f0cc6118f5177e2c38c4a8bb730dc62545d9986e31421bac375184d00ce0198c028ba32fa460145cb80662ff22e4cbe917f916de2da8e050ca237b22dac5070ca237c2283c5070b6a193c6e745078a0e37722dac5b1077219346d145b18b62192c6c645b18b6219246bc45b1876a191c6b143b5876a19146a743b586f2190c6a043798672176c69543398612174468a430986120ce41bc83b5198d0c261848cfe867316c419c85d9191916c62d185cb18ed168e2c985c918c5164e2c385b71899161e2c385b51871161e1ba85b118510e7651984fb09ea161a1bac35f0b46304a1afc033073a2ffa019c37506be2faa007c00f001a099c02a847b0065163e37b81df0bbd130645a826b0d4a1a2c260454793761dba29fc9bb0bc1147e4dd85928a3b26e43ee43c393722522064c3c30191056628f8158895f14fc257411f8a7e047a151c2a30cbd0af61518b77057a163c5c7437585460dd42a38b788a031474280465b8a3a196a32bc6570cb51abe6fe8e108d5b37ec70846ab9bfa383a34ecdfb1c1d1a5e6ea8de88d2b37546f346919b2e0f12347cd6f1b091a366b68d848d1335bc6c146879ada360a340cd471ab519fe68f8d348cfb348469a467b9a4234da33cc3ad1a110bae64082ea8cef320c175466d98b231b2334cc5718d9199e62c8c6e8ccb30bc621466398623112005c00b183d19860058c1c8cbf2ddc1ba42a38cbe0a8c5a7465f96962d8a1abce6506ad0ebe731835686fb399473443699cc639a2159c2b3180d0cce1598c0480170acc0058c08856b0ccc5f642b38cbe0da41d7837d056a0acc5db465f86662fc232ec33317dd0d5e7338356896b396425a45019c92140232dce470a0117e672285f88cb3390c2fc451d9c3e147232bce1d0a39162670d85888cab38642c445819c2e1602329ce150b0119466ec85078c9e372a1e2cda907890eee6d383ba877b369428383bd1b65141e2838dc08c9f19343278d9f077a36ba327c5071b7919366c4864b9aea19266af86479a96191669e86439a4e176e68885d1861233ea1d6cccd07590e7e665839e86f733241bd45cf998a0de2184c3b50b9e1744661830919a517462e88ce08b9f173c67742eb99260baa1b0cc9106c10d36647834c8bab322c19c43b58bb20ed42ea8c890bb632622eac5d5194d176663985cb98be172662485b7986a16d661285b1981e168e5fd839d86be2f9a1bacb8d05790d7e2c785a3073a0dd45d78b8b06bd168e5eb8bd88b1f2dd42a3cb4b16bd0aae56f82aa878f2b741554357878e0d5c2e58e7286af0d5c73d43c7878e151c2e58e708a8f0d5c73c451d8a3a38cc2a38e288a3b147471e45898b1238c42a38e268b13147471d45818b0238bc2a38e248b03147471c43c5878a0ef46db43c58a0e37121ddc3bb077a36d21ddc5071b850ee61dc83bd1b610ee62838dbe875b0eb41dc830919b50ee62e88ce8875b173c67b439f873e0eb41848cd8875b1744673439f8b9e33d21bdc37b073e0c2466b439f8ba233921bdc5cf19e50de61bc837b061233521bdc5d119c50de62e78cf085d70bac1bc85db19410de62ea8cae86c3) (q (ReplayFast.packedGroup 6 0x26c03245778b9a15da4b3c23102961fd214dc9db062a280414d42a39bbe0a8a4b2c9db094a016418549638bda09724b0c6a70c3d257e4aa845b12651a564ee88b70d2919ae33586710a351a5e643826319090ace34b82b312b63002159c2b31831256e6058c0d17f228bc5fb49599bfe20cc70049558956276a4a9c16904c902860fe80a103fd0f860f483e10f9107ee51881fa893f127c24b88fe817305e405c45298a5227724a8c9db00b20edc18541cb8396071c4f343638b760d8a44bc25d0ac2023c05ac88d112e018405a494d87360a74017494b97ca174460a8c17039a2fdc2e44949874a210a483c2c3120d11c623887028db727644ab86da9287080c034807d0791016e02d89d492531aa44ab88f6924f011c145492185620b9a48fc7d90f09245e20082650fc62172484c3a113cd241e1cd83928d2b204c34a47e198b6094462e47cd9a5a17a43f0469593161a52336c9950505199e336866718b631746298a39188d062e314818b0c4d1a564ee854b1506185a348c6010eed16c634885b0878b0f142d8437b878a1a521a6c34d06f50cce1998c188d2f0acc60d45b18f9a1a5a1dec7cd1bc90ee61de8d771b210eb61dc874705561d8c2d8439f873e1d1c1d68d0a91c70e7c68347cf873e34121dec3bd0f9d0eee6ca83ba8957255c25589d89043121441048d9802a238a43ac7fd10b5204607588748f2b1f5c40840b981721e5236ec29f11b204fc2868410887f05c436e43e381da10fa1a0c3e3068120ce22c883286570a7c19545d18cba174247ac9d5013603e2479c7fd0ff6096a478c9ab0c2d23be4c7854c91db26bc2a648eb8e36152a474c1fb027d239e6c983ba91cb122c31948e38d861e0a363c6c704ad15f62be82f091c3202c4ee48cb8d16187a464c8c113b922fe08f826490eb039440487e510e922f63de82f88c3b266c30e48ad8fc61cec13248ab87b60f7412b48a9876e0e5221fc0e901be1c4c21f489f8d221a521bac1550ac21fd21afc7a90ffa227a07ec35f06ea14ac0e68bf680cb275407c8a0101f9018603080650401229e6bd88a58f9e363c1de48a3804200643bc877704f22a0404d807691431e3443c489f91121dd244ec0210032158404d82289133043c4ea489780d601c4100488d80ce01b410046e98dda1ba2444c7210e3e096a443cb89170e043c4ea487180ce21c2440c9990c3921fe13188798ef22a043bb472d9ad21cb41dd48758b2a1f5c31c46518ca20ee2439cdd71bbd21c603681fe90df222c442419f833e27fc0ce485f8eea29c43be471592ae231449945b98e2a175c2dc485b92ae24aa034c1fd00d2080a42ccc4f18c91586118856089df0cf428184ee90a725444ad832c9037277428c81ed01f5205e40b881b04b50d061a0829105821e0a428c8b10da223fa427c9ab0a8514966ff8e010b5a14923b3cc5b0ece317241cc2f5147a0bca3f5c42d0fd520d623a85649067115c12e891b0ffd00e62f1803904b920c63e68de2905f171c0ff460d8b820992305c60d0c16096a416c723135e260a415c90114f223ea414c04f01ed209e1e482f4904b1e2c2e2862690430c3c189849f0fce23da40ec71b131e260a40ac723135a260a2b2c2c50ac9204614f828c817b02f44f347ff800609923fcc7d71316211a2c6c29d0b191fde3f286388feb08ac50582268fe701644ea47f184be07f23f7c13708211fb645887eb9356260a3f4c32300c603ca0c0c15b03aa06023f0cd0d1a5e33e4322446d93aa03e407b809b009e15aa0f2c46d0e05077e6058c0d03be079412e4107852e0be2082c105020e279a282c9dd09fa14123eec299081d1dfe27f877e8fb709e43d4822a8f0b1e1442047d38bfe1dda3b7c5ef0edd0ad63b18bf913b22f940e682b518023052385c5ef0e1516d63d383c705561d1c3b185b48d231e9c34843b9878e1e9c1dc46b38bde1aca329c5ef0ca5141e3b183c70f4e0aac3a385071be90ef63d383bc8cbb1d8c32e45cf8e8e173a184c7630e8e0aac1848d1886f71d1c1bd439f8e8e0e7a33cc7470cf10cce3b183328fa31d8c15a403385561d8c01942b38ec60aca1dac2ab0e8e1d8c1da8d6086731d8c3a382ab0671191e15587630e8e191a2efc7630556177a2c9c7630556164a1bcc2ab0ec61d1c1bc8d3e8b970aac3b185ca8b470aac3b185a318e90dd63b182ab06e90d7e3b182ab06bd048e3b182ab0245161e3b182ab0b0e3142332c00b0cc9198e00586628c9f1d8c3a382ab0c9d195e2f786568a0317bc280465b8bde196a2c4c5ef0b1119562f786548d2f0f1c34b4695878e1a521ddc7a707750f163d38d9907891f3e1e38dd08f9b0f1c6e947cb8bee17ec12d42af8bee17ec15747c982a204aa016c197005a06723e3c23718d11da649c893d13d11d9e3b4876704c90ab638f872113b21ea435481d704b604a4156427d8f7a09f44f347c58086097c35f478f91161e3a3e1c95712650b2616482cd04ad1f064ee8723135e18623dfc5d310ad0626433818910b11ef618d831d13cd1eee1e482a506291ee614f83590b8e20fa3dbc08b046608123dac9db0bd234c23d9c3c70f4e375c68789db1a06345c6998d451aaa35a46bf8d930776374c6f187ab1bbe37441de8d8f1af635946a88d430f5f17a469647ab8bde37e415e86af0cb61954330c4b50cb2134c3d242d38726) (ReplayFast.packedGroup 6 0x27060b4863c80a700ec02949bd827e13fc208497584da042c47a4917828a04aa48ac6130711243e2ff87808dd70e8c37548778a0a1cdc4e88d0f06f119863e3865b0cc101f609c819f00fa080a42ec93f125902de4608614811b02dc046825c90b70f24369412d825a04aa42ac48705dd1f1e72989b51ca91cde69c880f1a75198e2828c2d0cc5166662a859884ab1804365851484a30954128825c8d8b04d43624541900e222c4214505984207bc61144e9988e314c3e3421793ba13f419e84e482db277429c833d0a09046e3f1892918e2046c1c789dd042e05b40ed84e906921cdc0f7811901fe1f8c41586d1188e375c6ae8d4903ba35cc72a851b1bd6150408d89cd071e27742f9816d042e07744ed84e9069206441db89d485e7010417945418cba0acc6108c2d0cc634e472089dd1b0e3494619823709fe30fc33484e518a60bac1ea8c691c2631f41b0839f0a8208dc32e82b3185a30cc61f8c5318d231f41b08cf90f9d150633e85130d0e227c34e870b1c1637dc41888e71afe35a46aa8d451a62343c68d44e983ba27343c2419187260e944e3416d8fc620ac6ae816d139a0e3c4ee8e41042e352408d8d8703b634940ee8d7303de308472a811901fe146c6f58539149e384c638885b1a72255c4948cf902b624cc6238d0f0e6e182c53e87790f461ec42e2883d1122223c2a0416d939a085c0b681dd09d2096c0c88957023d13a6404878489c7277427484e28f4b106451084148f2f2494709860a8e6f27444de47318746205a305cc330cca08dc33482eb0cf219fc28986870cba0acc6168c3f18a631a463e83610f9e346c6988d451aaa35a46bf88e7078a1a7432b84b50f4a134c32c86551c1637dc41883bd1bae229449f8d7b129635946158d5110b2272c6a1438f842e07744e6880b0f09085e1c782171016185a10bc38f042e255c08c80ff0fc620ac368891b0236077419e89750736276c42e82c307820e4c26c89fb091224ca1c7c11901fe1f8c41586d113ba0a7408d839b09fa0cf410b8957023e0554494891b03ba07bc002838f0be624cc2448419129a133c1ee83db0c16184c4ea460b87220f0442a809f0ac2089a1c7c9dd02360e6c27e833d03de13941ee83db071e184c4ea438f871e276a10bc7e3105611d410b813e8acb0c1417c440980820c7c41c4217823203fc10b41f9808215920b6c1dd02d9046e0ee816d03ba273408c80ff0236182c20481f9100e211c43b89168e5320c46fb41f993ea07e44ee89f30fc620aa305c19112ae047a204c9f5139a07e44ee81dd138207e44fa8957023e1aa40ee87290e6e201c398891513ba0f5423a81dd139a046407f811b0f2e182c48b87e3113620ac368891b121e1de44fd87a3081127064e089f30fc620aa4f9c11901fe1b4448d847513e51cae02382f088131024423472983de1ca4395853f02321f8c403832893eb0774502816d13e928164ab892a8dc305e437042058abe08120fcc1f908ea12244ab893282db1f8c0b64a018c86173a4fec1dd0fc620ac42e88950a8107e60fc87e3105520d612e803f106907e640c861703ba046407f86d103f2246c4fe89fb07aa255c495816d13e927f640c81dd139a1e124fdc29d09fa10624fcc0470c4d27de16287bd13ce123c18a49f592ae23cc0c8811e842f1b4448d829d0a16103a102c56104ba023c10241db83b6085c41549f389fa0a741ea841893e327440ef888701f927be62d824118b921666198237187621624f6c4ff040527ae09f89ea84370f5427f818683bb077410d882a93d7097c3db49e58d7204ec0cd49e3876e02ec1c64817876e02ec1c8463984b6205c31c43298652215a4f0c3490711277e2b0822c93af26f44e8cb470c022d224e7cc3d189e18ca4e6c1d9042220aa4e5cc791a5a0d343b249c98f9e346a4e3c5c5107927163d889e88e9f13f41ea8505146a13b2082c10501ed061e23b874e82db061c0b6885689d3295c27449c38e2e1c6412d424b8792092c3de49c1907a2a2c42049bf827a07fa4dec12316e5245648a882b03ba0a0a1d8c957115e24c20bec8fd150e23fa0bdc17b02fa10121ccc3b107320e324ddc17902ee10124dcc02b00620bd24dbc29905a2288420c4909872e24224d7c78b0eed26a638d8776934f0d346328c788f9b17543e649a58d52240a4cfc135082126662e28998869b1a5c1a643ad8d2e0eb22e7c6970b9d0d8634b83608cef1a5c33b42eb8d2e0baa19cc6970671191e34b864686f31a5c1bc4999931e20fa3b7cdeb077a37dc3b786af1bbe1c2c6eb855b1c15014e06280530c45265668e87b49327277440c8618932322ec465498d827a111c20b475598d216642f3875491a3122446888c7082126164ec869f0de618ea319c23718c913ee27d863292ff23dc54988f892fb1a5c6f585d918ca31e41a68d011a2e34b46a18d511aca35ec45283bd1bee1abc2ed86430b9e1914324864b0ca237846f98e0d0caa140425a875b09a617e4329897b9c0e38242ad8dd70cbd25666ff8e01123a25624bcc98b0fd9038604580e08ba7100448b85d3086d0a36146847500f525de1188202923f080c0ff82630b8e189a03dc07b08311836306840290a3218c48f475d90a21b4434f875d120125c636887e3120125b611987f5114605543b8855292d708d411789e692d3005c00884048b9b)))) (q (q (ReplayFast.packedGroup 6 0xe5c1d08909039609640cf48d18a5630f20d3c8d1125d00964558173090e0f7445582c9034e00941b782f0954324244ff4a9f91be237441f4a9d8a56176a549c20304b222f23a6c9d90f52217c3a68a5d055a24aa05bc0b713b92a3e2fc84d2951b1da44994a8b9a06345a543c5db14012a0e4528d011af6345c6b28a819a5a1d746a847af8f5e1d7245fc759117d29e66058c0d03be09cc37b4a778f52217a53acd65114d0afe63c834c810709741e482be80ff020c03f4a7380820c7c17a4a6f91ce1a744188df714db382c32a866094d312244994a67822e279a17bc2c312121ef417b48bd858622f2532c7e7062513ee13084fa94c70dcc1784a618eda1d724ffc2f913fe0bda3a8c8ab0ea1297e27f813f090e22ac20848bf8ec222fa52ec8c7115e296e24389bc8e1b1a74418870d0b01235646a884694b30f7445582c900a5295622b845904b91a6e35388ca8d071a0c34d861e8d8b07d43624a5184f21dd23f7c4ff0fdd19264cd899713d1191e32385e90c91207646089ab1039293628884f50c7d0846322864883b308440ec88fc915b26cc4ec88ad1251292e1d182f091d727744c788ea8a2b0e3428a894894931f543c2474f93ba0cf43a74a4798b6091462e4a2f8fc628ba004c7b100111596449856513e529060b48624947704bc48b4a39813609724d0c9a10c2d28de09b812a946b08d41178909005d28ce00185608afb15f4313458d87361632518c58513b528be48d88f88f7f270c4d7472190ce1efa1b1c72106c528ae4d189e8944b09cc3684a238d3e24740be4a2183de1dda50fc91b0c69286e2dd88f28f571eac41049d197ee27444ec4a1982c618aa1d9c3b3072e0e3250ac5c5133a130441f87d70f951db668789db19f217a43b645d79116189a0d3c03b02d6069c0cd43638bae0d8a508c2e5033127462e589d0940b10042e0856693ef17fc50a49f39126222c1c649f18b121982024c2f900920bd232cc5010bf219624bcc80b12f12746295879901f91ebe68789db1a06345c3d7412d828a04b24bec13304ad25ee506891990a2183237ec7d7107d1bde37b86fd04c90f8609983e080fb098c3c6807c8fd718b42ba87710c4d094662d825118b91f1e484872a8f6704cc09547ab84e60f22316c7ab0c5a05740b286408f57057c0b486408f4f04fc3a3479793e618aa2c2c565072501260238584806b00d4024479582be18923b7c913123227a23b1ca8910791bae5c388871372097232cc4b509a61d6a311cdeb1be625ea27bc65909a513c64ee84f10a2218fa230c4f109ee279a1f5c50d133a1042059c45b08ba188c09f87470166202c2fb85fb07d61c6c3f543eb88b61174311813f0e8e02cc40585f70bf61fac1f585c10b8e188c22d845d027e202c50881ef08ba116c50b80cd0dd6276a1f5c62308b6117409f880b1422116c22e8623027e1d1c1f580b30bf6128c230860108be202c2ff84ff067a1e5441f889305f20e3418289da87d7188c05985fb09461184300845f101617fc09f845d08b60e2c1f58893107e1f5c4de8a108e8f14344c58410816702cc3c586230e361dda39bc2630eed02ce311880b0165141639b85050f8e1e5a305c7c70e6e1414305470b8a0a27c234bc7c70edd17be3e3873712f903f628289d101f90eb639b89d10a0a0eb22dbc7c70f5516d63e387370f6516063e3870a878f14144e887370d2e16d2155c7370a0a274434b85ef0ec60f1c3d38747055616dc2c045078e6e14144e886970a0d192639b8648861314144e8869706111a0639b86808a271cdc289403393a200ca1dac73713a2141434b83b48673274428283388c8f274428286468bbf274428285de8b272744282859286f3274439b850506f1172e4e885ca8b47274428285a282472744091452b8a0a14aa2c3c50513a2161a332c5050cc9002e282800b185e3112327c7370a0a274434b864e896b1f1c25a44d38f8e134a3aec7371a8511c62828c2c881b141461542858e6e3512059c45d08c2118c22f80b308e2276a059c0b3081a188c09f826303de0a1427f845b08ba2842059c623027e116c22e88c1016610444c589ab13050a1622e845b08c2106c101828501ae1d7424d89da8167143427f854a805f0be401780b30ac11d761178909005e11ba0e3c259038e0672206c40d0b82171c311877703de04fc4ed86eb88ba116c230846308be255415c879f0936276446089ab142213fc4de8a1703fe07f4050875d01ae0984484800308dd1036311813f08ba116c5088623027e118422d86eb08ba285c05989bd14ba22dc27f846308be25544ed879f09360c14180831b063e05f45048155140a1584101812b04b20984206851113ed284646089ab0c2e150c286841093f3284417c46eb85f2224c37589f905e9285e09f84ff0835281e2e2878b13ea058c31349f58f1618444fa84788c47276c50340498092188a276c9dd09da28d42724a1593aa0edc1c445498a9205f2503c46308be1174230845b0f3e27744de88af140d284e1c58a150725284644989f8941f1a7c31e81c302f9283634f890b02f9282e0078404917b242445e4a0983de1dda503c45d08b6117c4ee846312aa04fc27f81ed137a106c272890d02fa05540958405140b003c4ea49fb813603d24fac04713e7224c17849cb826a04aa4e3c9b31251003e01d80c5001d) (q (ReplayFast.packedGroup 6 0x346c6988285188e216463c834d0eda1d746ab86630cce0bac33c867f0d021f0c2438d870c1620bc29a864e844f27643e189551256121c1bb8d87058617a42ad8cf917ca1f44159866308e2275c4a5840d1882199c63882eb0cf22fdc2e48deb0bca384c1418c33046e1d3461d8c4709d2216463e8c7906c20d343e78d010cfa26541428681044e193c6a48d550d1215241d289ff0632343c6ae85051ad239046bf89ab12f2262c1c788e714f20f1452b45498bca33e45f287d10566198c23889d712961034620866718e20bac33c85e912aa0b0c1bb8d8713b2121c3e182830e9a13a463e83610f9e19f4623885918f20d346808995050a1a04113864f1a9235543448c33187607b42a485e515ea35fc6c388e7078a08dc5fb89d70b9227643ab852b0bd233e47098d491a1e35742f7460b8bca1a2411b8c331a1e24a462387e50ab633e46f58e131a9235446b58d7f11ce0f1434e860b0eae14ac2ed86430b9e2b243268d7b114a0ef46fb8e0b0caa198472089ab11ae2402305cd491252311c506855b13ae37ac2f28e1308021fe47208d5d0c151fae44787688c9f0b0c57c422792aa0b0c1bb8d8713b2121c3e182830e9a13ec0f6892b0bca036c527864f074a2bec4ff803b019e0c0418d8319060a12b44b583911a1e12cc06482270fd604a45498e4112f213444b689d48fd7293c0f682c311ae05f40aa86a5018e096c267897b04d216ac4be464f81b633e45f287d10566198c23889d712961034620866718e20bac33c85e912aa0b0c1bb8d8713b2121c3e182830e9a13a463e83610f9e19f4623885918f20d346808995050a1a0411b81ed1866156c5fb85c91bd6179470985490eae14ac2ed86430b9e1f343ae8d570d1220bc6a4864f1aa235ac5648d7f0c9a239c6bd83c5114a1a741de8df71c1619543308e4112f2136426487eb0b8e04fc55688d503fd2a4e62381ed058629cc2f4855b18e2275c67c8deb11ae05f40aa80c71aba25ec2828a1d112e3522113c74d063613ec4b581ed079204e44bd80c702aa235c0be40c78fea089c02680c692f713ec0f68511097e2a4a46ac0cd146920be24384fb03da0b0c539839b0a062bec4ff8047019e0c6c18c896b112e098c50e882f0c4d193e4ec837910ca218446b817d0d4a096c2dd862d0f621e8c3b4454993ae1f0c4aa82c30bd228342ad8cf91bd617947098b09073635244bd898b1c82343c6ae860a86f3159c46a85bb0a910a0e49c893d13b224ac3c587bf13ea26bc4ce8779024a1ec43d1882509ce0cb4447876913461cd414143778bd225544ec8a0d19f22f943e882b30cc611c45ae89d712961034620866718e20bac33c8bf70bca384c43a892b1a1e2ad43fd867f188e13a422587bf18fa3904619885906c207b411b8c790f9e0d3468d876d1a621d741428d570d021a241bc895513b224ac43e8933127224f443a888b058628341c3837106ee2bec4ff8047060e2c140b082790f621e8c58380f286f32c2c07f87570b862dcc1bc8d531ad635fc3274b0b83da2554495893311160b0c5068b09141a1004445839b0ace23542dd817d0d4a23ca584cafb13fe011c5824b07865a027c21b4b058642100431a82730b82062c1e4856704c6157a31ac4010da218d4132444b894625e20b0c7fb13b218b42dd88f308961a940b04b03933a25ea580c7d510892bfe02581fc95fb13fc531c8ab09c90e161c28a6295f725544958487059e0bc2327c5e90c9e35ec1dd83c50d2e0ee46ae83b495f30cf41cd858495ef354c6ae8d6495eb35746b448978abe140c44b4af3815a0c4a578c8d702f922b64ed83c904ba0a8418947618be6121c55b45ed8ec222b2024c13f090e0b0c034840f03fa17b42e383c900911d4e27f875295df22ac2764aed915626f2575c86710892ba629585d895cf177c11b8642920f0cf44834ae59312185a32cc6550ca6196256bc65515ad235646988d490231fec408492993661f9446189288c6b1f8c3ec863495c7252c2064ae19a5e1d7256fc2790ef92b76447861095b70e6c1c84ad99712044c5c34ad78a02194c25a85f906fa134c1ab4ad58c861d5c54e42fb8a1a13f441f42c98086121c1d182c905f52b4e3c587cb0eed299e5c3811514cd049e12d81270aa52ac655885ce95a337fc700851b0b67116422b85b29543010442a46c5878a17ba123c1710d89090613880f2847b0b0c11e824704822a82567c15902ad29b601d82f4848b37dc2db86af1bbe375c2ad8a6c8483316c62e824504820f22566c3bd1bed2ac654e864294af14ac2f74713915e2a7c499469b8e261a6a20ac41514ae103a385cb5d17ca2ac429580050e152b2e45585ae959333e44ed8d0f0bd208423e6ccf90f99286650c8626906724744194aa997ca27645fc81cd15512b1e68b8aaa955f2a544978489155d2b1611b8c64958709ec12e4ac198fa0d8255fc7110f161dea27dc52f074213ea55ec1d10f092aee1e7856b142d27b609f89ec95731ea4444885e956f010c5254ab58ff6220c1af4ab3982a103217ec2fd05e12a564978a95125516562ca893295632d745f2852b01fa1d242e141078632041a557c3cf13791f2609987c88b1f163c6064aad890e285a555cd2d0eb90bf617e82ee865f0cbc4b54aa98b9214aa553c1f103e6095a552ca551c012a8e391885e840307fc50e82008397) (ReplayFast.packedGroup 6 0xb0c5018267024a20941d2837313fe030c18083c90c1205c4202825707b616aa0cfc78b0eed06665b989b30bce075c35085c30b0e319463c834d0eda1d746a88d6b1afe239c41885b71bbe22946bd8d5d1ac905ae6c385e1069a1db43ae8d570d122bd444f8d7f14dd0266448861c80c70b0c2438a730b8a124c2548a5b027e13fc27d840f038e22f406880d708a6114422a825d02fa05540b581ed045208ac04c81a5004a018a0b5c9b30b72149c480416193aa22644fd41578f16220c3fd87fd13861dda030c02f0f8a2554030892a819324a43e540638586296c0cc83dd007627e420282e50b0901864ed802f095a00bc24984a9059e06c40d481b3036a06bc03086010bfe05ac4ea83b70fd20c8c079839507420e5c1bb83130fce271c0f6809d12d608ac28889090396044409c813306f1018601784a9059e06c40d481b3035e0184017849309520b3c0d881a9036606d40d783a1072e0ddc0b081ed12d608ac288813f039501864ff831f0632018c0648157005e0b3c4ff8305060206a40d981b5035e121c0f68afb10fe00ec0cf857f02660f242028a310722275430985ab098e018444680f480c707b42b0822d0456144424384fb0f7a0964140857f00c60f22256c487092612a40d881a9036606bc4aa8a5b027e13fc27d819907ba0f6c0e3840f0076095c45e81f301a2035c22a822b0d5205f20c4c3470311129e3d487110f010e56253838c86f322b412b4161938e0584532437785c628420b0c3b713a9055e4aa8a0d005e12a40d481af10f61fec3fe893310fa121c49c893d0332011c0048157105e0de2004c9b100110326167816112aa220c43d80c9104a0e6c0238afa82c3058430089d5076e031c50a8373874a129c4f9416192aa1e2c01784870f8627d449e81610ef1062620288ab048d05863d886d509ce05f20abc401065a1e1c3388628805f1d845fb8cf90bca2f943e882b308e2198c4aa89d7129617242068c410cce055c52e802e82af27744d588c1103a121c2a185a10c2e24ac3e08dd703de1c94393850d059e23cc62384e9027e103c42c867713b6343c63f86790bd20d8433f87cf1a3634c4142868113b629cc6c3813f046e30cc71f89d91bd6384c6388c79069a1db43ae8d570d12227c0ab80cd12aa036c2568a35095e080c29e82610a75055e57a8d7f11ce20c434b8df7114a1abc6bd858115ee382c5648ad115aa173a024c9f905e900be4ed802f13aa17fc1db82c30c02121c02483a5094e1592024c9d90f86121c67c8be50fa20acc331847113ae252c2068c410cce31c4175867917ee17240178b730e1630f42cc8c7d06c21f3c2f4867d0c0217fc16189d5076e031c6a485130bca255470982370e9a311c4e78c79069a34044ca82851aaa055c2ff8d871a9228546aa8c330bb6190c2e787cd0eba182c02441578d12296c09f84ff07ba103c0ab89f709be0ddc3b6875c82b325d44ea4157819a07b44aa80db099e28d425687f5096201e456740c7867a2b6a024c7cb0d4a2bc2017c9db018e00bc52d83dd0586222c1d28afb13fe00ec1828a5f080a0e4406189d4805f25544ec80c7090e13fc09f840f1446296c1ee81ed058614142a4815701ba00bc2f28cf917ca1f44159866308e2275c4a5840d1882199c63882eb0cf217a43a684e918fa0d843e7867d1a1e346c69882850d020b0c2828d491aaa1a246eb8c4713b2121c27f813f081e288c2a4885918f20d343b6875d1aa235ac6bf837b186630ec11b8bf70b92384c0ac87570a56176c32185cf159219346bd83bb031213fc09f81ed13b224ac43a87fb06ce0dac1b9816109c609e425189d50e6e01240fe867501ee019402a803d14bd06266c38d5d0bdd056663889d71296103442c8c79069a1db43ae8d51090e0b0c5398dd71bd617947098ad10d3a056424384ff027e103c51181ed12560b0c539887510fa1fec1b584e31356128c39b804913da1584002818904c905666c388e7106237dc70586550a0212d43ad84d30bf2194c7038df31bbe22946bd8d5d1ac900be57d89ff005e00ec18281ff14be1014022839481bb033424384fb03da0b0c06e8511146a22f412c89ec82af03341ee848709f607b416189d912aa036c26784ad146a12c40ac89ed04c609643bc88bd0fb6114c0ab45498b8a26bc503873d0805141624384ff027e103c0f6839b0d921adc0178a5f008e022441281fe818f031c4ed44b391be23743c242839ad60a0a197c32f0ac10e3e2b0820086ef39046c38af51aa20a0e6bf88e7078a1a5c113c8a51af6058e6ae8d648193209430881631605031e1bb8d87058617a42ad8cf917ca1f44159866308e2275c4a5840d1882199c63882eb0cf22fdc2e489d91bd617944aa8e13090e24ac3e182270fca24a40e88c4709d2343c63e867f06c21f3c68d8d31050a1a040638939127a17143c589f5133a1de43d887a309ce0cb4480884913461faa063cc3310b208dc61d8c79069a1db43ae8d570d120a0c1d289ff06320e3c16189d9090e29cc4ff83190ac20c140678afb007617944aa892b1a1e24a40f687c31b0e036c52784ad072212cc0648a931c8226ac26881d702aa031a1c7c64f15ea35246bf88e71aba0f1428285ef1c8214ac4d5897913160e3c53c42838bd225546878cf913ae252c2068be50fa20acc2388c41125213a463e83610f9e))) (q (ReplayFast.packedGroup 6 0xe5c4b5814b09b227543fa841f15590fb608480ef0c190d9600389db094a27643d481ed10be1c8c0a543638bee0d8a182c2c3060a0d944ff414b879e2ab427f841d01f5028e2438a73014503661e78a5a817b163c60540a3827e13fc0348aba8107302c37b8c0c80db27542488a43094212ac1ff809d091a107c0a583ed00ca010403680a30792097404189ff01b202f2246c9d504d20ffc04e859502960fb4032848d00da209a282c40506b913ee1a2878289c7099420085ea86e7222c1b944d7918a1c5c341439f8cee0e7a175c2eb073d134e33b8678898f0bac33c437d896a0df21b4c4b506d10a16142868089630a146ab4471850a3552199c33308e10ace159847086c331fc1b0440d982e1032257c60113ed12b657289dc891707a43e44451949a277212ac5ff04a90fd64ed83c10fe60c3a1afc7fb06bd0f0e00888d8872b0b3c40040998f360262123c3dd048d0de645a869a86ef122c27d434d8912257a17bc71f116a1a9c291408d80b6274c2c5407180e2023215acae70b9d0a8652880f2820727540818828850727643d18984847b027412b4229936617b20e5c76f1c0106d60278113064506c64ee81ed03122bf20d7c4ff09c906b61318068819b0a842d54007800e230452e89dc805f0454230400793b6001c4ee89ab0a86121c475813f0c2e143420780cd005e1f042d081ef12aa12a4495813f090e0b3c5398a350406096413088bd01a2114422982290b3a09720d4c189004b0b34012419f811215ba0ccc0c300ff025c03f416b912222020abce41050503760b9817104ad02462d185ce800f001c02189db0746121c17e406185860e8c3988053949e278a003c955000e24aa012c17300a5001e4ed82c3005e255400380910c0217fc4ea83b7004a179468789db0bd233e45f287d10566198c2388061056a1034620866713ae2aa461e85990cee19e433f8007186617645628c7f06c21f3c68d8d31050a1a0404886010bfe0b0c4ea83b7018e35246aa86891b0e00bc24984a91bd625542ad80dd012225540ad88d712650376623823d0bb635742f08d69069a35fc3b688e70eba0f1434e8933090e0662012ca5b01ba121c09f84ff02ae135c0ad8a73081e293c012845708b2167c12e415b936605f448086a70fca1f2a048c9db000e00bc24984a90122156c6f585e51a1e276c2f48cf917ca1f44159866308e2018415a840d1882199c4eb8aa9187a166433b86790cfe001c61985d9158a31fc1b087cf1a3634c41428681005e124c254815b047a311c2ed85e1069a1db43ae8d570d1205ac57a8d7f1b0e239c1e2869d12aa121c499819913a9024604880dd890e13fc09f840f09f60b0c5398493095207b406e8a3513da08a412c859d117a035e229845104b9024624384ff027e103c27d887f0d7e00ec52f81f313da07f406b803d008a22f4051809100c9066627d89db058629cc6c381ed092612a411e855b140637ac4aa8e13076e35740cc8d531592173c6388642833335946bd88a5077a37dc70586550cc239044d588d702fa24040aa87e706260cbc4f687f504b2144445e416b93b6001c01784930952255443d8487105e13ec0f68713027e13fc2e381ff014208d445e415b92aa00bc4ed84a90926001c4d982c31406121c499887f14e613ec4ea83b711ae24043f3831303da0cbc4f6415787ba0f6c3098389068e10140b98a5880c71e4c3c384ca800f276c1618d0f0bd233e45f287d10566198c2388061056a1034620866713ae2aa461e85990cee19e433f802f092612a45018deb0bca384c40e8e4102ae018c30089d5076e031c6a48513000e375c2438a73033e276c161802f140612a4249815700c6001c6eb8d0f0bd233e45f287d10566198c2388061056a1034620866716ba275c5548c3d0b3219dc33c867f0c0227541db80c71a92144c1b98b731b0e2fe40e685e512aa179c0cc89db058618044ea83b7018e0dcc38889b30c021714499815b03a2075c42286a1080219d40b5832283332e242c38c6518fe0d843e78d1b1a620a146aa8689113e375c6a48d87103a39042e281cd0bca2f94709893302b60744422886318e206620cfcc4704e2273c3f480f3038e02740da8a5b027e00920b5c27910bd056e243815b0b8a1f2c40086a7100605f41e1851d043a251c4cd8550800f276c161860113aa0edc1b980c702b61e2c2e2899d0ace20fc43388650fae1f2c4e1880111961a2c34d8683100a05543a283f50802151c0f687f501ee1dac2888675000e189402387c709160bda031c157103a018401789551c2606bc0d889db0586121c5398a0313ea17945fc8b5d13ae2aa45f287d1056611c415a840d188230f42cc878b1c82311c24984a9047a273c68785e919f2198c33386770cf219fc63f83610f9e346c69882850d0227541db827102c2071c5b98dd7039a37ac510819f0e2e05ac0d485df170e04fc27f84fb00c6045408b840f035a22f44b580d10455071e5528dfe836b361c4ed85e91a1e33e463f83610f9e346c69882851aaa1a2444f869d0b02382c6fb883111ce2bd46bf41b3922638020d8c78b0e221dda0d7c02f13aa09c44ed83b700c2055c3c582c3140625542438933144227d449c893d02c2067c38c87170352096c00087e511ae05f448081551362268c2a780f70c2605c409a83dd025506a613889db076e) (q (ReplayFast.packedGroup 6 0x1b4413288138fc620aa1a5c13f0695200e020880285fb259c37982fd06a10d2e243834a89cb07bc286896f09c92006400837f070e204c4ee84ff09d9204e3fe87fb0c02204a40dc91311fd204e16d84a30c9d20063fd87fd1002128c2c24803863e1b4a400c9dd07ba0f6c30989d48ff3255449947f387920c564ed831314060c523f8c71b135d0a5628582950ad91fae7038e3f13e11f6e29c83d50e0907ae04481eb03f90b5611881c50c4105be118816e81ff21a46b94087823203fc4ab897080fb1e3403e82d4805b00b404341ff93aa0edc02c87e8811f023c0ff47cd83da25ac1014609876e18223bac77914fa1dd23adc75b125d093e12787c9945206e23e0c6010bfe0e42321c9dd1032190c54b87c08b6f38fc1de85ef10e616da1e8c2a707a11f1e1e480d30f37023c100416382c636023c1cab30c0e2b8a290c8c512ae14823aac86b10da27a2359c8af0ea91ac618f8aa087f71c941fd45e184ba0a6423944318cbe1aca19bca8f0ec21ac42f08652866309c42d142a587922082024c4450091033e1188233019e0cc419b825c8537276c4b3825d07920a9414d41f988fa006400d81f885ab10c412e40b985aa02e23c0c8190fd91dbe3d187b106591db612c82028e731a9439c476b84be158405a81390aa915b609f856c8ec337ac6f08df30c46383456b46c58d8a27723aec9db12aa0ac41858a4506191d6e54c892c8eab255c499474d918e255c49545cf8cba27645fc8c010b9d1d0661d84e918aa1d52315c5c5111618aa1adc6010711017614e835a809b013402e83888cc31954330424193ba13fc1e784e48123311c04841cb839637fa04ec9d5013a0902106c0850d410826106820901e51cc604f80f28e43098c474419784c604fc0cb471383de1c6c100470b93ba20642cb46fb93aa016407b46f793ba26ac4c9403784be00da1dacc33188e08dc1da46f59866311c11b8a868de7006400d801d06a11bc6370847d08d51b1628c847e8d7f04f422384128d4f165405a46a1827e1fc2331c9dd085a198a34dc893142515ce29c857280f701ec2084699861e02ac18545858f1a161234bc7e70615093e13c824e8d1710142cf436f90260dba342c5130d0d1a0e4a2816a8d03275413881ed113a026c28880f50216279a21dc43b1bd5034e18c831f01a50e2e1528319062d02e605c8256849303041c540d381a6092233ec517077e0d3a25dc8b3097519e64d987208cef1f9c4a8454d93ba1c6c4c7854c816b158405a825c842b083c10a82028cc726ac2d0464f8f1a1872321c9dd0e4623b230ec7cb0eed0ff613883fc8c2f0144187460b9592354a304c613072117e64ee871b11dd17be4ee880b109d17b613c80648bd72b7c07945e7927624da2f0c4b71c0d08e611c87bc84a721143a08846849f055436a82e681a7094c127825c81a3034406986208bbf07c421f45cf839a2aca2b9c2d70ae517364ce87908b7323cc44240b5811602d22d5c13d04b90ae623e82b88b47275408085cc8b2b08c42ca41b3836637fa2cfc3b71229165609e85548b1f22dc416454d8a9a2a6c2a5458b93aa040447a45878f1616162ff8776822731941b040d797122e1c08980d68b03231c49540d7910e035c29e457f920229ec47e448d8f9e1232295c4711ad235fc295456f9a620a122b2ca010bce052a0d3c1a712550b1e1638a6c8aa3276c68785e9158d153e20086fb065915263d4854886fb0df41ab45498f16243a2a3c7e70de1150e286898f09d901b6059806c89df07b4277453d94ce2e2229dcd7b077514ae47386c48a4f02ec454451d91c6346a140c26d0501143e30988a889f71704575436f93160dba27acb890a9e2e1a1f0c17707c112ee3eb87f6875f1aa408f436986d20eba255c6f30dea27a2250c2c31151124609185c8891b346c214cd3108e1107e19e839b14250546202831081470cf425d406d891a22dc00389db090e1244250898b105a14641bb81ed095601b421487f513a901b64ed8007091a262c45b882d094212442438377095607b428c89d50fea0544051800713b607b4246898b116e20b428c848713aa259c1db82c309f60ddc25084910c2601b41d9896b0fea107c50b44ab846a08bc45e406d93aa255454a8a430ffa1fec251885f04f201b412b80550fd2155a246c225000d107645d871f0d0a1a6430f43ff87760f12051c45f01450e066f08df31c1a1954280837d06ae2a3c32984b71c0d0dbe4588814866b2b44705432f9ad635fa0f0cc0b03c23032112c3cf09fe206a0a5cc330b2608dc50040db8e2229da06ac50f09ea03ea051c0070296028c1c0836f13fe1e2c30087770ef207bc38d871104f214641c08a4f0a5e036c4ed83c30632275406180c50496184c361815101f6089406a809b0f7a08e41a840cf92d60cd419740a3814607b4003851912aa2abc167814b06de27fc0678a4f0a5e036c4ed83c3063e0cbc4ea824b8c2605443fa40a38296180443f8955000e2abc16789db03da028a124c24b04921ef21b2c02105fb026c03b42a1827e104211ec5ff0ffa1fec3df414b86ca07b40038519149e14bc06d89db09220b0c18283ff12aa276c55783050586293c1e1849103da146429780db06e21ff43fd89ff063e0cbc0a582c313fe0c1c2ff84a513b2121c251885f05fa0a843ed8151007608f44ea43ff8722) (ReplayFast.packedGroup 6 0x9542f2834709c213546a483b70c0213e40d585f70bf610b45b98d871aba26ac4ab861b102a260c6198cf9188e13a43b98237187617a424384d310b231c42a9836102aa1fd442482330ac2384c00282991a1e170c55d89d107f5024e2b285ff058612bc1a384e1099a137c30089d5076e0e34449825509f206ac2fb85fb085a26ac07b861b027e21c41f6861b13aa0edc07b813f10e2032c449898b0c3e070c13c80af0802000c33a841905321584100876d0126025408e40af886e215c16c87e7069a0c4c15b86d9015e0e3a1f6c3ed1306128c243844712321f5c001883f0b8e0804118856107920a6437f80ad1559111e3f28419082e0b7c223883311dd0e3e2e3838e8c3f1a5c0e144198a56187c20c89b900f62bcc12e461f869a0c3a295c3c905c601ea24fc475051a209a1fdc7cf0cf6144c3438d1b1a6214aa0e1c96f10bd06ae16189ab093e13fc13d85ff13aa0edc2fb85fb085a18041c684af09be138430d81ab038609ec4ea83b7085a016413887e907f61f941e4861711dd0fee12d826b080a00920e1c9d910da1a7c4ab848911fe240c37987e504b6112c13583fb0bc210140a0887100aa03da0d5c27b085a27540d581a30386016413887e90c3e1f941e4861710d1187e12d84a30c3d070e0d181ab123a242c21689d9116a21b44ab83fb0912070c12d841900b61c140eb486990d20c3a382c2df0909127e2fb85fb085a26ac16b83d5095e1c142668969068e2764474869f1216127c3ff48e991d2247423b813f082d23a61ea82d70e0a276434f842d093e1ffa46ec89d0c2d1ffe23b86e108d51fbe0f685948b6716cc13247ed8ca20cda2b2c56513b50efe46e87ec84ef09dc1df88e88acb27542ff80608a430f743f740918aca0242224c6a512ae148448183cf0891136e3ff8560871b0e4426d838c8beb275402c809c8bbb24ec2fa4507910e2b642ee85c2866f375c6ef82bd0caa140419b837c878f141c1e38e0892db25542bf44498892105a016c96d005921263708848886310c4547496d8162104219dc6010ef100c60e689d8805300a401880f6864f277427f83cf03da1b12006c013001a0cec193464595c2343c3224447890a111c1e4495f853e0aa2450c015114124160f98aa711430a4c52f4637920a18da3d9c3e90f651f262ff88a0886717fc41242e78f920b9a0dec42b03790c2e68789db0bd219fa0dec433061502ae4aa8957056206f418589d9061e02ac35c495d8736143a2b8c5190ae11b662d38843053e1e9a080c9db076e1b62070c10101c1178e021847d07460b2c2f1495393b22fdc303892085db1d0456042e985da0ba420845d78bfe175a0e1c1c3034618f23c9c9d10bb506fe0df89d88eab1e1c3c989e88987132c26146398fca18e22efc7551ae10f961f285de8cf719ec6878d1a8b93275c2e4494b929621124a8c29f1089252e14f83ea928f14bc29a89e68a0b009428249458bfe26ba498c95714d118ce31982be90df201c437492f910e2b6456185c29243300455949178746092248ac8f30a5a22d247dc9ab1016260a47cc8fb153223e2489cc5318d1243e4e88a868dff276c189830d12aa1ed237ccc0b181a1be437f89e891fb22bc4ab88fe8287050c0e048f192ae2692472c93f1265232e49f89328f6b0b3c1628a94837f051c0e281be8c3318644ee46539a1e238c68d867b0f6a144c2388d690d1e227c34e8d7f11ce20c46fb8e0b0caa14041b48a8f0ca6381c6f98ddf114a35ec4658d648abf157c23e81f9020e097236cc9db054e25920b5c79302d5053e4ec814f094a0b9a284c50911c905460a889dc829b053436c48ed893623b230bc9db0792129430b87ba91df0c3c4aa890091db145c1a748e989520d3a37bc9dd0e4a1bda46cc9dd0e4e1c2a465cd0111951b3634986cc91ab255449048cb8aa235423aac7551ae522ee4ab8a0c827b04f44bb47f393b60b0c3f948b592ae24aa459c48908ea24ca31fc9b5135618fa456c3ab00861ada446c475093a11aa3cbc7830f2d221623a80b308d50a3e14780cc835f202c40781ae908f27744608846910704c448b42bb89fa0aec14e890d08350a2e3fe828a85bb0f7c16e488188fa0b142044767948e1d9a2b6c2930ad921f62e2804890e71e2c4e187768ecf1d9c00189ef04b91bb64ec86ed0b0618f20dfc9d9037e280c0e0486b88ea255c435486d9182255c499486b891224c2188c1ef0e360c4216ec47d058a1e7a01ac2dd006921a64aa88f6909f0fa4202484984ae180c4e547bb8f760972192c9d912ae0c9240ec29f09f518664d5884714fe1862335c66b03951e7623c818b12a51e0e023862e811f142c04746bf931a28fc35f41af835e2772141c325050627123bfc949053e0bc2395c2c50e550cce1998c0b05661f445f28a2d181901f63c5807c8e73037c39c473183da1dfa198c33113a91c863c58720832f1e340cb42b9858a0ae2051c0a313b91526388854880132574004438187021d8206ac0d513b90fb608c83ec8c37202c40e454b93ba186c548854a87a326044ee42c185820f4234bc2790e610b661e0869680af0b6402b46838f3a1a0a112c22513b90d8e406836281ff03fc6b845cf8f06173a364c39b0d91211e47889dc905f14e4165841e905b007400c81de803f008c00f81de805b105c016819c80bf011402f82009053))))) (q (q (q (ReplayFast.packedGroup 6 0x8c44df402b805600142f740ab84661e6a015c7250f961f944ed87250f96207c00089d5055e00ac300871b03de26ac10480ab053203e40f7871b027e0abc39287cb103e26ac104802b0e4618042ff800113b602ac14c85610aaa2d746388c3316e60adc15982a1158233e468789c90bd20a746a48429000a199415f839f0a5615bc4ea83b71b0e08dc6238e1310da04c46eb85e513b617a4391871b18662dcc15b82b30542199415f8c7115820e7c67c852b1a1e27242b784290d12227c0028e3f027e1dcc3008237188e07bc443887100661bec07b812300b630ec1fc8c4f0d7a269c5f284bb140235742da413184ba06fc53089a7189e30ec0b784991056009405086b9028e095c22c81310c4106fe6eb85e50d12227c6a88d6b1afe239c2db88a51af635746b240f993b209c405081ff01ba06fc12e40ab858627541db813f090e10442078a5301f227541db8271014207fc06e8a550156240207cc9d91056295422a844f02b2026c034887101f2098413a88bc82df11142238be502de254a24ccbf70b9d11c623880e39a1e345a015c7230e3630cc24c8bf706660a8433282bf18e22b041cf882d0bfe361c3008237188e1c9415787cb13aa2dcc40f8ad90b9e276c687830b1876038c382804f076e313c5ae80f70052269c2e5802b0a3a2a742b78a010f5e164c4ed83b7009e27647098ac905861bcc6a9830f062635ac4aa834d0f861f9c4d580050d1e240441c884701fe35244698d7f0c9a375c1bd88e71af622942db44998036006400186010e4a276c02882af0f96275440f8271076e009c014809f05861bcc3f9830f0fce25544d5849910ae24040d184008e0b27541db81028dff11d432746f58ffa249a12ac31904a90bd63de82f48c9f0c6414c82f483bb07744e6884481d703a407587270c9d04062438838802f276c00b80150e96040236fc2790ef10a1e14385668db7098c12f8626821b071c0868524888f111c559840d12b61722173c2e713b11b6616189da8d2f14e4472467b800a26a232ec5110a2e1ef201fc03f0da5187e5748237134d058e6b4868f113e058c6b288e7048a229407f8d7a8c1f2acc0e64245877a091224ec955093a24ca2f8c98b101620522b8c99d1081153e02c855289572194255854e83eb07d42b841bb8f961e340dd412382461e6455944d589aa13a22edc5c915391766033825c8827105c51f841288e7071c355865706fa13dc32a8e0b1bee37ac1e784728ba3311c11b8c4f0225048e0918ab3081a256c24845cf856e3004206895317ca1242018c44911a22f94303803085db199417642eb899a135433384e905d500ce15b803288e334cc23844b19a6612c2142cd330509164e69884b086730ce4570457791c619ea2b2c8e31a3914ae3e7867a89f31f3c68e4333866630fa270c3331881002e199800a85670acc61f44d585663102266c2b3001503f607e85d8897703f42ed444981fa30f2223c9d70ba111164eb865c8247048c2e842838506276221bc7bb13b5106616f852a87f70b1444643ed81da1ce2057c957015d0efe0bb87b2871f22dc465438d879e1cc21bac80d0aed0476061811c83d30044450414d83d2053201ac0c500690d8640484ba85db199c17642eb95820baa176c2ed05d50afe62382370cd1068601c813f03410ade091865c8543311c11b891284ab0a64222424f89260c3a104c50d09fe0f420e1c8c110e906ae4798936833f00a412e40918b26024208ec33f033d02864ea83b70be9001600289da80ef05743ca40058bfe001453885fb0142128c3be82790c0226ac2fb853909ba136426884c900ee27644ea83b704b609ac012844b114217d412b40af856225544ec81b91452235204bc9d904f20554127407784b609ac25189d5076e10b4161886d12ae032c39c86a5071a12240a088930736202c4c1844b0f4e1b7420b844905260b7c14c84fb0fce0bf418982b702fa015403b8833012e095a050c5650bfe001429c8601135617dc2fd842d09b2132405789d913aa0edc161838d07361794449881f116a07444cc84fb10da12244ab87e509ba2d746ae813f014209e43b983bf082e047420b87e510e2111c419804f0ad6240208ec46d11ea0472050c5ff0c0227541db838d073604fc6c38d490bd2343c67c8c7113ae19741598bf71802173c6208893133230cc3a08ac10f9e346c69884711ad235fc473853913b2032c6238859057e29846a88d651af622941de800b0cce131c33f85130d0e0f141cb8e130a5e14d426484dd16e629c43be81c3107e171c307871301422e241188235046614944e886ab0dea2b2432586511bc237e43b085f10de61eea08ec8331055032e3d48aa2815f27541db86fb015e275402c881f00020edc161838d11260e6c012897913161f5c41f85c70bea1b7c1048712815f275402c83b704e21fa4057881f053e1fdc167838d112628f424384fb027e111a057c48705410256123874a81270b0c06340058bfe27541db85f70bf626ac30082c304aa13e41c684af09be1354266896909c2024c02d804f00b201543458005026e262c135825b0fca2764449842d0c0a1d1c20b829f053213ec04a82790f520bf403b882b013620ca04ac70f06ea1b6a002c56516ba275c32e82b300162754049805917ee30042e78c410cce17fc16184af12d201544ec804f00b6) (ReplayFast.packedGroup 6 0x3060f883be817f111c22440818102186c4ee4081817e276c52783a30586015c02180c10872183c36981f701020f2409d84ff04be02141188206817f276c0c48057048e0e8c1fd824905a602fc1ed85af05fe091c36c82c90526245a307c2470872095a019c0331565182e4ab893282a7275413883b700b2054a060c24708720302029c053102d17ae28986888bcf0b0c56d44b1890e193c25845bd881616e22a5c2df062d10ce445843284ef14d428b82768a3f277419e862489c723042f344b193ca097224eccf90ec908e611c83c888e70e842978392875f255c1d740e381c612c20b8cb890cea2e1a0a1c1710285119e38b858687ff13fc1ff85e080a30f24028825c8873010c24382931495101e09c86ba87ff13fc4c643df99f2189a1ddc8e71c821c32124c3a3080a09221d5c94f127218da1c8c93f07210e5602183ab053a22b4522885487231e2436642498db209221c1c02508090d96202838c860b1b4447842af95d207220cfc9db13aa0edc138809502a50236046861b13b902363c5819f0e3202342fb877a8487009404e419f84861e2c04682af048a14e42e2819f00b6276c16187790efa18042fd87cb13aa14b41f88061076e09c41b980f701e607fc03b809f060a276c13d83c9061e255449581d10e7a20fa182c5c50802100c42287330faa16f427142b7988e1992157c2af13aa276c16184af03510abe0468774807f0b0c18f803e8313015c0c4409d848e027412b4243811a0abc12189d50c02067c04989da855f277438d885e848b1c5c3be42438f1602343bc423b8b8a175a0cfc08d0bfe1dd20a8c9dd07be14e40a840cd847628aa046c9db011a1c6c4ee87730dae09e402d8247090e0b0c3c589d5004a062411083db052616bc066819f14e621f4180825d028e0b9a110c9d50c26028412b41d5908a1e144478648833f27541db81ff02c202ec4fa417b955612c204ac0a10129058e21c896482b7277427e8aee82a727544aa80af0d320c3c0a3819e811b1e2c04689dd131e152c1578776818f1ce44a64093876e024a04bc3410c11023604b89db0dae101c4ea83b70586293c0bd82790f16016c348858710f217ac1c880c70bf617dc449808d0a5a171428f8805044202bc1738933125612941ca81d102b607542278845043a21841b240979a1e1b5c5fc800b16e60adc600860f09c2199c67c84d509a6276c2f4867f02c6311c203817b1c26357413c805b012e2f940e6848702a612446f588d1189e17444e4856f0c2a34045308d17096235a434782451a1e33e436b840717f22dcc02d8279012e2f942488c47039a0adc600860f11a2313c30a8d011a2e13542e889c914c212c44ed85e90016138433384d30cfe15bc6ae8d690d1e31c416181531bd6121c0bd8e130f160a741cd88ad020e2d742c38d870486051c1738691060a024a121c0ff0dd635fc15a88e70c362b241e28e411aa6090a122cd490bca267430d8d511afe39041ff8d651af60eec12288a51b0e0e0c403829f0f1d090e53a8244812f058c45789db080e05ec36b805b10ba0b3c121839b012d058e6eb86d717f2002c5b982b71802183c270866719f213542698c47080e05ec7098d5d04f2016c4ed8d0f0bd219fc0b18d490bca186c2898e410d0e07340a98deb08ce1e2c2ff877688cf361c161889f18e22b044e484291ad235fc4738831048a37dc45286af1af619846b28e0b1aa237fc7008a61123a246c22b87670b86269c62788d10922172c5f28b5d0746090a0b1cd0f0dae2fe40058b73056e300430784e10cce33e426a84d313b617a433f8dd7188e101c0bd8e131aba09e402d829d09fa179430d8e4102c6101c161846682c72f940e68153090e12444688deb189e17444e4856f0d0e0e0c6c382c3129a2adc44f8c710c2a2d7453085931ad235fc473883108e6221c0b182b50c150e0e2e2878b0bae0e0c1b882f088cf0e6c121ca4f0a8a1b2c3e041cf895e119a04bc8af133a17143c5893f0d261a0c42e88e50bba12743a28243012e073c3bb8991065a1f2c0c08abc8e9726cc26587e512021d1e47c8155015d143e1cd82c30a1d1a6e21485931a922aac20f8d1705863432313cd0108e1101e20389d5004a0622233c69b0c4d101e4ed89d50f16161c16183b70e8d0fee36c840682f714e41fd846702f6186c27f84ec87f70fec4ed466591a219920afc8d115d105760af815c82a7054c25282e68e8f0d6c3bb44718aca11c230acc710391050e0e28142885b10b430a462f910e09722ebc043008e175a21ec3dd133d05760ae862e887310e421e82e68e730b0c4ed43658f5a1e8432441bb94e60db4358401980320d9201bc2570dc200da072c475091224b202ec50b00b9037e06f80e5037517c645885f089430cf41cd84a087ff35742f28d651afe35ec1ff419f8fd2067a398cc47046e2ac237dc4ff0d4d199662781c9846e269a037cd031a1e1ebc68b8d51096235ac347837b0bca35fa028c1c900a201ba27ccd0109f1189627e84ec8a9f016c2a743fb87aa0fea2e7c96104b516d633785bf0c49126615e8658889f224c1cd883e8337340c2ea407588ee26f2039c07500e6066a1fcc4bb153a221c05e438b894a01641db838a857f008401189db05860edc30b41bf9472277a0b7c0e3050904c612e83c9007d048e223895317c900fe1d1803e81f3)) (q (ReplayFast.packedGroup 6 0x384c6eb8c331aba343c34389c908521cbc1bd8c711a1e37ac67c8c47189e08dc0e48a61066a35443ab8d650e6214ec564844881b3036406589d8839f17840e1c34d086d036661981231876311c11b8c4f01b231c44d340e386da0bba06cc9d901b2038c4608957038624ac3fd84a30b09038e07181cf13b203643c681ed0a320f3c4ea86f31182001430288a307fd073e4ec89571182276c07180d9116a24cc2ee894111821814002878d1356202c16180eb0a8a1de44ea896f0ede107c08d8785053e074429084a30656099c2bc87df080a1a2c29f81cf07b60aa42e0832883670a741cd883b0af9038e4ec81eb1866048c61d844505661d042e883fb073e15dc0718cf9086a35242898627086a35246c384b71c26298417440e398662d740918c3b088a0acc3a085d113b2036467c8d010aca26ac46085a11016211c4c3802b13b60fec1cf85770cea21b44a085dd03d637ac3c68bf70ef22dcc3d884f50b96357407140d993b603640d98223071a0f3c27f813f090e1afc20982d10882110c4ea83b70a3207b41bb836b05fa0d441368275066f166c438827c844703644ec81eb9182236445a86f711e506ce06c89d9038626ac4608819027e2f9461981231876111415987410ba20fec1cf857713b617fc45a89310c1608246878a610ff614742f48593094619d438589830e6e07b411180691aba10b40f18d490bca261c25189db13b217a467c8d0f1bd62fdc2e48237188e384c6eb8c3318e2217c5b987b1055e2b246a98d6508720dec29d87290d5a06ca0ddc88b038e256440e81ba83c707b409e813f00d20f2414e81eb058e297a0d9cdeb1bae2d7432583b91bbe0cdc15e8df30cb2381c0d981c709ea20b41d640d983c627646c38bf717ca172461981231876111415987410ba20fec1cf85771aba0ce46eb8d870aee13a46a485130bca1a1c44f838d104630cc06c829f027e0f3c24382d10bca352428c81ed18e212dc6c38e131bae33e4313872f11ce12ac1de896f0f0a29844318d5114f2359439888a715920e4a1dec13f090e0b4442f827905fa275219cc4b7086a352428983388727377c32584b50fd90ce67098cf90c4e2984174cd510779078e4ea85e513b2276c61981231876111415987410ba22fdc5f285c91bd60fec1cf857719f234042b286751aba038c63885e910da122416189ab1182361c7098dd70d36107c3978d4911ce1ca40f184df14b60a64174896f0236298453c8d510e623594564849885d3375c6f58d870bca357439788e70e5227644ed82c3083e352400281ed09fe31c467c8bf716ba2f942e4813f046e311c7098c330e6e2dcc4f68069055e15840ef85d515b20ce443b8af70931078e20f8d49076e07a41bb81ed09fe361c09f8e131bae0d741c9859f018a030c1cb83dd0a421d4417482990a2e078c12c85250ca5078e0f684ff027e27b43e6819503c61582071cc7119f234042b28c3319f234046c38e131bae1794343889f14c2038c39785af11ce37fc70085b71236115c4538a7915ee1cc4564468386be22d221ac50b0d9d109e2138435082d19d62f4856e8c3f281413242cd93ba19e41a484ec806b0ddc09f82cb0a7207b427f80c11092184c01a83b30ac21db44f3415b93ba107c19e811d059a056a07ec237022502f65b9861f01fa2e245c388870cde02f225dc64d0872239c2f28689114e227c2db44999bd6375c6ae85e5085a12621decdd71aba1794343872f1aca227c47388a70779023e119808e81232b6404843f99c161862157c237188e30cc5ae873114021d2425d83f90232170a07ec1c9055e1e6407e4669927e24ca24cc64b113e229c32886ad1bbe188c24c44e9867a0e32091c4450245138627084e88c3312ac3f544f793ba2064460861887db0fb427b466793b6275400b82208b331ca47098598866b375c6a88d650a76025439483b90d5a192c1ab821106d228041558a9d0caa20b419a43c7878e002a332ce130ca908fe11f82388cbf382c2c4465b89fa298a307c5890666197a2a6cdeb0e51112604a864b077102566eb865a8103375c22440578102201c2a689db13aa02ec04a80a100ae183a32bc2790ef918de4ea80bb0e0903fe216889f1aca10e447387290d5a0d5c1be82ab01fe18da2e7c689065e0dec2e744f789ee0df2224c449057a1954155865706f919860e689208cbf0aac1b44033839a00ca32dcddf0cb50eee343872f113e0eea2ccc3571c16197c1b443bd9bbe0ef422482bd07da166232fc6550555196e6eb8449057a195415583690caf140431cc6ad095612dc6f54637914e19546ef82bc8c4b377c22445cf8d3a239c1f6872906fa382c27b45af913e239c34e872907da382c2ccc36909ef19541c543b99af60ee2266c65f1c110ef61de86aa896b0ef46fc44ab90621aaa224c8311bf110e66b58d80885b35a4346440d899a19a21fdc4cd0ccd0fb671f8656877f38fc32d438b9c7e13da1abce410cad0cce720865a8557390427b400b85560ccc3e88c010b92103461d8599158227242148d691afe239c4188df7189e269c6808d17155635446b28d7b114a377c6f98e0d0b122a3c005866709a614ac2898687113e1ab42808357096a39aa17fc8b90e950b4e31c825a859314b42e74249885a2772103c5fd0de907c643084aa83130b0c1c540e981d20fb207ec0bf01f9) (q (ReplayFast.packedGroup 6 0x197448486d280b7025400589db00b611dc4ee83d505ae1e7c0f689bb0481016e00589dd03d202544ed83d500ea016c10d80b109fe14a4276802783da27541ea84ff076e26ec1a3837f001e10144248883041e087c10c820100ca009c2ec405b98e2276400589dd13b6255c4ea83b71b0e35245ae844518660acc091874115820bb461d8bf717ca172405e85770a2637ac27f8dd700b61ea4354873b0a9e35742f28687113e056c1ef869d0e5e239c3948e0b0c1e381c6f98ddf114e35945308d5080b7002c4ee81e906ee276c2f489d9012a0f5416b895713aa361c6a48b5d088a30cc15981230e822b041768c3b17ee2f942e480bd0aee144c6f58075043602c45b984ff1bae311c157823703da14a427684f11a0635744da8517068e26ec23885e50d0e0794397889f01ae00d447381550e5228bc3568a7906122aac6a88d65114e377c6f982bd0c1e1334328864b19f221da005c9db012a002c02d838d068e0f3424b82d712d21ffa02dc9d90196016a087c2fd0de626d451382090d7e06fa02dc9db0016275404a83b705ae0b32026c9d5021e23d2025cb89170e221c56c866f00961e9420982990b55012e4438a231066204c2e1400b8096002c3c68005009a25cc3bb404d812a276c4ec800b0f1a012c002877913aa0edc16b87a30f62255c3bb896f03da00141ea84ff1016276410d856d00ea288c14f829902361e144488a6b06e610040f8815d018a030c31e81551091012e4d5880b13b2002c3c6804b111617fc3bc80eb05b61e8c46083d101b226244ab88f309c616f2025c9db13aa0edc005878d13b2025416289ab101605e4460895707a208244c389890096223c4f980c501860cec30187b10f4622144f482930b22184c09b8a370826055440d404b82f2202c2cb81ef1356202c04a89db058a230410489d912ae27541db84750016003c2b6805b02aa1a7c4248013018601342cf827d0766012c0c7819304b2098438980f90c9e08cc11a85610792000c539802708020a7c13a84fb13ce099424781db0979016e39281ef0f1a276c16289ab11ee047c3f287cb094615e406f86ed0316171c132871301f2158c119805b054905e604a89db13aa26ac405800b02f205dc0c2827d1182082213ec13f058a15b42cf82570b222bfa005c00b13a901ae035827c83b71f8c0ed8a1e8017276406580950016276c1e683e1092e11dc16b83b708d605e41b282cd90160f3424b8477027e23044d58597108e08240f787a7030e263421380b1084610943fa85610466013c1e4831682af0a7c405888b09f602c40f6800509fe288c08d87d310be1e1c3d881568447375c6a48c3316ba048c61d844505661d042e883fb073e27646238c4f17ee2f942e481c90aee144c2f28d0f07be1a2444f823713b60abc3d78d51065e173c4738dff1c0216dc22b891b123a229c53c85c30c8e1932037c6e1001d002e4ec80cb13b201bc04a88c112ae086c51183d500ea0a7c05881ed000a13fc4058b730016222c27d811b10be1ec43d18156801737ac6eb8d871a9230cc5ae81231876111415987410ba20fec1cf89d9188e313c5fb8be50b9231c40e485770a26179404a806f1aba1a1c44f8cf90c4e1cbc47387290d5a34044ed85e9046e086c1ea8075016223044ab8a23055e15446a88d65114e377c15e800b0bd233e42f28be51a92375c5ae82730232077c2e18d0f078d002e67c8237188e27646f58dd718662fdc6878ac90c96194431185890a020da421889590a36221c3ab800a823726ac405896f02361ee43068a330e25055e4d5880b11f61cdc4c489ed13fa136a037c9d9019627642228c330566048c3a083fb187617441cf8c47189e17945fb8be50b9235246eb8c71039215dc2898d0f16e61474157806f1aba055a109c895113617fc20587550f461de20abcdeb1bae30cc5ae81231876111415987410ba227646238c4f17ee2f942e481c919f2189c3978a611aa2359429d87290d5a343c4ed85e9046e0abc564864b0772377c6f982bd077e18641b48dff1c020e2c48d8457123a16242e18a79075a133206cc987134102564ea809513b603644ee833d0942031406181ed0cb502564ea80d9012a27640ab85ff0425055e4ec89db01b2277427f80950f5209b439d870f00b60edc0ad8d5d1a92111461982b302461d041fd8cf909a617a4687867f0a2637ac2f28e131bae361c0ab82228427255c4ee81ed06be21fc2c089ed04261252111c48d0775056e161851b15a20c7c18987e7138e231c16641579866048c22282b30e8231c4560409593aa036404a815713b209b4111815b13b50b462e1890e82b7277428f84a110021d3204ac1571aba2d742228c330566048c3a083fb187617441cf8cf90a56352428985e50d0e201c06c826d1bd6311c62782371c26375c4ed8c71134e29843138b731aa21cbc6b2837b0a76025439483b90d5a192c1ab8ac906d2280415587930caa121c44381bb1c15055e2f280d904da111461982b302461d0461d85d1188e08dc7098d8702b635246ae84450566048c3a083fb073e33e429585130d0e30ec6278c71134e189c0ab8a611aa109b625c89dc844703644ee81e913b62764111834b118e0f7445a82cf067a2572111c9d91866048c61d89db01b2111415987410ba233e41fd839f0a562fdc5f285c91a92144c2f285e919f2) (ReplayFast.packedGroup 6 0x240447b81550346100442b809f045a08d448486d28047121c09f89db076e0b0c138805900460714118814709d604f431080d10eda02bc1308a5512021f9c33b831309521ef2011c25d00461f7201ec1ef03da165a011c9db079209740568314803300642fd85f7000a092200cc00b016e276c09f89d500b213fc0f483b7003205cc06e890504e221fc01181fc803313fc24389db0e4604fc4ea8059003209e43bd86e3009e065c0d2803b120a01a44a1807d061a0a64056841480331c8c4ed85450196012c46089ad101604fc24386b509fe276c4ea8059058600944828018804700f402280f28033009c4ed802309620064003829905c21ae418985470381012e16287da806b0edc2f340278b3a21c407a402392aa255c00cc9db036e0f24187400b803208940058e1313b617a42228c330566048c3a08c71158233e468789c91876008c6238c4f046e269c530859300322dcc4ea804d09a614ac2b78bf713b2375c2f28689004e276c2f48cf916ba1114619804d0566048c3a084d318e22b042958d0f139215bc61d8023188e313c11b89a714c2164c2f2868913b2002c4ab8e13090e2dcc6f5801913ba2fdc6eb8607006a35246a8832f06f635746b280ff0a76361c3948081100e1ab46ef835707720df432582ab159219543988e0b0b96221c0dd402797ca17241578ac91aa60cbc1bd805b13b2255c7098487027e00644ee81ed13b613fc14e81e3011e069c16780271816007c1cd804a80b73524326853b0102377c1dc8d5d0c95012e0c68038806b121c09f81ed09fe0a740f1808f034e064c16788390d6e0f241aa80f8801700644ee85390015009e4ed85e919f22d742228c33009a0acc091874109a631c4560852b139215bc6f5800b003227745fb8dd70bca1a24197837b0a6a14bc6ae8d650a761ca404086ad1bbe0d5c1dc837d076a0aac5c48b8715b2195408a810d1c15008e005801913ba26cc4ec802306c6121c09f87a90d5213fc53b81ed12ae24a438f863b055a049c43f80690aba14e40d385810532258c20b40238f521e3442f87790e3e032200cc02713b2002c01a8e1316e627544ed85e919f22d742228c33009a0acc091874109a630ec5fb8dd71a1e19fc0118be5027e121c21a84911a92144c16183b70de631c40658ac1055e02f456487af0c4e354c00c84bb03d6361a00cc4d909ba132400c81ad07fd008e4ed802713b2002c01a89d50f1a0b0c1db86f3019603ac00c805b03de2304011800b13aa009c01a89d90f1a276c16183b70de6032c00c880b0b2e10bc215804a8047002c4ea8027006a27643c689db05860edc37980cb0032202c2cb81ef00561b7c011405b8f1a017a025c02b11460a6a011c0230042043a00cc4d109b2137426489670032073c46788cd12e6187200cc8a3003200ac56f40238de615ac0878023038626da01ac0271c262dcc4ed89d91bd626ac4ab88c1116a22cc167880b006a26ac01388c1101608242f289d912ae08dc4ed800b116637ac7098b7313aa17a467c8b5d088a30cc02682b302461d042698c3b17ee375c26c804b18e2032c5608c470a56313c3c989a7140234042ea856502de2aac2c9868900b6002c01389d912ae230445989ab101608244ea84d9000a137426888b5059e182c3c685dd128215143bc88a30ede25bc2c68785053e26f202dcbe5027e26f41a58417053e0a646a4805b1aa221dc197864d06f614ec39486ad00ba23044ab815680bb361c45383810ca2357432540358b4207ac05b83d103de00ac6c3806713b617a467c84451866013415981230e82134c61d80b70ba214ac68789c90ade311c2f2823713b2255c4598b730f1a01746a4842918e200d2033c13f00ce31c41114067853a20dc41d839b018e041c1788205008e1b6a02ec837036500d66eb8689113e2d740918c3b189e269c5308deb13b235442e780351bfe38045648a2312360b42026c2b307f5009e01389d90016276c162804d13aa0edc29c82cc805311d4162829906320be2013cdeb16ba31c4005847513b614e45b989d51bae27644d5880b0bca14dc298804d076e311c0138d4908ca23044ab85970412017403385391016165c39287271356230410480d9108e12b44ab846508be27541db85310a6e11d41628371070e17fc44581ab0b7200a4109846f043a20ac36e8713109601aa033cd87088a30cc15981230e820fec67c84d3158214ac11b8c3b189e269c680856502de17a421486890f2628042ea8aab1aa20cbc1bd88e70e522b2432688a71bbe37cc1fc806680d7171c2d340679bfe380422a85ad027e07bc23a82c500e2200c23781c70e261db4033806a80e30e5c484896b0ed9009e4ed89d5023a009a032c76f1089017e3bb85fb0cc50176104804a80b71d5c3a48a790802076a027c2630f1a0672026c7230f52217a01acdd7065e193447388a70e52377c35682bd07d900a64ea804f00520c3a006c04d036a0972005c09500161d3c4ed809500160b5c23b813f0a162204364829d06960e6c301840f067e022402e80710e421c4c02f87d30019009e14a86e10696003c301400b8016025429489dd07aa00d427f84ed13b601d40f48299004d00d604a805b13aa002c4ee83d5043601d405889db13ba0f5427f81ed0a5213b427880a713760d1c1ea82d703ca145c09f84ff06ee00d410a819304b2)))) (q (q (ReplayFast.packedGroup 6 0x135456089c9085217ac44f861b00ba1d94540832f11ce05e44538d5d1ac9020e4ed89d500ca00040788445031e31c44ed89d500ca33e426388c307e20edc16185e90c3617946a48d870f16276409181c7116a029c26a87791bae07445b98d0f158219fc4e484290bd6227c0418be500ba1d94540832f11ce05e44538d5d1ac903c612380250441020e3d8860b0b8a17744a0876f03a901964e18ad28077276c4ea81eb000200ec4ec80228077276c4ea81eb00020fc40cb80f1004617144ed89d5076e0b0c3008373035612bc4ab8cf91aba230c0e7850d00ca13ec14f81d1126a21ac13989db13aa0edc161837316e633e42f48c710f1610f42028055007603dc32785b503be1b045f2816680cb020c4cd899713b627541db82c30c020dcc5b989571aba17a42e28c71090e019430d822480cb1d0c39f813f02ce2f9437480b104ca1a7c1928a230c621054488829f00c9073e4ab88c30b8a20fc0e8892a81e307ac07881fc8357218c58041679bae361c2f28d49088a063c263812309aa2b042958685113e2fdc623861b035502c64ab878b039e01dc0b380b10af61ec41e5860b0ce61c720fec9db13aa0004011c247004507ae3e587be831f311c11b840c81e31efc0cb83f1031e03c439e886713b60b0c4ea800111860edc2e285150f0a184c14f81d110d61482078c18f032e1efc4ed8d5d07e217a439e8b731bae361c30d826d03d633e4638844502460bac26a8ac10a5617946a48685113e230c68789c908521cb407841ab80ba06aa0f5c8631491063e3c5877681e3020c5ae812317ee186c2f28d49031e03c445385c31a1e35942e58a81056e12720d1c4450246135456082eb19f214aa0cbc3f113b627541db82c30b8a065c4ce83f113aa276c16185c5034607ac3eb844f142606a20f5c61b04b609a40f541a393b6343c67c899d07e22144457855b12ae17a430d85e50b8a35246388d8716ba11145fb812309aa0bac5b98ac10cfe272421485eb034635242f289db0bd2343c6388b5d088a048c175867f19f2135456089c9085217ac5b98bf7133a2144457855b12ae186c6c3871906ea020c6ae872f11ce0f141128deb141a1a742e181570b960da415b82ab0eca059454081988347096c3eb857110ce020c6ae872f11ce0f140f88deb141a1a742e181570b960da415b81a283e3186c11241c7915e22d43058939127a07c43008373038d07c62e2878b0f7e1de43eb876f0ae1065e30081970f9507ae01281b083c70de4079825a83b70de41b0825a839f02f403b8640838f171426087cb030203ca0e2c3c50325070e455847b06861b1a040c5fd010107061e481bf099e01ea0dfc3c9028e08fc11541bb915e255c352871511ae05f20dbc65d107106d61818160817f255c457866880bb2fdc2e4812313b20adc3a48bf716ba17240918c470c660adc05f805c8327064c0da411f823e29d20dacdd702f1068e3b281a3055506ce2e289b5109a0fcc2a041ad880610044a541ab96ba375c6c386270e5e239c0d388a71aca2a040cd82b517122e1c443866f12b212ac0ab8369055608940d540b18af601dc0b380b0835715340b241798c4a18e40ab817906f9069e6eb818e834b2a7c359418f8c4a18e40ab836902f30aac0b28179096e37ac3af40f19bd603c408488bb0a36375c0c741a382ca2a040cc419d90ca21844298a8c8333361c1138acc819f158406782f2832f0dcc07941739c0e05ca03ac88900e9063e34e859882b7056c214872f11ce0f145458a811aca229c56686ad02ae063c1b4418d93b22fe40c64193959a1ab40ab837d031f0aac2ad8164831b07340a5401180220054565418b875209842844185888a198409141799c1a19920b9ce0d0b1105be705833282cb382c332415d9bc237ca0adcd030ac9055e70983568293144c21641438ade1a1a09bc56f0d11049e1428688823f19146a94071874201c2006c00d13a9046e2aa891e822322241644029805220d2020c04113b9043e0a189d8806300cc5fc85cb0062276457481cc821b0edc48340ff8dc20b72069c0d30f8e04e410140f9900e2782079c99d0df903ae44588070bfe286448c40d993b60b0c1db8059087e005c012848504ae18243de819905ca0b8c12c84070c2d01fe4ed89d900b20edc1618485002e0afc25283e5004a184c3048257154e01fc16f82e505c6035430b86b905ea052413781b881a315d42c1828a81931ff444588f30b760a1a03ac07504b5031e1db82c30046284c252805907860a9c2a540bf803e141a05ec165148102c633883ca814f1e8c3c38778813f1bcc1a88299157502566058c0d03c21692048c96711b9023e1fe825681131dfc42040818af21c02019c033024501f64ec8bf9039a176a03ac6a30a4501ae3a3857e809f051c027406793ba26ac458898b10160f4202fcb7313aa20b4048405d817e313a02dc32d0c92210a028c8af0c15013e09c82d48097066412b404587ca0e0a020c53907aa13b200cc4810822105c058844d04b9002e005801913aa009400b866700260f4c06e848a804f04dc207402385860094345401d845e1db200dc78d10f1006600c89dd13aa276c005802503d2091c110401993b627541db82c31182002c00c827100b226ac4058209007a04fc01380230006006c00e831f00821fcc18780510fce255425484930222) (q (ReplayFast.packedGroup 6 0x461128deb1aba1a1463889a707be1cbc47385b10d3a055c1b482ab02ca06645408d0f0ec9001e00389db0586004414e839b0029004603b89db0586001c38b871911e6004424384f70bfe1e2c2e2862b0bae21bc4ea83c100ca09c413b805901e205841ed829300920bc41c2831b063a1064017832280cb01dc00387170e3223cc44584f713b2019445a40778b0e001a00ac4870f1608ec178401193aa22bc00389db00221c5c38c88f3116a2a543ad89d90562237c04682d304ce081c00384f7048e121c0cf822105260e12008c587000f001c30d89dc800f001c4ea80110c02024c4ed401180221e2c43c4011800e00444ea86010126276a008c077002a001c19e839b048e276c16189d50c121e2c3ba8a2101061e2c19e80010a5e14d43ba8a21002221ca03bc00713b604344ea4015800e0cf41cd878b13b60b0c4ea8093076e180406180c50dbe01dc4ec800713b627540868b73012618043ba87b10f16029c36f81ed0cf60314061852f0a6a0b0c2f48c7116ba111409184d515820bac5fb8c47067a0e6c6c380bf00a224f467c8be51272177c687830b00ba27243b2817b024e00546f5829d09fa22ac4ff847f06360c746ae8511012a14f439782b511ce2b242d8811f032501de14e84fd090e22ac03d899f0c26070c2e282890f2e06d44ff401581260314061810d0a5e14d41db82c3067a0e6c1a085190d86182412586c503ea13cc04d80e704721212003c78b002a001c2fd88788027004c06185048077139c56e84ca800f022430089db058600544ea83b700760164012807706c614b4388878b014209ac1f18961080a036c32b87e9000e2a24058400793aa01640b187e90282001c149809c800f121c20a8007061e0b9c03c83c88143022430089db002a27541db803b00b200941b1825b00020272044c78b10f2005203bc9d506c617141bc81db07e2096c16781e30002276c4478891076e01641b986010186184c55f80dd04f21ea43d087ad029e0bfa01dc71114ee276200ac78b13b600ec2fd8015149e14d429787791442275403b8011010701641db82790a5e14d416185c50f16121c078829300921e5c0b081bf097e0702008c059076e09e42fd82c30b8a1e2c24380f105820f6c147801105261f9c0248797060205841e481bf0d72051c4da81b9015e1b544bf407798e2276c2f4803b0f1617ec3bb877913b2029c67c87b10c3617946a4808300ee00ec2fd89d90f161ddc3bc80a70f62255c0288a95127224f446b8125065a20944478769019a1cd433640779bae022444788910396357403b40898bf62764412812500ca22d203bc445031e131c09184d5158214ac2f58d87113e1cbc47384ab02ae0df415581650e5208946f540658b8a297439e829f0ec61e4200ac9d513b6019430d803b04ce03c400a81b080cb276c4ea8d5d076e31c401d82670586019403b83a506e6284c1a48345080a028413381f7018622ac4ec85fb0c361e2c457808903e222ea044c487133a214416185c5080209942b8808904e60a7c3c189ff0cde0f244418377046212540c1817f05021972050c445031e33e4263812309aa2b0429585e51a921a146c38dd7113e0b0c2f4861b10062b44041872f11ce12ac0ab83690556059439482251bd501de4ec861b13b627546ae8b73076e00ec67c85fb04ce0b0c2f485c518e21e2c06f8611104a02845f28047024a203c54480f9090e193c03b8a130186059c1cb88ab181630340f081df09da150c0f38461013622640c882750a2e03d414f834f060e0122050c5c5007627642fd8825024a01dc06f848717ca01945b989d519f2099c4ed85e918e202841a384051aba22ac09a81670e9206b2050c5c5007627642fd8825024a01dc06f848713b60b0c023864f17ca2dcc4ea83b719f2099c2f48c7106ba030c4558543041629e46ae81668107111409184d5158210a468789c880ef26741d88a9f11be1d8a032cb5d088a063c638803b19f2131c09184d5158214ac5fb89d916e6276c2fd85e9188e186c2f28d491b0e1e2c0b887570aea172c6878479056e27243b281690c4e35740a18a810e5e359447388a70b62069c1c881f117ca37ac15a815a8077276c161878b13aa0edc01d80650c02020c52785350a5e09143e08279072e01dc0ff80a1151202c2050c0830a6a275429780650c02276c3c5803b076e0b0c1228279149e1f041cb8077118a028402c83b705860dcc2e28487004a054c121893305262a7c57640b1814201641db82c306e623142e28487004a054c12188ab12660a3c1498a7304ba04ec1f5883d11be07a203bc3730e2e135c46285c50f1627644ab84c10d4a03a445980770282100405e829f082a29cc05881d90b6605f205ec743107902c62b58709021611b2041c9db13aa0edc16180650c020dcc01d826b095e278420285050e2e135c46285c50f1627644ab84c10d4a03a40a0848700ee10040d68253079e0a7c0ec817d082a099422c827307920b1a03bc077017a18f2032c03b01da21ca01dc9db13aa0edc03280010106180401d8059048500ee1f885c513b6275401d8065076e0b0c041860106e603cc6eb81ab149e1f044618c711b0e276445a81d1089e211427d8997133621844ec860b12ae2dcc2e2817917ca1af42ee80b1050609920bccd490bca17a4222818f19f2131c687867f0246) (ReplayFast.packedGroup 6 0x4642e1801516e5008e04385c3002a2dca00bc0330022001c005864313b600cc003800b00220dbc0258023002d012e00889d9006617fc003800b115e1a0a00bc033002e1f24008404582be072200bc9d50066276c2f48d0f16ba11140038c3305662f942238741009a002c0088cf909a619fc2ff83b7100e179402881cd00b20dbc34a8d49115e31c43418ac117f227242e4842902be07242f5876515020cbc00b8deb1aba359429d83c503260ee43258211008a1a6414c806c808b2fe45b98be51866063402f862e802f009400b8045154e012a028c03311160044003800b115e276435988b50f5221d43fd873b06c6201c4798111083a236c48c403393aa004401989dd00a201ec1cd833d0036276c1db87c080f735746388007001622bc028893f0022275401989dd13b601ec687878d0bca01641db85e91a92361c5ae844518660acc03b80bf11ca006c3fc874105da1d743008b73061e1a6467c8ac10cfe0c7c1e489c90d0a094444381ff085200c432b872f134e07bc4738765078a2a046b288a7032637ac21d81bd09fe03ea03dc05113b2255c003800b115e16a400889b305ee0d8c3d4873b0e1e04a403a83f10fca01a633c830480a300cc028800700d2276c4ee8023001501e619e839b07ca025a034c9db13aa00cc4ee8051083e01a414b807880a311140038c3305662f94223874113aa00cc4ee807b18e22b0417681cd13b601646ae83b70bd217946a48d871a1e0c2c3428083000e275401989dd00f6276c1db80111366002c35481ed00a201f4527804b11ae23f203ec0110d522774003800b00fa235c47e408397f217240af861507be1cbc47383c50106293c29a807f1bd6064c4538d65150233e43b240838bca11140038c330566111c3a089dd18e22b0468783df0e5e0bb418586851b0e239c1e285e900fa37ac0c988a71aca2a0467c876480ff27741bb81bd00fd012e01283e5002e012c30b407d808a0f94063407b93aa276c1db8011000e002c45789d912ae1aa43d4854f00f635746a485e513b617a44ea80331a1e2d745f28447088a001c61982b318e20bb433f8685002227643d4873b12ae1aa42a78bf70b920edc005848506420f2413988870c6a1d240af81c9002a2dca03dc9c700f608a203cc01113b21ea439d89570d52154c4d98007001622bc4958a7702520ab455c83510fca01e203dc7e704e6155a019c011000e002c405898b0b1d00562228c33056600cc3a08ac11b0e00540a58a8a802b0f7c39788e7078a2a046b288a7002901a629a800706ee0e6c28181ed00d101e651288f080d31f1c4ff402386ee0b0c1cd850303da02ac14e813f13fe00741e4865d009e0fbc07d4011800e002c033800713aa00441bb80230a0607b4012811d0736276c13b82c3090e22ac08380ab053a121c09f86b105f2106c00e825d08a61ef2011c007001617bc01189db0bd235240038237088a30cc15982a1188e01dc383811319f2343c4e484291aba1794397804d09a614ac0a489d50022002c45782c318e2269c3b28a811aca14ec1e28069002a0ee43258ac9140201e403d88071116001c00588af10ea06ec0d285bb122901ee03e8be511ca2174400815280f309c44ed81ed0a32062417e4069800e0ddc4ed801104ee0b0c2ff888b076e201c02c8271001622bc4c587810e4a1c9c2dc88f31256255405783f5028e0c6c18e8681079100be47381c48047001c0058067088a001c61982b30542013467c84d31a9208dc62385e5004601a42958c7113b617a468789c9085217ac03b8707134e35740174077800e002c223818517ca02fc5fc406998e22b02011c00703da0044005880b1356275413889db058601641db827700461364268852f113a13ac04887f3037e1f9c1878955071e25fc0368155004a0534052808e804727544ed8007002209dc1db8059058607b41bb80250026121c09f84ff004606a43a8801d0526144432e824f117900be6c389c908521cbc47383c5150600560c982251bd50046003800b00ce276400a800713b600442ff800b12ae1ed44578931081200bc0f68503116a0e6c43d83770a6a041c0678897143a046c02386b6805f001c4ec800b002a00444ed89570f6a22bc49888b50ff61ff4017406591360022017c18b081217fc28181ed073621ec08388970ac2096450e87370236128c02381b701450056008839b000e276c161850303da276400588af0c16122405583770812041c44b825d0ac20964100835906a60be418d831d0cba00544a3848300f21fd44ea4015821a2752008c0070016019c4ec8007001622bc00888b50ffa1fec225888b100e08940d281bb143500462f280071a9208dc2228c3305660a8462381230e0e044c026839f19f214ac4ec89db0bd2255c5fb800b115e361c0088697149e2f9463885c9134e13e41ef8137002a0c9c6f58b73055e066c540832f11ce16c40c988a71aba359200ac007001622bc4ec89570022182c49c893d091207b44d580051016132405389d5027e235c259876f033a1de40048263109604f4034809f120100466c385e5000e352411b844518660acc1508c4702461c1c089804d073e33e429589db0bd2002c2ad8011000e13fc09f848703da276400588af13560014405860b096624f449c88d710ca21843b7877904c61d5409e806900122754425809f1055))) (q (ReplayFast.packedGroup 6 0x171400b8007009e003429c801f07aa0ae43bc87a30f62004428d8a191122223c0e5401196e6129c63889d500b201246f5801f1bae00346c3804f002e001c1ea8d5d006235242f2878b0a72129c15c8b7318e227540d18685113e0edc02287790f6219ec0918bf70b8a17a4303803b002200c43c58cf9009e001c29c801707aa0ae4638812317ee129c2708ac11a9217a42148d0f1391004667c80190d3a1cbc687801080b32f9402e80491bd6375c6c38d5d1a9217940d18685113e048c5fb84e1158219ec2f486270e5e239c3948639006a1d7c4538d651502343c3b240118eca239c5408729002101263c5804f000e0f5429c80490eed006600383d516ba0adc2e5888715b213fc09f83770436006406b403b8a3615ec50c84791122223c335401f8062171400b8007009e003429c878b058a13044ce801f141200ec43389d5008e001c29c81af0097001c29c89491082284c14f89bb110900ee00b8007058a013c00685390062130400f878b0eee27540238049009e003400b8031000e0b1429c84c1003e1e2c4ea83b70ef21ec43d18a09115e255c2e288bb00be28641d2889106e6284c01d80c501860d140be81551091012602582dc808f001c29c83e707d201a200fc4af069227541db801e8063001c027800d0061005e003804f0a7227641ea82b8801b013c0038539009e17fc3c5800d1412001c3f883d5042d003600685bf04e6013c00382c510ce222c40384330a8213ec2b380470a1a0a7c1ea849e801b00340278539000d00363c5806d0b8a175c00382c5001a1bfc67c804f07aa375c687861b0bfe222c50c851b0c5610cc40385e51a9217a415c89d917ee048c03289570a921384638894508ce08f40f68779188e27545b98ac10e3221bc13c87a309e2068c4e48d5d112a06cc01984290d0a1cbc1bd8049124614b404c8267002e016c5f2827f049a017437c876500b22a045648d650c9614ec1dc84ab0c4a00d403b875e8093013c4ea80070ef209e4019888b0b8a2864403804904ce048403a89d903ba283c1324049911627541db85c51432201c003847d058a1efc16981ab053e0994024872b070a09ec18e83c902b2242203bcdeb00eb0b740bb8150801b01b43c585ff0c5617142eb8433100e222c003847d058a26742e680eb00921cac3bc827b06320d9c13c8385001901b600385ff0f16013c4d481ed02d901ae003882f13a901a600382c50b3e1a2c4dd800e80bf26740278007058a099420088510fb20d240c84059800e0f545ae89d516e60ad45c3888715b224bc08a811704ba218c23089510519014619e850e809f186c4ee404d84be010c372404b93760c42022c27511d900ce299849b0cf90056019801513ba1c6c4118596802b276c00a806113a900564ed8015072a276a01ac16f02e600d2008c16f1aca00441be403380660e8c4ed82c3102e2752019c03313b600562438043100e0b0c525829f002900d6155837c8067276c1ca4031905e2752017ca8b0bd22a02016c3a300860b0c42d40258086121c12a829901c5008e23b813f005a061a00fc5c50c021f2c4f980f2802f222c04040158bfe26bc39e878e80272764354800713b60b143d588be80230aac45382a30cbd001e39c8007016e0042003c013002e004400385ff10fe13fc0f6813c8027001c00b8011001622bc4ed8013067a275401a83b7083e031406184730a6a04e400a805900f20a7424388ab142e0aec229801f04de1ef4189830f0fce25b200fc013067a276c4ea8035003e004400b801500b2043c3098291000e01e44d981390186031400588af090e22ac15d82a900d5007e00389db0026004419e89d5006a180420f801500f214d41db84730a06002c45781ed138e21fc3f380d30629005600889b313b6004c19e89d5006a180420f8535076e11cc0038503001622bc4ec89570d521ea40f688b514ee153c43f82ad01a61212009c9db0bd2361c00380170fc209ec008800b115e2d742228c33056635244ea83b70be2005402c85e5003e24fc17b8d0f19f201dc05f885d0ff231c400d8741061e0bb456086010f9606045b983210cfe27241b987d7085213ec2f5863502e200c44d3876515020cbc01180070026004400f800b017e276c4ea83b7002a016429a8a4f0be201fa011cdeb005e229c6ae8d648027276c4ea83b7002a0044003800b0be2009400981b0803f00442f289d513b6005402c8007001617c41db8d490bd2361c00b801f088a30cc1598be5088e31c43a082ed158235740118a4f0a6a343c18586850066001c00a8017004614d45278377002226cc4ea89db00b2002c2f883b70d5207b402281bd01aa0362022c8fd121a013a019cbf900fe17246f5804507be1cbc47383c50326229c6b28a8119f21d92011c007002a2754012800b002217c44ed83b7002606c200ac0070016004445789d912ae1ea43ac870f13660d8c00a82f70b5204a403a83f103a601a200ac0111366005c13d89d912ae1ea43ac855913b62d74222800718660acc091874117ee002c2f88d490bd2007c457804d17ca17240af80fd073e3574687830b0d0a31c40228023000e30cc5ae8123002e007c5fb8be50b92275463880451a9209ec4ec895700221ea43ac85591aba1114159874102be03f4026839f06161a1468789db0d52153c00585f1076e17a424283210c6a) (q (ReplayFast.packedGroup 6 0xf41048017041a0f5c1ec80368003002c0068011003a001c000801a800f00440048007003100060008022803b000400f40178002005a00ac0010039004e000842080170004005401180020082007c00111910016000806680072384000c0050002276c001806113a9001600289bb001d00161ea89db05ae009429c800113aa18dc05d801300220e642b98053074e0794002401393aa0edc00080bb05ae14e42ff835b0732014c1d381e5000b14e400289d5002a0edc00080bb03da18dc01289e70026056402a825d14761012012c9db00020b5c23a825480470084042801d07b20f5c0058036803f108447088c90411005e47084210bf2019c0108017027e11dc00d8411010a0132003c08b0035000e4ed801f000e000a00fc03f000d007600b89d9000e002c3e2401b827e097c0fd86a0802f003400b800703da13fc3f789eb005a276a00bc8c90036005c0f784210b41006e003825e802f001c1d1800b000e010c243800d027e065446488b5059e27ac00b8038803305d400f4003800613fc001801d03da1dac4ed80188023276c001801d13aa07b427f80110b2a098c12e877904f202ec2d1401183da1bea001c0111192019c00e842104121c2c0f7800313b600fc3b580198632009200ac275006500160f6800508a100060008006801b0054006400b8016277200bc02313b9004e0028018801f0014007400b9016001401088c111d6276c4ea800b00260b2c1d189e308d202ec23a8023002d004e4ea80050042002c46089db11d6008c23a85ff01760b2c12a801b07ee1e3404d85ed0ef1002e002802113aa02ec4ea89db076e001401088c1001624ac16789330912276c12a80151356008c00981310b161e3436f4023800a230401089ab101600f410485948017275400288c1004225544ab82b113b6276400483311356202c033803d0412165401180e5076e040c2fa875d0016097423d80a9015a009a011c9db13aa0b3c1db800a8043019c001401393ba230401585a0800b276c002871b03de008c009800709fe165401f80b5004200b2002c013000e005401480050f1a1dda014c023005e17cc014402f83da1d4a014c013000e022c0218023027e121c0ca84ff074607b42ca80388047004c003825e80272754000801300c2276a00fc00304be008a00ec0150019002e00580f680370e8c014401993aa1144082401784be010c07081a08027006c4ee88191356276c38585ef0026006438d825f03de005c01f86a68037276c00d8019002a27541a38345137607b412f8637017204cc1f4812d0f6e178c12e401b93aa006429c82cb0036149c4ed401b874600660018067000314e400040178bc6000a009c8c10411004640c89dc80171a641fb400980ae0032001c00d00150006003800100060d141a389db01fd000e1c68001800e0b2c006800b002e27644ed8003135600144ab801113aa004c41780471016262c0008345068e006437880c10166055414f88fd12fe1e143f2884b10c2112c00480630aea160c4e084788003001c00b89d900222754009800d0016000c4ab897913b60ddc1db800503da0b2c509838911260e5c061800104c61dc431685c70ea500061c489d5142600340058007105e25e439387251316202c023800503da26ac45880871176032c4ab87790dde28643d187b10b8e006c000844b0aea160c3ce86290dce0eac339892502d61dbc261895f0f09006e0038047008a003400588b1135601a437880c1091e02cc0aa896b05be208410080e7098a0e72009c011002e2764001800501a20034005881108950046006800b000622c400b89d903da26ac45d89db000e0b2c414847d002201ac405898b080217043c28949053e02cc4ea8047142626ec2354011801a0ddc003847d04e60b2c00f89d511020e6c19e811d0abe22a40838259018a09742b484ef0cba27fc0808291030604b402840038022004c4ed89d50032001c060834505960d1c1f486f10166126c23e89bb0e0604cc0188003076e0514228800d06ee13fc14c801d00e20cdc12e4013801a002c457801713b222ec4ab8011067a0d141a489db13aa0edc00382cb18e2004c006800b115e22ec19e840112ae0d24003888b003e07b448c85670da220a42868a850b7605f44da86a501f603241698267109d004e01789b3138e1aa41d787a90ba61f9c30f81ed0a9e0b641b983130026117422d84630166180430982e1025e04ac00d8072805f361c006800b067a17946a48b5d088a30cc15981230e822b04176830b1aba1a144ed83b71bd6001c165855b188e08dc0f680450e0e269c1ef872f11ce0f1434e802f140211f41bb804713761144381853d0f262dca017cd87001a002c2f28d491a1e37ac2ad802f1aca0664453803502ba1944564864a8063001c0f9806f154d007e403888b001a002c08481190c3d006600389bb1415005e00389db07aa0ae2008c007001f13fc020400d93b6013c00382c5001a14e400b85c507aa27541db80110c0212bc2fb85fb06e627841a2834712ae26ec03480ff0a5a2214007826b053e07dc42487cb05f61fdc0aa863f03ad0046027800707aa14e43c5877703de06bc018878b000e013c006853907aa1ddc67c801110ce09cc077810903de275423a85c5058a012c2728345137601a4442812d026a0a640d6825d074a07e2008c78b0062) (ReplayFast.packedGroup 0 0x5002a00044ec800d0022000c009800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a050000800040060000000000000200840200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a050000800040060000000000000200840200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a050000800040060000000000000200840200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 101, 157, 158, 170, 187, 204, 206, 213, 215, 231, 235, 250] 0x400088000a050000800040060000000000000200840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
