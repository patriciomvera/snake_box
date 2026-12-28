import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466891)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1b432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619431823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1111a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120890)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1de3ac738e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcf597242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4d897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc758730c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xea1cc32855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e23c4580f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb836e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5a034)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbc5712e0)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xce19431843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69857)) (.fork (leaf 0x1d61b43584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xce595242)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbf57723a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x131832))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc357f23c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5602c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba56d236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd95ab248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c69857)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122894)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1bc33863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043e879) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc157b2f4)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c437831) (leaf 0x134838))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x124898)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6704e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11d88a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227448821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122814)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5)) (.fork (leaf 0x14227c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629451883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac568ab)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10215d) (leaf 0xe05b924c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbcd722e2)) (leaf 0x1121b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xce19431823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xced96242)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3346288d)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43282d) (leaf 0x132834))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd5da4346)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc758723e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c578a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbbd702de)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1111b9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1da394668c5)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c1380)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0x129822))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd0d9a244)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c428831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x14227c4781f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x120810)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11318f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbdd742e6)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c69873)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121892)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1112109cccd0426333a1e9c8cd07a30ca41dd43cf8fd2277447f43cd8312089a1e2ca3d061a2aa418443c38a66266429b83bf91d225c2186c30d14790ec61f68a3c875f28d43cf86b3146a162c4c386d2875b28dc0a684b905210ea611b87430cea19c21d2c14d08ad0e8e3a189e113890e8651b868b0e190e5e11b86750d6219c21cac387070608b21c7c1b5146d0e3647788f1044d0dc63a18af1044e23bc4e6436f8806137a1afc899113a08ba1a8c68b11e219c21a7c84b109e089a1a2ca3b041e2a44105433b866a0cc4111433986760ce411143179daa3b9214cc2991a590c5614c8d2a86270a6469443118532349a181c2991a4909c61388c46860309c462242ef84e2310a176c27118810bae1388c3e82a3054461c42e982a230da173c15118690b960a88c3285bb0544618427d84fa306a16cc27d18310b5e13e8c1685ab09f460a42d384fa304a168c00b18150a1e1438bb4859b0a1c5d942c9850e2ec2163c287175d041e0838b9285030a045c142c585022e02141c28316e909de1418b7284e72d94139827716ad0b0e1398b52858328c434742bf9466024c15ec3f101ed0aee1a0822285730acc18242b78e2e19e436c42b58caa195c52842af81f628ca151cd3f1a820a6e15a8a3c853334840008d22852b30743408c1e852721044228a50852306c451b428d946603dc01580fc8517266451b805714790a2647988f5044d0a165c58b8d04ff176451c4095812a28ea13ecc0f046e30420a8cc2d185e053e0a7868d14760544522414f946e053c51d4279983a2a2c60f42759892312c0bbc177030628d43578a3684e330ec11d8c3c84d72fec5fc8a85179d002e5dc800b04f60a1c5fa826b174a2ed45e3800b050e041c5fa826b17ee2f6c5ee8bcf17862ecc1448ba284d72f945f18b9b14e22e72005c28b051a0a1c5db827b17520a145cc8281171209fc138827504f209f4135800b1dc63b8458c400b80162c9a135c26b166909f613e8b3e84f309e45a6427584ea2d72138c27116d909fe13f8b7a851b2f2c5dc428b850e09ec0838bdf17c22f3c5dc8bc7176a2e9c144cb93171629ac5c6427384e62d041188b4284e709cc5a24287975608e45d6427b820e0a145cb4107850e0a2413d827704e62d9c5b48b6116aa2d5c5a88b45020e2d0a144c28316ed0a1e1408b84850b0a14141827f16f10a161408b8685072dbc0018b7085032df41198b7e84ff09c413d8b6a84e309d41388b5a84eb09e413a8b4a84f309f413c8b3c84fb09f413f8ee11dbe2c5a13fc00b164909f61358b3284f709c413b8b5884e309d41388b4884eb09e413a8b3a84f309e413d8edf1dba2c5213dc00b164509e61358b3084ef09c41398b4684e309d41388b3884eb09d413b8edd1db62c4a13bc00b164109d61358b2e84e709c459b827304ea3b6476b8b0e84eb002c58e427384d62caa138c27104e63b6c76c8b1084e7002c58f4271965a09ae5178b28801728ac58d400980122b2c005425d80122b24005425980122b1c005424380122b14005423f80122afc005400780122a8c0054005800a2984003423b800a297c0034239800a29740034003800a296c00340018002296400142378002295c00142338002295400142318002294c001422f946228b4526422d945e28ac5254227945a28c45244223945628bc523421f801628a4004421d941a002a101c9a3001507d6403800683e7201400341af9006001a0d4c801000d069e3fe8006834b1fec00341938ff2001a0c8c7f7000d06363fa800683131f4c00141878f9e000a0c2c7c3001505f6352800682f31a8c00341718d42001a0b5c69f000d058634e800682bf1a6c003415d8d32001a0adc697000d056634a800682af1a4c00341558cde000a0a9c5f7000d04fe2f98006826f17bc00341338bda001a097c5bf000504b62de8002825716e400141298b66001a093c5b1000d04962d68006824716ac00341218b52001a08fc5a7000d04762d280068237168c003410d8aea000a085c573000504262b78002820f15a400140f3800e159c00240f1800e159400240ef800e158c00240df800e158400240db800e157c00240d9800e157400240d78006156c00040d38006156400040d18006155c00040cf8006155400040cd8006154c00040cb8006154400040c98012153c00540c78012152c00540c58a8e0022061c519001103061fe8008817f0fe400440bd8592001205dc2c7000902e61628004816f0afc00240b5857a0012059c2bb000902c615c8004815f0a1c00040ad85060002055c27f000102a613b8008814f058400240a582be0012051c15d000902860ac8004813f055c002409d82aa001204dc153000902660958000812f04a40004079824a000203bc123000101d6054800480e7029c002406f814a0012036c0a3000901ae050800480d3027c0024067813a0012032c09b0009018e04c800480c3025c002405f80de001202ec06d0009011e0358004808301a4002403380ce0012018c065000900be0318004805b0184002402b80be0012014c05d0009009e0178000804b00ac000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x8cc2e145998c8e28ca2c9c6451465152631f8a3285af190451942c980121522141c2d70592300c1358bf917f630143288be517d22f4c1418bb885930b242c982c917720a0c5ea8bbd058e06d414282c504ee15541618b4f14c62d422c9cbcf17a62ee414144e59bc613946f2459186f20e541c28381039e0744527419b833628d22c7ca450a1229140a685128b0b1e6c2eb8620887f162c21f4583946e05040df81ba8767287c1d9457f98fe1c7c64043cf879e290a07ec0fd146515f645888b714a10c2651e830506120a9402e822c8af726642bcc97115fa25a22aac55516c510962128ea88aef109475342c985922fba142c285171d06d60da8b9e8aeb28ec049826d040915c67428e870ae213145224573898212c452745719d0a266c743431b9b220c6c6c9456f94820cec1e583ba8adb1cac0f0822f0ad7001411645699a0e099c682456799ba32ec6614565812228ea2b1ca41076501e60a6845e80ef01e403b82908ac30ca41e3836c837306e451b455f93b62754528455d86520ee21efca4107820f7c1de455b8d621ad4113426784ce28ea0f8c255048d07be0f881ef044515660908127105d0c2e1858a3c8aaf1b0c362822688b7116c52245138986144a168c2310af109f635f86b9044d09ee51c876115ca1d7213cca3913be19dc3ac427192fe238c28c4151870a0e0452741079b220c9c6c9400b84f2155c1388151050230ac13e800b1772041c5e182d104d62f5a005c2d104d609ec5ed8bf3001630322abc27518a909e66348c670aae315c13c8c588aaf0a0461382e906020b6613a8c5285030b642ab82c917e60a0413d8bdc8aaf30241648bed17c62f946038bfb150e2fe2164c28117b22ee4141c273177d0a061398107178909ce16485570ab20a04141855504e515661428b908aaf06d45d04555947a155c2aa8a3316c2166c5af4557946e2d8402d8b5e8aab2d7c01d8b608aa7344c0038d148aa335340028d4e8a9f28f46ad8a4105c635722a6ce1707e638622a5ce7b131239f2212c4251d4a13f47514425884a290a166cec504ba3b1a143cecd00123b3a13dc10717920a1c0da827b1749041e166854b050a041a2a5c1b5174508161028a3a8a8f28e44ef867f0eb106d65cd8095173906c65fc8bfb0cc61974117409b946e06c404d81b48a8b08e411645418ba21d8a29fc75f147111e672f84791cc114f642a85cd0b8514ee2fd85fd044d14e64bf896e8a6b0e841134527947227843ad446f9cbe11bc73041579472056c0ab875a82b328dc07d81590e1d1496045822c8a3f3334667877314710b0651b80fb0e1e053c0ac82c08a37270c58089ca85770cf415d420f841e28ea28cc96b15da25ca28bc9fd11d2270a059c37301660de228aca3305160af451e45138566115a288c8df11c2089a282c6d5146913f64f78a3889ef192c11744f593ba235c4e644f182960812234c46908d608b2273c83f109208ba25fc4e90812137a259c8ff1485105e32f866114a11056499892f125a24c411786590cb629421e2ce5f126a39821dfc8b5117608ba0ccc97f101625aa07dc70d146d0166521846b0272110a020c6cb033e2a540cc403d856628f201dc059147900e6666821b199d0096332866714a1008e398873514a1008625f8039146a010401280210966008c01d8415097d00ee51e83c50612261c3568a1d148a267c1df40379d56143c7564023804600dc01c8a35046200840128003007a00cc020803b097e12cc07d84e707b2287451a8987146e28f418683c50612291426488e90536102c20b897110161ac411383d307ce1714117843b1476053c13081ba89cf105425f40fb804200c425980ff146603ec5368a3a89cb22b4453822e89c7202c479896a896712cc51e44e1951a06da26ec937127a294226dc3f91385136647688eb044d135e4058830899f0c2451e44cd990a326a265c64d0c9e114a25fc025097e0eda07fc0ff146512fe51e83e5148112ee0c38189106112e623d8a4e82c3058451a44b387ca290224dc83b093512be52289fd071a248a256ce8f04863a42252ca9d048d128e13083fc893f378c1c48de4893b397c7308943128a08ba24dc64f11a504060808a32893328cc53680fa876f29041db8ab50765123e356896e891336d46e544859c4608fc71244819d5e1202222ca3304d203ea218ca41067e0eca20bc431082e114221dc43b088a114220ec41d1d71120620e8eb688c724bc4968a5087e70fcc51e44558d4e1a2c1d4445393f227cc5284451924a2912222c1a903e620ba21fc79f0bfe187a21dc18d032220ba21cca350f3e10ea150c2a1087110ee359815e88731fb4521415f946a1b540af86d2886310c451a4171948a2484585892482c305c40b086d0882f105c51a443787ca28f221aca3d096e0c2a219c5fb0b8510c60bc816b0da10ed61da8a40885b1cf4338436b86d22a941b5442b92de2c344b644279cbe11b473044259d4613bc752441f9152294220eceb304b23ad2209c4131465105e0ab81590da110562998a4087f3216c1fc44138c7a2b7431f440d956e0ed2205ca1d11d225ca1e9c3d3148104be097822687fb079c12243fb8d5a25d21fcc859044d06ee0dd8a3687ef04fc0b0822e87eb0ecc52043e78c3a2b7430d43db876e29021ecc7a914710f5e51a86d315d21b421eac443154a)) (q (ReplayFast.packedGroup 6 0x13f236dc97912e51b1e27486c6834728d40ce8a8903451b6614e838306d90b462c082d08daf101c20282228dab290c2d285af0fca19f411746d38b5e06a425946d191b2236c11346cf8fbe179a0e7c7990d661e4a0e4c1c9039e0e52366c931126608ba365c9df13891b2651d820d14e6083a270ca3709c20e3a363c4ef13891aee01f816900691abe0f38a3a83db07b40f582228d570a5c14746a9837e070c1ca46a7828e16fa20cc41b0832088a352c1bf038608b2351c4110d4313a426f44fd84c209540b3825089df13f42778a428d3f277446e89c48d3b181c2ce469b91ca239c11346999be2127a34bca450a12052c22b46959c7e3952349ce3f1ca10bbe7198e0f05dd1a466f48dfa8c7736fc6ec46299b7e374a30ccd971b590a8e1518d808c2f35b46c045539ada361a2a7c5530a9d18566698ce48c27334c6754611995632fa2b4ccab19890bae1758c9a84eb09d463b455198ba31da181c27518e10b5662e8c7085870b0c2b48d9885870a8c2a88d8285470a8c16182d5060634da151c2a31add0b0e30882c30c5233f2308c56d0c32339a2b6c56d0c2e33522b6c56d0c2a33022b6c56d0c2632b22b6c2eb0c223272175c2dd05d6321a16ec27505ba31ca13ac2d304ea317a24dc8c1047e126a03dc2330102079403d454b8e4a07642b6442d8d6e236c11b868b0cee10b2219c85b0b9608cc3a285df086512b65028776862f2814348427384e618ea13bc27317d209dc2a58c0085a709cc169831717d5109625684248c6712b431945558aaa18ca347ce5d1cd91a3672d8e6c8d073974735467b9cb639aa338ce391c9519be71c8e488cdb381c189466b9bc237da334cddf1bed199e6f08df48ccb377c6fa46639b6a373232bcd8d1b4519566c78da48c8f0bb46bc429999e20a62322ccf30531190e6658cde8c83328c65b463f994a32e2005c00b192518f60058c908c772fa416942738c7609cc5e0463b977a2f52143cebd050d0c0675d828685d33af476042d99d763b02140c28118f50a161408c7880170a040058c7c85070a1463042818c760b6418082e905060a04614463b850a319231ac28518c50a1e75f8286883b3ac420e44259d421092319ce9f084915de74e85768c633a6c2bb44ad9cf212b22aace77095915367398554862b39c418a43139c2a0c4a188ce130621121670884850a9a3872242c4851c5115a66bf8551854635aa176cd3d05d90b9e69d82e685cb34e4172454f9a6a0b52151c3030a9e154469982a31a8515462a88d508a9f153c6af42999a060a62163cd01058d0b1667f82c48aa733ec16143038c520c0c2a98cf90ad234222a9c5531a2d18a6671861999a2185e65e86159952184e64c861199060bae63782dd84ea316a169cbff04ed09d62a5827505d60b746108bfd05a509d613a8c4c8a972f9c18bcbbd17a106d65a881b4859b2d3c0da4287862e0a1c1668eca850f0a1c7694317862e152c1668ec88a970a1c76844ad895a3a342a58e82895b12b474b45558aaa3a2c2a58e808aab12b474a4315862a3a242a58e7e862b12b47494313862615347104313890a38b2188c3110a9a387a188c4851c550bbe177854d1c350bbe2428e2685db0bb417782a31a950bbe2a88d5885db153c6b342e785ce0bb41518d4885db15446ab42e78a9e3592172c2e505ce0a8c6a342e78aa23552172c54f1ac50b5616a82e505463512172c5511aa50b562a78d6085330a6416a85691a210b562a98d1e858f0c5416385691a1d0b1e2a98d1c858b0c4c16285691a190b162a98d1a85870c4416185691a150b0e2a98d18850b0a141778283184a0b9a142c27518a109de13b82ed05ca0b54611427784ea313a0dac2c7036a0a14162827705861552307c6831471183647386770e8616ca1d8c80f07620fd212ec25d1426288229ec971098a28f2098c237080e04d409844f1846614f2230ca3b13fa27fc2788a44807b2664522899f007a118220bc233012201ea20ac92d125e105c20a460b84660204197807a8c0308cc21942b7856e28d21a8c23706a117e65fd865117f1110e1bc8aab06f502ee1238a97049502de52180b70176110a0b1c23b08d6050c0df813902c5126624c80fe87ab0f54521445591e211522fbc70f146d17d638a8a3688af115c52245f38eba28e22f8c75b147117be00387c88bdb1c4451b45eb8e2628da2f4c6db1469179e00087d48bcb090c4d245e39202290a2f0c9211489176e4948a448bb3248c52245d584b228422e4c0051011171e48f8a448b8b249c522454384ba150a1dec3bd14810eee1dd8a4087730ee452045c3847217e2147c001051d16d600185b48b8308fc46945bf846e04c21ffc23f07fd16f6119807a806b08c401a41b7836e28da165c0050595111e2238a42887b10f452145bb8886290a220c4411485116622c8a448b731184522445f88be291222ec45d148916de11d816289a3090c26841b3836628da0d1c1a3146906760ce8a3480e3000c038419f833e28d20d0c1a1146916ce11b86708413082451d420b841628ea103c207147508361068a3a860f0c1c51e45b19206290a2d7c905148516b636b8a348b571b4451a45a98db228d22d3c6d3146916964838a428b470974510430f861e28f2182c305147900260048a268b431d6451c459f91fa290a07cc0f9146503de07b8a328b3b) (q (ReplayFast.packedGroup 6 0x2b9c2ec48b58f36175c30e48b38fda000c11648b18e8227844e7439380060e4c11648ad800608ba454c7f30bcd229e4ef89ce913f076c0ef8150913725fc3e947db9486089c34d87da913309b4148489793fa273a307c8d7112d067e51a812f033d062604980f882770abc03180f6825f04ec3078a42821b04340c4812e912f27f41fc89ce9127140428789ca8a8f1af451b433794820f2c19b83b4835f1fa44bf88390e2206bc11743d987b2151a0f4c1e91475224646683290779222663f8c8103b2078411647fb87e21e9e049837289ef192427b40a1833602840ce40bd817a08b2305c0910c15016e02d8a3c8e5f05cc0cd469f8a5e1a7a394c69b0d9d15c646088cb14a10b362b882cd0f4d15c652182cd1cb21a3c4148728852b0b343fd85711b4236cc6cd872e85070a546368a37146a31643c3828318ea322238bc2cd0ff615c438b466d859a1ca231ac7fb0cd90bbe2b887fb05dd0c561668314890b1fec242456d852a18d22a7c50d0a9d0b9628682e4836b0a540da856d19d50b9e28682e68c8f14343234285852a0a12441c295050509d60da829504e90a0614a8280854706d414a850d05450b0e0da82950a1a0b0c6d64303836a0a541814881836a0a542b68ce485d70a540da82ea85bb0a540da82dc85a70a540da82d284d70a540da826a8c83002c320463f801618fa2aac2cd0aa9109616684248c670b34319454d859a1532338c5710ce119be2b8866e86231fec18843138ff63824189487f8ae238d243cc5711c6d21de3018605044d21c646585a290df180c302828890db052c2df4487890e2624215486b84460aec158837290d31e6c4224867833600cc0d0486582f605fc1114863890e26242154861948a217e0a6820c90bb17f435f82d090af159c6538cae8edb1dc43b6822e90a30f941fa484f80a6088a424c3ff149d21163db86bd0f2521064298855044d20fe194839506d514f629e8971133229122aeca4107961572417c16f03e120b65fd865117f109de6dd849f04ed20ae130824c9053399c73483c51c9e394a412c7a90b4d20760da829505ba1334175857f18d9206e51b8261029a06e240bc741147607a4130824e902735f451e8d9f1b42203e18d8d85101335a46b843d194820f2c1e848079b36367418d8d690c2d20161668e590f461a3c319854d1007107431884810ff120064c387348fff14dc297851a881b24d423a8a4487b710341ed47f787ca0ca41b9463d92fe25ca005c2950c7a1ffc63587fd0fee002a3ffc28500151ff63c38c568ae338bc47b8e30852b30742b88c1d183e1ff414a8a388ffb04ec51a45719486183c60f42cd8ae228f20dac1b50b1a0b323fdce0d119a382a3fccec3050d1fde14182808fab15fc62c404b82e61f52010c04b004200d2289c51314891fd66be8d848fdb25444a7822e830306040c1896a8fd71e2436c822c8faf1f5c3f785e6834b06942e247e7948619f43edc7df09651f6615983e506f91f5601f80348fa7290c11786d50fca07cc41c470d8c96161c38687d195aa187a3e7c64d0c9e29423e6c83d12f220e23e5c27f0bae0daa024c021009200d23e4c3e514791f1e5218a3901b603bc33e86d502fa14fa3e2c7a90b160f9a1fdc98707f50f5e51a898f0cfe0f5a12ec98304b91f0e14b87bc834f20cc0d388308f8316342c580350f7f05cc51a4747946e015451b84c3029a05fc14842b7946a1ab415b4685844e09f434287468f7b0ab41474125824e049430d41a5834a171a3d8ca4105be158e1f285628e5f36c438bcdc91bb61cba18fc31f045917a628084de856f28d438b8679056e2b442f4407d810a01f23d5c717045d1e9e72c868f0e521e8e7338e69084e393472945439ca6398a0e9cc7f03a63202276c4ed0a8509de6e182739bae37b2135c27304d609da3d0cd711b091e3651a81670f091e2e72f89511cc11e26041838706d51e1e63f81c719010e666f183991bc91e1651a822d0d4a010c0d1474785121d1a3bfca370d1217140bc85ea88bf291422d8aa908bd1cc6519809301ed16b639885ac8efb0b64180477b98fe1cac640450b8a1613fc3ab477985360df23bbc8f30ec10efe6f183bf1bc91d9625384d08ec7261c4b547618fba179a3afc2e105b6088a3aec1e303ca088a3adcc7f0e4a3202286cd2f054234c2233c9fd0a1a2912232c46708c91d66666876d199d0f3e52188dd12fe19f41e7475793922c344e3472f8cd61a643368e030cde0c44397474982d614fa39bc73714651d1e11386730b651cde13480f68beb376c6f8411f8252047c2fa407d80fa16f235dc3ed146516a602a86ba87fb098c1fe41238b4e048c2d447358ab625aa398cae10a091cbe33d8e370e523914396ce571ccd0e7e1cf822c8e5315542a6841d0c620b64240830088cb119452741ef85c20b6c0f743b594820ee455783b48e47261c41947218b96167238fca4107960ee238ac4b302d61692389c245152a092a2c4c589106604a428242d78b322b6c16b471192fe1c3e3f48831024a20e2386c5870c96188a384ca4312fe235437447058b16263c41845df8bbe167237fc8c50b161bfa380c64b07ed1bfe2eb87a90c391bf651a800303c21cda2baca3b0a1205342ba46f39466098c07b41378b4204dc29f46ef8c92174431046e994861b3436a420984122a3410546e583ce) (ReplayFast.packedGroup 6 0xeda3a4c17d0e91156610c8a3a824f15640938afd106d0fde3a985850c3a04841fb416d8d8205b451b49e58b420fdc2f946a7826a1a9a4d4cc9503d2325a42bccbb198e215a0fac9a903ea231443949e38a6e14bc4e649d99176395a247c987091d275e35e857a865f290c49885a4814f18542a7407b81220cbc03d409f813e029c36449d38c520bba1bdc37b14e60df24e8c19103e622da4dacccd042a333a4d8c16704aa205a45fc219194e333c65788be935b098c38941f5832607d445b42dd977228cc5f1882d05b90b4e1698bb8935732c46618956935306340d488b6929b024c4a649a5899236224d1c80b101a089a4d0c223133f02441b9499d948625fc2d2435586aa0df2169c2d304d620b45f2499b933223544b74815902a206430e49918d8616ca397ca35007e1cba146ca3304c60a323d3c5090f4d22e645c8395132208b23fdc2b30a121fea4c8c46905952636049897a93170b1466b8ce8930b028c116497d890a39024bdc37315660dd24b0c9611385259e13b848492cb290c09c846b087919c60298a3c86cb0d94036836c8263052c09842c58ce20b122a7c6710a9d0b1e33882c68c8b19c432242998ce20a62151c67105450b0e33882c2851b28cc1f483290126110c1468394912f1d7c44b496195e227322fbc6bd0f6e17da1f1c3e3022e040a166ce4d148a0bb472b82cd0d1e39043368e3d078a399a483ca390bae241a028c261048900d6028803492bf024c464495d8bc61b4c0be822e80cf0df4033837292b7278442689c692b3362c40947379466015c39b44738bfe1e6c3c9440d88e61034116476d8eda28e2399cc7f0e6632023acc7591471255e66c8ca70c2122ce20688b292ab29142e38b050bc1254e7318e65078a38f434949299cbe39844a28928929f36446c98107063d04be0978a388437086c10648b388e622ca04eca3b04c6082c04e8204929b098c102406f80de082a4a5c183094514f625b853c92931d0c3a2822689cf36442738d92928f28f4261893d80ae0c1249ac4c31479197e04983e906e5196632c865f093919c667b87af19e90a063388281126631d2140c281191924ce63f8c8118da2a6c635492b9b520d0c6d349299cbe11b473044c5898a28f2493ca3913be1682168c60505a1167e521867f0fd2167c58284b282ab0a7421e412d825a055411344d389de134c4e543a5948a14041d245e39486178c57b85ae924b07140e08a4e924725cc5758968924328cc1f4828c8a27291428984c30566247e5608458920f28e44f087a90e86241a487cdc71cce376c72b8df1120a22ea451ca4106520f9420f44a598b2154451a8c8919161e1c63582d484931294124485194820fb43af83b6883f2904167885081f728dc13e80fa80b7228c20f403b80b600ec519487985160a421a1c343148121461e383bc8e0b1f7c38248478ba6192431141cb839607441ca473593021cd2337c9e50ba9190e3218cbb198d182652189df096504ce30f81330c39003e007801305760aac1f283728c0f181c30482888b77290419e88508a1b36444238d928067290c2dd81a1033600cc234431386261432172c3130cdd0b1616282e4850b0a1464646718502323a286c8790ce10bb643c8e4685cf0b9c28682ed1af523fe1738d7689930b9c6ba43119c0a0c42262c4c5148a26642648a36898b131451e47af8f5e28e2434c0db11fd1ca6069872887f7266447483fa90c317fc434477f8efe29123e1c3e514810cc616d83310f851efe462890e8d3f14dc34f4467947627f42338860815b26645228a3d0566131422b40ab815a02ac1a9837c8eef1e6c3d787a90f7e0922372c80b0eed1a7629786e48b9f1cfc2e7869c8d57101415886aa80f32914280807890bb203442e44719cbe3984237847088db11fc236434183ca0d0420b45518ada154207eca33010e03f248ec3290fb11f863f08872868b0d1451d491b93fa273248ac987034d244e3f4897f106124463a089c4921f175c486c7e913da21ca483c6750b4124167018310920723d41d148ff91fe290a480c055006923fe366867d0bc51ffe47487fe90bb165c42e420f947609840a3820e91fb069411748f98b9a18021a2c263068923c613387128bd3079c2f448ef8d421a8c207822281ff28cc07e8a6501fd239e28885188c6b18d433748e585662912471c3c5148921fe1908325149d166e16e82eb099a1e1c635405b80b6166c51b4101946603f453381008f5737b4242c87f1bfe1212222ca3300ae1112104c20914751c6e38d87aa90532fec5fc8113105a28ca3fcca431c76390472c868f0aaa10743fc84810c6220a42a64691884e127452243259b220c946c943219b2636441908a3c864b0c9451e42ef8d220bba46dca4f096a07141c745318a622902469ca4508d6051422f48cb8d7226644768970919328cc13180fc918f05bc0b982229187266413e896885c70b8c51e40b9817208b245fccc319ad209651a858b104922f601c8213149d22b636685c4861728f41858aa7099d225e111803488e311c452744b99cbe398423c84b88d0333343b68cce83bf0e3444b41db83b6077c527412f825e1a0451a446d88da11f4522822d128622b245dc8791c891e7604983768b471e744c585a288e711cc49a8a4486ef0de4553837691730a7411647798fe61de245bca450bb6)))) (q (q (ReplayFast.packedGroup 6 0xfd405780270eb922be29b852f13c22712012ca3307d2175c29b852f0af229f41d1816d134627842058a3b13c6260c4bc8263012627cc4fc824f11921ebc012875291470f943af83b68f93252419487dd0bce21cc14d8a7a8d9f37e4737849d035e2afa2bec51f03e9149e51c85d70f7e0ca455d815306fa149c14d86770d9e089a0fac5d7118a333466786810ed21f8c43988a3115e1f3452841af93c223143df86cd065226443e481af083e28f20abca13142e28e44f088c50e1a175c4d789bd02ae1c4c1308a3703ea20dc11787af0f4a211c123816d02d610de4b78979104e15f4439416b85c610da0abca3913c2055c2e2816b02fa149a343ca4312fe1a1a0c9ca35098a28e456285d7118a15e40b689e1158228e44f085d7118a0cfc0c98745143e1d0c4d187dd0bce28f4439829b07ca29ea0c9ca39098a29144f08579118a1c342eb89cf13f2128c1238a370f5e1d4c41b825d0c9e193426587e309ba25e441e88730bca064c36f8170958329f41d189c51346287c3ee85e7147a2b02563c3e503de10c2562c5d7118a14dc297857914fa0e8c0b689e11346271451d8a1f0fba179c561ca3d158321cc14d83e5065229ee55d837a8d0f175c4628a430fd227b43df85a5125a10543a986230f4a161c2be86868e2f08ec4a745458f9e1d4a14aca7b146500de4098a0d1afa28f46358a371c9a291430a854f1ae60efc01b8a15020e0a8c38b40379c9a291462c8a351b0a366c14a8a151cbe39846e4894308fa376c52c80368547397c730849d08fe11f42a24037854619ac34c8036957f38f438b40378c6a00da55ec97f133528fe51f8a32956f231c1234807999a333c10a8806956b2f3c62c8a3514662f8c416859a95670a6c1bd4a4982ca2922558c26d01ed2ab62a788bd0c29295665d8cd712ae2ab43404219999a333c3408219042a15aa402ce57100a1a3c7208e3d078a2952557c2ed1cad00de4828036955b1dec266493992721f3a555c29b12f50dd6519809307d2142451e82b3001e268402982e106ea1262554cd8514fd2a9e28482e3147a0f943de45cd918a17344398abb12392a961718563147924d650d84c511ba15e435e89348a2314445374a7187d229c2551c32902a20df2550c289153709f42bc4a9783aa293a547cced058d10de21b8430951b397c2068e60951705cc0b789a0926b24d451b4a8780be02e2542c52f14812a0e6448a0e950305bc09849a1857626823dec2b305761ef44d0499f8a9632021a3c347133d29fe6cd8a1494fb27843a289c494f709b415f42b5856a1b3253cc2d5099929de520833f0ac7158c52042e385c6290253acdc31bad29c6047837294df25bc577897294db25fc46a8a4d15de25ba535ca471cc11cb631a89050e59299e2668cb094cb13343084a63865218661ca85248a1b36446c9850d1086294201bc0370c3228ac2424a618aee120204fc09f017914d651b827d0a69297e1df8a1494bb114c4e74a5b8fd226721bac30d13d60dd252ccc7f1902222411c87248a4b0df41bc82a50a49295e67482c4817b0df403380bc813b024c04e4a559cce15343194a5385560a3a526c8d50c7923f63bf88fc9497023c07b472d8cf622ec396866c948f11f423f822c9067161c41943db87b62902515cdc51bae127c6f640ff811203fa4c8c7e912fe28aa343ca47148519ce3398687132129260f586a6948f27b43844a3f812603da518ca430fd225fc4f684b2945f0c6c6b44a2d91d2286c4fe88b0945719f44844a298c2e18620d4c7dd115106360d4818d08a124464f089108ab333342ac8cce944f098c122494d929a28ea0afca350b16261c0af4a258ed229422e4c9430b911cae635872b146d234651c85d704f11cae181872a900f1564116477d884a15dc3be472b899a1f542cd43bf9afa28f46b98d85100d002646880088727378c6f2839907260efa27ac50f0a0613d207dc14f01f51c96392872b045d288e6668cd694430aec1fa4a1f9292160442e83e7146e1ebc40b4a1d886628ca3e0c25304b60932338c61d0ce21f024a0c93b128229423bec41d09021df24a9ca451c9a394c4a946318c6212024d4c253049d24ae520848d09160edc1f28a3c859b14240e58a44806f00dc166459b93522ee42cd47f9806e1fe2402c03710090a564958037052920764d48bb910391c5e01b87168cdb00dc3364619925618620dacbb9135206d2331c92b0cc51226495848884eb2ee413a42a3977226a4151430397720c0a440cbb913522202175cbb913520baa135cbb904d513364d484cc8c8326a4320400b9352002c6518cb8883b00dc20e4481806e120250ac92b1b6128464d48ca0941f26a464f4a0d925636ca505c8c50b1a1872313c5ff09ee189a07dca370f6e165c07d480387da0fd22dfc1350b7d097e12f810f01f90b0e4d4892b177235f41614633806e18cc4014a09881a08e43f64a07881a1162502c6770c11280e474857a8c27184c1624033826a00ca4ffc98912d527de4ef891093e325fc46e896a93df00ec18349eb80e6017405c43ef87de0b224f3ca3b029a1b224f2c8dd0c7900de01b8a3a8c7f26a4650863e8acf33242b3446194660fb413186f300a6088c3ae8460906f27943a941cb943623a44e541c98392072c0a846c789d213bc3638b0b13911d4e3108acf0c491aee52085ff0d76) (q (ReplayFast.packedGroup 6 0x131451b86bd14362a944b680fb14660fa40338a711312009c47b8a35148609542b1875f02de00ca07dca3d1472286c51b8741004e181c422879511e623d43db89790d7a278447488f70a1613141f2806706e602542e782890b2e03ec2fb815908d21bf439d831705810d860128361056628f21b0c02500b228e452083610e8227842858a330cbe28ea139c27306210d8602c8a37004a07d449a8a431472009c47988f7148228d42628241047a28ec0988a3d0e8227842858a1b07ca12941b98231012a173c550428f8f5e068a141c283141d07d6012805914820a3c1b08a43067e07d427f8a3b03ce1a821b0c52f14810ac66ce8a14851f009449a805881f7131426180fb08bd09764bf86c30d8a268c28841f5898a23dc2018a4312fe29bc5528a3d0a62130c2a38578815f290402c80251472175c3cd88c503ea290419f8a39004a016449a8a43015e28ec29784e90bd107d601389e10e82142c43785a10be618741fb85810fc60a242e68a3c82cb0a2401340c588d2117a057c8f70806009a02cca39004a28ec51a8a41015e07940f1805902e6231c15880c507ca28f2062c2bb06f607d452186d7094a28f202cca4100b20f9451e4059804a28ec5208059146a1424124825704a628f42608164815f290405783e5147902be51a8025147601640578a39148228f40b781730576142415984a5151609742028a42815f290428487c10e2609240628257015e0f9451e40af865202bc51c832904b902be52183b906c20f041ac846506fa113c0574165856612c45514059804a016451b84c31479016602c81e914821a7c5218a3b03c607940128a3d0ebe120202cca390bae009451d850902ca28d42628a410a6e240c22383ab02da05bc0b9857911ee2a9c2438059051a23cc47b816f02e60aec42e853b051225242ce8233012a0a3c46343ab947200940b28a3b098a290429b8447148628d40988526851f21ac15883ab051d129628482b307ca12943de45278a1228f415983e509020b84252c2db134112061f282b30a121204284832905c20f941dd87d906b112063de84051341111e48188dd0c7a29f44d14441946e31b43c382c2886f290419483c707750f7650989830f5a21c21dfc4f70a76188a0b2c0251472290451d8165067e13fc201825d1485059651e816484bb07d43ec8a3c83eb2aec3df41af899a001445f88888327109418a841d0aee0ba4240828682cb13fc19f852f0bd21f641ae4157825e16ba085c3dd149d02be521844715121102012ca39148a02bc01288e9004d00960578a1b147629140578025148228d4085869d146d04b63af8a76821723a44eb40e782ca1a9a057ca4511d228d451c8a45148200940578255147609240b78173057628f41da856301ce0d043af40af8bae231429b852f115e29f41d189e1136228ec4d18a3711861f7456186e4806f1b0c2ab89a30ec100960128a45098a00dc3c886050f1e180c0854037948a23a451c8025118a1e6c2eb861d148228d42628027067e00dc2978a3307d20ec453788271476140c04980af06f1042e26c8578815f278455d8872806f28e452288c50b0a2b143a08a390f3623144f08a1b116209744e284cb12f229bc0b5402794362442012ca4511d2009451c8a41148a28d426280af004a28e45208a35098a2b140138a3b03ca078c51e88a2804f17ec2fe84c5146a28e45628ca7179e0b4c2528a0f195e33842eb88c50e26099c4f08a3b04c609845f18ab50ad228f41f2802707ca0cfc1da843105fa0dec1ac40279976255c3088ce9058a00dc3e48a3919c228d45228ac5147a0f9474c8cbb006e28dc4f085d7118a271c4e289f313f2143c50980270b0e16541f385350f5e00043ee85e704920a6c545402798b2220c140863f1422329c6598643179e0b4c2528a0f195e159c3228ced058e0b9c47f8d7d1b1219544098a0d0cc628f41f28a3913c220b46fc8e4d148a373c73781f50c2a153c1df8a150d9e149c01340af94660fa405783e90a6e14bc457857914fa0e8c085812d134628ec1b887dd0bce024c2878aaa815f055c0f489e11476079c04989c70de6143c057832882af28cc4d68a3a806f0b8c1db4027948638f401b4025948a23a451c85d7118a29040128a41098a28ec01381e503c628e451a8ac5147a0f943af83b6804f329c5e782d3094a283c6578cbb198628ec2628a35147229145208ac5118a1c3462c8883050218fc5088cb30c86159c3228ce119da0b1c17385d71c9a373c4d68ab50c22255c67482c511fe064c4f08a171426055c74c80270e8a1d0c4d18a3d1afa0f942be8d890c2a1954409854f141a0efc3318a150d9e211c2c087c8804f131451a8a41147229145628a3b1976064c0ab8e99142e284c4f08ce1194e2f3c16984a5141e32bc66189ad156a255c67482c50c222f8c2eb88c51b9e271c4f9871304c2009c2628a35158a0b8c51e83e5076d009e01386ef108e1ebc3d2824702da10da013ca39148a1a1c41688c50e1a338465381af1c7a28f44f08c5911060a045088cb3179e0b4c2528a0f195e159c67682c711fe37e431f86430c8a0b9c73781f50c2a153c6b989591b16283432a8663006d009651983e9004a07a445789e11476098c04981e703c61bcc4e3850f015e0aec01387770ce100965198a39148a28d42628025135a28ea057c3e90cbe) (ReplayFast.packedGroup 6 0xe7c6f1410b82162a8a26dc0cf01ae27f426d4a49803200540e64a47803e006c0e646d18c9a1b4236dc9930db528fe28384f9124928961ca837a9447157c52e4a1f85b60b843ae82db0ebe231c09849d1930e1ab4215495391ba254a4c2c8e914892486187802f0609233e5198093124122ae52188d713be1ba2265c4cb13a11cae39588aa914306e44d8898484971ebc3cf824a89372284467849a8527161c14985b49043286c43045c1904217023a7c3ed1185117652285b91522117221cca35130e162c21c474d8e9e1d343a94a15838e06e2504ca350ab6261c50445f195aa17c2509c3c9078224920aaca4702aa08b21cfcde507320e7a508c74113be272a0d3c227134614ec2c081a709ee187a507c04f071d283651a8a098cea2092438ca410a660b7c4014835959e20d2168c80d0aae0b42313c8710c4d271e52083ed0775227627081b9009e22724d8c1b9005a0a42039c07312d926ae54981b286db0e1c1b4436586ca2a1c1b6499f948619fc4ef86d29323114c2ba8a44930719fc4ef85ae92df088c43280550379211650d88448ec71acc3b145159466024c28a49599bba19ac31a867b0aaa0a1c318854d1cce395c45d890512af127c6f84803900629024a9c97f0a3122ae6358a37146a315c2bf8a78914b22944558a5092831f7c454493d8a562902451ca45114608b249dc41f14ad028e0a081b901461b22453c741114d243e02a84e0910319fc3044749837e05040dc461d947a0fc449e40599c9a390c72989531cd2016209bc1370e9208ba039cb0912d501b63d782550c390186036806106f1018e039806306f10d5651b816711010d361a6835492070b8c1db48f38bae231443948ed8a120dfa464c2bb0f4d230e519822300a604ea45fc989130e068245ac3e50566019a459ca5b1485222617189f0883f0b4c2b68c751506107a191c54d06451cde2c5898f0db9167639f859c8d4f28cc1f687368c73231435346339c9a245c72746278f9e187a082c29b1545037e06f85870c4d03fe519810501fd121e65d8486899b133472f45d39466023455844d18ba61412191ca1b0c65074e19184d0839b31fc6408889146a15fc51b81d3039903de04a863901ed02ce2878a3b012602ca276c1c3009e1382254c4a909d922c62908529149d17c651c89df0be117562af85d48d77290416f86ba8b3f167c52148a388d20a9c2dc4505918a162c30d43278b16141218fc327063d0d8e1a783628163133c05883048ec3235c522433d867a1d8244ec141045922461538458910324940dc487d84de0fba2cfc9ed0b3d048e0918a088b3f290c4c7859e90d71d044f0882a90d3164c56f8548839b073411644b39486260446e84b2908f11d439245d58baa2942280ca3300ae09b442344fb828606f215ac92d125e0ad21f7c4fb07dd0c064f68300840b28ec280814d0409217e51d850110bd0e361c688a8908f28cc1f88a3e88bf117c72f48318b16261c4d188309057272458589c49027335c16347e3878212e2288ca1b11e623d428846938b0e192c30f46058c0a1a4a3c7c2d30f1d1f2642a88530aae1eb23cbc85510a6155c3cb47bd8b0e187a3d6c9bf137625a23cbc9bf137615e23cac8cd07751e466cf85e68f1f1544541477d8a1a001c43f47778c261c4a3b0c2db14a51ca60ea85b68e4b253c11c84e68e2f28f46be831b155114e64d1853885d325cc21586bf051103ee45d8e411cae394c3d180fa850f0ba414341b5997606d213dc79b04f50df614d887d06f91bf60ea822c862337b418846e589ee1d4a368c7970c411b3e47f8d888d571c5c27346a78ba622744394301844e1b4433b84b285b30b64180419f833e16821a3c503068d06be0d78a228d2723142c088b48d0f09ac16a46859b3e1732339c34906962ada212c08d0b790c567218e531cd2153421282d9062a0c02338c167105519b67218e531cd2153421282e9050e0c5653083151cc639942138e3b0d25198e6b482b08c8f37746f846178fea29fa0eecc7f03ba3202158c553056235f430b41939cc6064a0d7ccbb147629540d789568c8b267c63f463f9cbe22cc730461598fe1c94640443194820f94218416b82d62902309ca41153e2b1a303c89114810b9e476873d0ce50a6614c82e68bef1914323441d8532191a174c41d05d10b6620e82d88bcf283433145cf941a37222e6ca0d1b8d0a161428a1085030a0450842c799de0b1a2cbcc8b141d143e2878a3a825b04b4520457d92921a12285c50b148115de5258a328a9f03bc4344547870e142419483e501160acc1bf4411819e1ca2093c41114910486090812686631014198452790a61b92195c32b0d551366097886c82af04c40ab886c85830b042a7436389b20d8a288c557134625b2285c33307960ed2266c9411cc104660268119055d121e440854e890329ac72f445f92763982227c20500ca0832223ccd70c25097e12f8a32883f32ec4d542c58cf6367c3368a0d121d06d60da82c487ef1a2c30643ab999a333c28f8a2486c7268c0d4822686c31eec0044317899a15a2160cca7110107d6199841e82b31d7c1b18340806714bc01940fb9cc602be2a683150ef901662a681928067079c4d6402594820ca40128033098628f2019c02500660acc51e4033947a28e402c81f50e8200944f0850b148202bc49a8a4306c2))) (q (ReplayFast.packedGroup 6 0x290a0f8ca3704fa280c522412d825a28ea036c8c50b0201b2096ca410a5e04b451e8a5c825b0c14520884d137604b40f388410a5e07c442e884083e328dc33887af1472175c46289fe825b079c520852f03e213f4417816d146e28f41f2812d068e280c47247b18ff62912246c9bf13762154429848d05c6290440082df1479123651e8a410a5e0d0c1f283f4860b28d44298855137626fc51e83051002241c4d14439898a12342154133946a04cc21c8915045d0ece51983ed0765182614584c5146e06cc54988788743049c3af411d946e0e8434585eb023a23f22e9c52f0a150ece51980570ba50c26521897f0c110c16520833f127a1ec20b4ca41067e0f9456a83b314ee24f44eb409b947a0c1418482ab013605a4111451d948214741e483b893571a94038822c8c1722ac24245bd947a17fc51d8295146e16f449e8a5c8b7b23a450d89d6852b28cc02b8294866b29041f283d10c161d7a042c07f010a0cd40f285bc843f087c23148ad946e130c0a6889904da015c4d5438d81ae0fe41c648ab9b9e09da391c33f06dd0f3609583cc8a9f290c4ef88d7115608bc57b854e8243161c090861a8267162c09944c18f0e28da24cc9a30e450fbe4568a44869f0d3c31c402f805e017424c426f84de0fba164c4c10591226651b80570986226235bc6b708e50ae626182b895f302d44d1439d925a17921cdc39d0736249222dca45028a11ac22d47d18eba04c411146238fa2188a4bac99312f225d207fca3307d203fa57ac2e307752bce079876c884b1d742124aed918a2452517c9ab05210c3e6be8a3d0caa195c51784c88173248405c830e95d71d7c49042b9947a0f9415c4947947a0fb44a3405b80b6170a574ca3718d615fc43e4ae790ae2a3a563ca3702ce2b1a26bc97f0fbe135a2f6c80b0cd905e60bc815d0bd9067646683b4805b28dc134838e805300a4016819c958b1c34562472b8e561842571cac70a062b8a1f7c4c707dd2b9651d808b00ca082a571c32d0c3128165638a36814728dc0518a3a929b143c4a6432f94861f9419743a594820b6c2dd40b5940a290a03cca37148a01e41d280b5028522964528de2895712ac3598a3495c332ec66146558caa35f46c44add948214bc53b42d585a60b5244cca37029a226256dca430fca24c42d24ad98b960f9a0d7c1af14ad21f663a8a828b4b1694521409d813a28ea291c52310f92b5e20185e895ab0b7c568ca1b159b23a44eb49cf93fa21344e7495f84b6099452745e194660fa44af45d9948a176458485e0922b162c48a489f890a029c5664327930e0c9a03ac57308ad0196032807506f11bf61c1889f0df90f861f0838106f52ae616f8ab89557155c4d189f0944b0ca4512427b94721d0413d465389ee2aaa15ac2df0c0d087e10f865305692b3615882769597290c46a86cd045e1f944ce4ac98a1e140c4e54ac7828206fc0dc4ac591561924555485f8fca13da102c04f038606f20a1ca3b029a26c442f820500ca050a555c79b15552b0e0f98834928f28f415689468b4f169c51a4ac18562370a0a4ca370292130c14845ab946a162c2d54abf87d60d524ffc58107cd120e47b848313fd2aee4d1896a95730b8c5364ab7898a26644d84ab59346254a558c03b098a1c2c14845b192d22ac426282908b4b169457285b0940319fc36e41b5994e06d216bc2d71465002650087b9132e002243cc4c510f122964528de494c70f9453144d38a1e134a364c8a10d9126d609c843c8ad726d42b5868095631af44cc8968955717443a94825931e19fc4124aa98b1208ba553c4e906dd0fee1fd8a448bbf23d414483f90bbd2a9627784e914952a660e4874e89bf13a4196850309bd2a4651b81c3141d158614f856095170a5c19e460787ca181a36cc3290db1169e2c585a691371604489454b990231fc6668ccf0ab21dc42a548719136290a1b6ca33068621c2041c08306d929a62ac8a68881b11a4206899c86df13fc1b746ff8dfe1ea42eb8add0a0927de46b89f687af28d42c583d694d31a0451d8003136a08b2475c8eb035106e651b81b914d206ea544c6b30d5a05dc0288a36950f1ab453dc8e9133225c21e1c6ad07862902535c8dd14d516b651a86ad0e3616b253cc4e500060e7a538ca3913c2175c2f941439142050c1164a6f8d3629ae4ef8a4a94c3263c4404a5d94820b7c2184a5b8c16088a26ac4ef09aa272a52ac16d098a2bb42764a53948619fc4c086d2841b099c10648819102290a4e1c9fd12362bc44e14a2d890a127c6f64a09946a05b435e81a30d5228da031c0630459260e32c84cc9283286c1448762927714244d048398b961d4a41ac83510710126024822292232104488489d87f2145a40eca4505661a5a395c2d30e55166e40e859b146912fe49e84be8e731ebc3cd8246850b0a1463f82811106316462b8a991901071e51b8a35038e1ce20aac15514851d3e44e8a36883f1d3c51942eb85d6107a46cc2eb1275037e06d80de8b13162451a438d81a60e32339cab90ce520863a0882085a3035c50440cb81960b42444c983148502ce4fe80b289db13b451b47498e9228da425c2df111119b646c894080b319b402c41f583ea29020d4c84b0351106e4268a2c83d7106c0f5886c9497272c58189c481ef099c07b486990d228ca2d4c2e10b510f764ed83dc873f) (q (ReplayFast.packedGroup 6 0x11a452083e512410ffe16f8a408707299c3ea83a486d329142a38a4086cf14b42048496802728d44c785a6802328f400980110ebe251a18fc917140d0446240811109710c2e171876285a70b4c541859712660b52152c26904890a865178a36841f329c2468cbb14c9061e2998007800e28e2054c48514f237b2035ca3317c601aa051c3f9123501ae416830280c30bb440287f8800f0ea40bb8007130e14dc5438a371476098447486b51292202c49184c503d2028c51e83e50d6214bc0e88af1102e1d142908529065210dc03083a7119a162c24c84bb139a143c5728a63063e083a030c32907ca23a40e883bb00c201ac287884112c101ae51b8261098a028c1f288e900c2143c53984f912c2061c440812b01520054035420f809e0c2a0e8c3f9138504ae1f28019054a2892054ca370e9e08b40e480a900be0744023884880c328dc1308ae50b21001e1d489870a6e2a1c51b8a3b04c21484294852f0d621ad40bb8a3d11d2227407083e5052a0ca4003850f00c20ca41f28987150e28dc13088e904fe04ac13f8329146e261c46683c70b16172c4d182271062248c38284bb0542131452186c707060d9a095c5cf0bce25ca030c59b0bce248c2e780610b220eea003c9870a6e2a1c51b83a9147628f429786b10d6a227414a83e511d2038413087a90a4214a40bb896109aa272c4ef89db13aa10dc521800706520f342d1400792461b6c2628997000e09fc0958227030e083c1948a370db20da41c38a98800f0ca451b829507ca166c1dd82e105b61d7451b82950b361b6419483e5077610dc13085210a5205dc0038a37066a1e240a385b90e9d001e3e285450ae214ec0518007030e20d41ff8015011601aa1ffca3704c2028c19483e50a4214a43a786c9045a0c7c0e4814703a2011c3af83ff012217344584591898a0ca41f28a3704c20b8416d875d0146298c00c8ab70e9e051c2c880910ebd179e17183ba8b9f28dc262890b11120dac1c1c38707062a62107c8cd106101ae042883f0ebe01ac10745cd89f20dda2dcc29103920bfc1bd459b8796166a21bc3e5059e10da2d1c2e315ea0f442cdc8cd0f8915ee2af845313950ea629b898711d225ac1718a87146e28f425e83e5065228ec14a83d1077623342c5826114721f143d485cb13460ea433a8a0d029e1b740b38a14831328cc1368188897b131425e8970837f070c0df8a6288bb0ca43f54391948a12dc22e438b8d4a0e2c1c889248aef120c42b456d948e1c921ebc7a907ad15ae16a8a64857b015c15e40998132291204dc09b18ea165c5748c590d0d15a651a8c570afe1e3a260c3a514ce31642bf84c118ad02de32080b681ab10e4241864310ae03522b2cae3146d09d604d82748aa336842e645239b42173a27fcda10bcd13f66cf85ce899323fc6c544c789921952163ccd9058d123666c8a56850b0a1465a400b850a002a140c2811965120e1408cb488730a04005442f8b3615a2212c59b0c210e962cd8cb085a70b4c2a842eb85a615b2066ca37019a035c06889990a6903fe07780fe823b0474522407980f228ea0a1c143146d06d617581b4871b1acc504436d8e7a1ada1a2c8c70fa10c160068424818f031c37e40778a0601da179c9990c110b4651d809306890b36263852285330cb4553428b93d2168a135ca61148507c617184388367033c1c640f584ce025407a859880132864004419f901623aa065c0cf019505a606882d0827b036c579412d9346239a07fc71b0cf21b72070c841115d037e29b8a40816f190c05b40d5951e0a6205bcae70531026e135856c8133053428940978ab22924399856a80fb2b24284876080ef143c166403d807a01dc1b68a3c80ef01f41828a3d00ee2904297877680ef28f403e884d148200f451983e9060a26fc4dd885510a60d0c2ab8797098a0354145857b0c1228dc04d8237012e026403b813d1082268c5558a9112d6262405b822d01fe181451c40d5947a29143fd8a3a816f28f415280b7060d026e51b8a3307d215dc51e875f0c3a0aac461809b055d00be017822c80fb00f45198263147500f6426807d148228f401e852f01bd00f601e885310aa155c426807d148a13fc52082b31376210411880d50a5e184c21882e310961f2452184c508061c8c2dc842f14761a5c25240df846e29141598a4107ca13fc1d2843105c2268451d407d807a0c14520807d108228e451e852f148210c456a8a370c0a1a7451d40d5927a297203eca3910aa26ec4e0803d0b7a214c2ab8a3b0a060b9c2468305137e290458080df007a28ec18289bf109a0d0c070823700fa140c11b8a41147a0f9416d82e1054a268203ec07d147a006c2818a4107ca05a416d82e1134228dc17e82ff04c21a9406a407d947a08dc5208169146e01f429783b481c32b7451e40df8bae23141ee852f0f3611cc41080df0da216140b586af0dde282c3dc8a3702ce2b2c32784f712ea29c452880050ee6082426f808b09061a940cf40d5828206ca03ec75f05b616a41f28503134207b420b807d05e60bfc06a80e1135500f6182803d148214bc0b384a3147500f601e8a410a5e28f452e403d946e04b452089bb109a2154429834304fa07c427f803d148214bc0b5403d8f5a28f41f288b505660dcc27e8a3d05660f9426284ff046e100c01e8469124215943af44fd92a6) (ReplayFast.packedGroup 6 0x29140848301050631643618a3d14820f940678225001617344fb897f0a1e298c0df8a5514da2ae41e683d307a20f9c1458ac4801701cc3a0879b07522114636800b0112286c0e78c5911060a0c241864310ae28f45228a410f2604240c1830104c200ec51a8583019e089421b8d690bee37e4290812b1b9e1e1c737882d07ca0ca46be8e99093e36ec7268a431c7a01c45e782d5074e0c3c4d284890cca18d40168bcf0256373c41683e50652127c6dd879b119a2b3c08d806917c606d46b881491b0a376c6f889051176018472b84850d1e22ac1918a7f1cce041c151402d8dde1a4c24e867b0646399c72b88bb120a37c46ed86850aa236441908107036a18645128be3147e0bdc01641019cbe3984080849c851716340d1406986521e6c01d862f0126040c3a980690f9608b4018838c819f220c241885719761d043cd884518da002c3218a4514360c046e782610306160c3c38a3d1cde0f941948e99093e36ec0ce8ca7195e330c6fc84370e3e0edc6b48bcf0dde1a4c2fb82d5093a0a2c532830f0912033c55c85cd14aa143c30c40cf8cca35f44d28dbb1c9a290c71e83b3088e18d43ac8559019d0ea651d82cd947a0a52162c317041d0ad651983e9075104064a189450ca501ce3a08a3d00e6040207cc2b5148101ce039852f148101ce51e8a45007601cc11985cb0c06290451d83e50f36079c28183a911d203e41f2832d0d461d7c1fa40f9948619844bf89df0d3a2b6c2964073948a16f403940cf9c9a29142738929058901ce51e8a41148a00ec0b58073019e198446a8a6d02ce03e42628a3b03eb140c0df84e0819f28f452080730f3605ac1f2832d148a00ec52181f50aba10c40ce85cf026628ec0b382e1081e0f94281812715aa06fc4d082fd09c101ce06783e5065a291401d80730aba184c21883b50a3a0f0451d82e1065a23a40b3816b07ca1e6c128850304c20ea41668a1b07ba2b5412988ef00121b6c46d834104b2125a067c0cf1485125e13f8544816328f451983ed04da02c2216c0a7158102c6058802e81f31bec385842d0a71033e1998a45019e1aec07c40cf948a02243cd80ce81f323544bf879b0a1606742e789df15b620dc2e886e8819f16f40678a1b0d861e4a067ca1b1556033c07c448b943629aa20ac0f10ca50ece6dd81491bb6255c335872c875b08dc3af4073948a28d40b489870d66268c50d807284a3079c12843a9946609b439840879976021a128c26104a10e9e533828a87431d9c2f740898f0202221c7c3b304450c06361889c85eb0ccc27485e8858f29fc29142918d66261c50d896c8283290c3f4830081630ecc1d0402f9466131417980b1099e0504017428b9976330c30482c6841703dc39041c18d9e15420a4cd71092d021e533808681131c1c01d8a410292286c0448a3b0cc2059c0e0820b148214bc0a4420b94d61734287820b037e28f2105ca1b11aa099c1c784c509161e0c2bc41c1811219840b38a3b0e0e099c01d8a45029a0eb449a829081f3277c30740dd925a24bc20a8571051502263c1808907ba29041948659147618b456f87b30f72290c0a48a1b0e0e099c3cd803b0a6608f429482410a4203e42998a3b0752037207cca350b0603e44748579098a264c558838f147a15ec0a381c50382070c35483e5066a08fc527875304161f2c11683a7016103e651d8099147901c652083e5146a0ca41e58789045a010c03840dd813228f2044c1490a5e2902038ca350d4a08b43c2838f01d6037403882f50775006e51983e90036022407c8069802a01a441f4659807629043208a3a8133291428480988b6308ec26a443f829a130c15041498e0e196451e803b04ce2b7c316843f146a28ec3c18a1b14820f9419483f50d2e059c20082e30292051c52288e90b611a5e52083e506521e6c1fa871f0ebe1d4c13f8340887f29041948a3d07ca1c7c0ce843e8d0f20a426a4661946a19fc1d74659807629043208a3a8cab0b7c185464194660fa404986f2881f103c54545e5907a25e44c989370bc9125e26484968c4b198c305ce991b76370c6ee895712b2241471e831300c229bc305461d908221aa08dc00302360e54308c7cb0c49025e65d8cc31476204c16380970c13329c5324013946a19fc00945f98cfe1cda2e7c11b0f79173646b8a108a9f036c07780f30a9d125647b816d092a25a22dcc85313ba1f821c1c9890942146204dcc6b146e026c18183828b4f026c28acc6b146e2f8c5e7882d0606145209dcca7195e2b82017c13b005d02a60548e40899b1964348866109991546342880f0aa1021e661820e80df28cc51d808700dd168e38b866286ff0e54194837e8b4320a40e6459b8f3620e2295c3c10792284c52784b5071d13ce51a8aed15510406520852b14b901be0378100897f0cb425f421b947613cc10d45978a5e0a922c8c65d0ba2186a2bac42514ca20a4322452d8be6168438087528a2b28cc5f185f9070513fe6e78a2a89ab253c51e44b7891a13fa235ca4508d612da25dc2d315d2316225bc14508b110de21b8a4089330acc28483f11319026e635809a892f1544246cd7d1b0910265198a3b04da15d428a8a448803085c52043ff9466014c15f421785be0f9429983b68417022c27c821704150e4613387b704890de6281833f06f10da652282b3096e0ffc200839106d2))))) (q (q (q (ReplayFast.packedGroup 6 0xb6614182d88603276418043238bea0c6218fc7ab0a9a39043d142a1857a375c31a82a1063319ec482828313b20c2e14383019cce0be217fc635120a19ec4ec82fd8506399c16cc2d905f3153413d42ed85da1a0a17ac2ed1cb10bc645d8682859f37746f942bd9bb619a2150cddb1be50a7e21c864285073a642aa427b9d3218c213ac8db146d06d60da8a4284bb143c18f406580ca28ea07fcaef060103ce07980fe805b00b452042098f5217e2095c43f146d007e00f812a81931edc1b640c78192031a0fdc5a7146507b628a8a32838301c42174199838228f2038c2d3074900660cc8a43003607b43a08a1b03f6145c0388015002e006451e8209146a09543c64071948207b400d81fb08360f2c50d87410a2e23a40cc8a43154a28ec51e807104c20cdc29989d7158e1172104ca41030e0cda038ca3d148207b400d81fb14361d0428b88e9146a0cdc299830b00e107ee51d81991486026451e41f5864e28d20f6ca3d0ba629020e3c275150506ee4cc86bd12e100be519826d07da015c017419980360ae4520852f00360ae42858a3c83131c543e940e783c6101c073414785b60b841c7413d98da11041608ccd199e04f4514877109cd048e4c1865b0999040652085330059006e00d8a410a6600b451e408f811e0af206ec3251559022e2ff80ef082901866e780608107070c04140658116019410440838716149203fc8df0331018634c80611bb501de6e78665093d018624685228037006c51a8a1b148228f451d87990d660184474830b00e30ca41f2838c80c30f9451a8a450132163c26182b3029a142452188f708b2277c425867f1302248409185ae808b022c1c383768037059c5208a3d14761d0450d801b10c2037200dc07f008a286c51d826114820ca451e83e500e21e6c3a08a0500c2159430c82f5072a2894522850f00ee13e428382ab11d2146c2e689db13aa290c00d85ff08e602143dc87b30af213144c980830a8a157c02a87cb047e088c1e4814706a9037651980570c8101fe0228a1b147609845208329147a0f940388bcf05d610e424f87871afa1d047378dcf0d861acc35e86c518b20a0c6368a0500c2159416a84830c320bd41ca8a25148a393474c861d14ce190c287807709f2141c6dd85670b9a13bc5218e3d1bf2006c2ff85611ad217dc03f82ff05f236441d38657134a122434286651bb618d46f889051176395c34783231cce04043ca870c80ff29040228a1b1476098451e86bd140a0e543628061148a1b0c1f285650c3a1d04194861900ee143c2e68a4305ea13e4283801b0bfe23a44ea89db144a0a6c038879b01ba281417e82a109c2051c509875f00fe20fa06ec0830b8e053c0dc8a130775020e2628993132e13841ce854480370f94519805700360624087852a808b290451e8a3b1436005c0278083147a290400b804f143628ec13081c3058e000c0388bcf05d610e424f87871afa39bc6e786c30d661af43628c59050631b403081bb05aa120c5228e4d14ce190c47485671bf20a542ff8101008a28ec51e801714821af4030807104c2070c02781bb052a0f9452a8003029e140c06e85ff148a23a43a0825d0b96166c32486cd07de11444d9829b03da180206eca4301ba0b8416d83e50a0607d409382fd1341037629783b6808b3a644888dbb008a17fc1ee8a4511d2053c52a86bd0d66000c3cd87411436277c03e8a1114da09744bf89f913e6172c2cd8545102a192432680dd08a2242414d867d0fee08bc0fd85e5038e1cec256877504f501165218e3d008a35a42fb86570912199431a867b0646399c72b88bb120a37c46ed8685074e2692041c6411042020c0308984808b0b3c0228319078e0a7c25582f083db02543fb408389da13142bc4071947a28ec3a08a1b0a0220840b38261140a29041f283290796018452288e9075228ec51e85011042286c3a0816704c228145208061148a23a41e5832907ca1b0c3628083143628f451d850102ce1acc4108261140a29040308a450d8a1b0c474812b009e01c451e8a41065228ec2808167104209845028061148a0f941e58a5515720eea038ca4303da244403840838aca298c17a891109a6020a1d4c3a91486212c1dd406187ca130c1598060875315e426289d703da13b41d4826114090ea61e5832914c60bd4287851b0f1107b62d4840f024e07b452d41078a5e041a1ceca130f950e360c383f4861f0f941e842f781962502024c75f00910bd6095822c84ef09dc4be413d999e04f4666401d803e007426a42cd81e203cc27342c7802a005c26a42b98e82122a145cd690cc6154c291422589fe121210bc99312ee0e720dac7ed0da904de2f186d3026d046e15c8a3c820f100c17a400b8076002c2ff8a41056a28ea067c9fd12b501ce6c282c68017002c51d403793c22134439400b80162914044879b020e022401b8a4100e61a7451a40378112291400588c50f3618142c282cd0c5600dc3a088e91436033c3c941078e8223a450d8793004e04243618840819f1b0c48840378bae1e6c474874113c2286c278803d0f2600dc2ab87ef0a5901ce3a08a1b039d00b61f2802c80d3193c326857a80c313b4512400b801617fc51e82951475002e0058a3a805b0b7c1db400b947a290410b80730e821e6c1d488450112098450d8793030600ec0e78a350b06) (ReplayFast.packedGroup 6 0xcb451b807f148613a45668a45150a0dba03fc01b146e25fc06481bb14761ec45194079904228cc35e884b0a5e046201aca39148201fc51c8079147600d414a407f81162904199897f00fe23744f884f101621e6c51d826112fe237425e8a411096277c3308741066610cc41081670a5e0944113890307be095c33b860d07d614fc0a7821b06a902c6519852f0761022e521808b14660fb402b81171476041c52288e9016215e2045c4e90e821e6c1ee8a41066617fc2198821011611cc2978a3b04ce02243d987b9033a2b5c065870d148a0a242bc84c5132604b411b816905ce059c2768127045d04b621982890af2264c1ee83f91346089c511896b0366193c413861e824f2b1c52283b507920f04002849b0fe208b452884dd010a0964257875f029e2afc1fa403594861acc51a812702da1b1436183f907ba1d0452083330f3617fc219855713460a240008783020e291400581df00121b6c4ea87cf0a8a0b5c01a827f060901e63598a3502da1b1436183f90d7a1d044bf88dd13be229c307850f1476291426188ad029a13b4519843304c2155c03c8143089e1f7c20182a704ba1692064c97f10c2032442e873f025913ce5e78a7f0b46123416040358ebe1d4c2e582270002088c4e38035119a163431141bb91aa06ea278c6c5101a25aa277c63b1459138624f864689a3127c333434b8a3225ac51b816d037e243a176ca45078a39344ec8e670cce1eac31a82ed0695013e0278a36899f231446f88e1044e06de4d1889a809f070c02781b689570b8c3038a3c869702bc720834a88f72454554434b948a39341e2854286930d241a588650b2d0be627b893f059f24e427b42779b0a09da15ec3e50ebe0eda018c0310345092e51a88c50762092c267847a83330b7c29983b682670664255411794820ccc51a89870f3e1acc297819d09a2240c4378132821f043c08b42a19c7a0af431a8a431bae0a84167890505f109de53f827689a706fc0dc44d18caa0fd2240ca410652200a23dca35130e057c279439d94520e7420b41179cbe398423c848108f6045408b44cf8cba1342099c589026503061e480c104e913363af85ba811f28cc134808e89770a0414f447f9b7638f452182e51cc2251423f8a790cce18d4259ce3d1486191c31d89050f5627641c9ce41070f1a343d1838685f3276472f8e610d1a11fc4a2828307260be414344ad898a247c05644ab9ae217d46c2890514fe29d41f441139ad235c46c28112893b290416f811987da0eda07ec0fd023208b2089c66314fe1a1c24340fd9466044c07e449790ba0d8a249c3ed05662322248c9a313a1123e0cf81bc822f045c527443f98d610fc51b4447979e111a20bcbcf14662f8c20b43e98cce1eac31a83e880d72f3c035448d97f62fe4414865d0d550c6e3c884b706362022245c68501c9121652083e5076e0b8c247445d93160522228c85d0a4e089a0d8ca650faa06c2223ca3317c620b4395443f946a315c2bf856a8873143c281851a886b28ec467440f946608bc2ee88f108250c5672083150d2a0f1473143e99c82103a12fca3307d210bc2f0848104be0442217ca3304c6233a0d8cbcf0362299202cc5f5120a0c4c31482ef1bae1eac02c4417905a0b0a02cce4305ea0c2c21383c51c76393c178805883631d6c212857501e206c220aca650faa109217ece4305ea0c541e282ed05f90b663d580a9155e38ec18f83268153390417a82f105b2399c1e280a886473934191440f85ea0c2e176830a87df26043568970862b0c5452243db948a393c238832285e30bc434683c51c9d0c567278314871f19243a9431f884e238a17cc31f04f50aa60878480850b127c1b6427185d612ea122c2a90459017e14288568033290400c8a3b04c2017c12a8167049e28f42d481e307ca07943af856e837b09f450141819ca60a1c73482f881d7261c4b589610d620eca074c43310ba0a22072cdcf093e039205dc42308b9017e02f8a35147a29041948a410796061c1da405f947a017c1718a41061d017e1c780eb1486277c51a867f09661f7c5228a3b029a006413080bb11ee26042d78a3d098603a40c0824514961b2c4e5889306860acc022825d009e26c40de827100be124c21a424591ee07a43a2824509221cd21c7ca3d013228ea074c0df148228f41e58329076902ee52080bb146a006451e83ef030e28ec1c78051049207943af856307b60aec074890087df28f42c78a3a83eb28d43d481f48603199c53f86350cf6370c141864706010aa615488b8878f261c4d185188767216c42c89a310010e3e0f1805085ff35c403b806105fd0c8e557832681cb199419140bb946a290451e80bb030e163c51d40bb947a00640bd817f14820aec1da85630ebe28ec0f2841701ca02ea180c287120a0c021c3c283070d004651e8a3300220e3a18ac68d0629064e4ec8e670a9a199c3d586351c820bb4729819281d703ac2978a4083df266424740eb947a00645208a77067e07bc05d80eb07690ea63568abc874b07044c541c98392283c1ca4337866e0b4a1ceca4709a90e364f088e91292273a1c5c9870b5902a67278a451cce39a472f8e610f16394c23a80a8864718d419143198d4a13ec11642e5893e199c32382e506310c2e141830a870f0be4143436d8cce191c17f43378ffa21f2193c68d05f9)) (q (ReplayFast.packedGroup 6 0x290c51d80250a6204040b3816d02de28dc52083e5066625fc0b583b50862266c3af8a4506820244159812c8203290c01289b7020228dc51d8013147214c452089ad146610cc42e81eb07ca0ccc4bf8a1707ba26f44dd89a7033a05ac39c84310722266c21582e103e229144ca82b3023e17442ee85f30ece1dbc528815d0fbe104441a888d108627bc209411f946e140c521897f0492086c08f8125029e09fc0568341083109a61fb822683d729041f28333148625fc4dd89a70a62258c35c827d0fb619b4208812f148a0a6c0f583b508621d7c12cc341012204b61ab88ec820328ec012853100a1004e0128a41147614c451c8013004a28ec2988101147a0412080c1011479004e0098a43147a041652083e5067e140c35183b508621d7c1a0809106ae0de2080ca43147600942988a4107ca04040b3816d02e605bc51b810514820f9419f82b312760d1c16d812d077504165228abd120504066708d69179e0bac51d80250a6229044d68be3146620b451c8a43003e140c19f8045039a071c241829f083a285c73789af136e26f44dd89a7020a0404012853114760142080cc6b03da01ac2b38a8f098e32ec0438d71099212dc39c8a4312fe28cc1ee810118b2162c4cf867f0d5a280427b871b0e3a1c642e885410c361dbc2b841019bf238ec6e7849f0cca18d4520801f0a060cfc02281cd148625fc519882d17c633846b48bcf05820a2c33185f5120a040452282ed065e375c5348dc5194e105a080cbe3146620b45e78ce1003e140c19f8045039a0b0424f8e3b1486373c6b487d907121efc6dd89671c820bd4178810105de18a412c8d69199a333c28f87690a1a35f45144259994e105a082c7c107ca140c19f8045003e28dc130867104de06fc12b874f0372131426184b5029e04144aa41019c821a5418a810084a328d4521826b0fbe050a125c5d1071d092652186d5045e1f94561421b948625fc419887082f32b4c0bc85c483e7045c045821b146d049e2c587a9122a049a0f7c0a70a960b020efc1ef146d00d6521897f13da00d20cfc84714fd06261e48257095105d6162857f0a9631641d24035918a1fa4489870f146222cc41a858103e600d20aec64902b31d4c2fe815c8243290c2f88136820339a40574025804a28f203fc5ff0a8901b66538316807b373c24f8272806b1fa44f686770cfa0d3c1174025804a28e401a8a3b007a2904036841b148a041a01eca41147200d4462803d0bae290c48680250f3601fc52187e9118a175c1e7812106bd01fe51c8a4306660094080807e80db0cfc00d8a3710421af451987fb148a1004501402f828e00ba012ca41004a28d401a8a390dfe28cc2978a3b07da00cc0ef8a37020e240c1fd4033946a290c2cf8117011629140bb8898804b29040ac8025006a28e451d803305be05d2019c033146610cc29785d70312067c247838d146e17f40364189948a041a036c06d0ce1056601280351476290451c803d006628cc219814194861fa446e897f15f20622012ca41067e14bc51c80351476009452185030d4610c40ac83b4804b00f43e18503118a175c486832d07121e741bb837b1466024415986ff148a235c0a084bf12fe290429786a111de10a4012816b0695050601e87c3118a175c196890d07120dec1598a450a060ddc04a879d14660df42a788d70fd223142eb897f0a4e0c2405a8adb0a760efc27b85810e9a23e40a04189918a290c4f687e912fe1c4426786390311077e2978a39146a1bfc51981df043705dc2cb417582ea1284495836683bf28e451a86ff07da09a41a4824b088906ee5fd8bf91052197432241b38f5e091a0c9ccc3035d00d6520803507ca06620aec94904f214ea03cca3500f2022a0a1ca350ab6022a08bc3d7146900d651c80351476290451a89870a5e004c52184df11ee05ac544896a802714bc51a87a900262a22058ca350b161ea400984d70ab500d652081170162127c1968dcf006a33847378dbb1ad22f3c175852f0286290c71e8299148a39344cc88e90af205b43568c5905a6120c14f841d147626b42818045003e1f045198be3039a20b403884a30ace31ac3898249151e23641328257194e131c6b88149090e12242fa86631b86375c1888df9076a1f8c0c9414387ca14bc08b897f11ba1464481412d8a060f94297832d056610641a685e8822f290401a8a3702ce14bc51d8050816329040588a43006a28e429783dd022e28dc51d8107148a27f44748a0313321b0435c86bf07fa0fe4519843306c209f44d182e903661fcc3eb8827103e208c45b85c702ba0be437a86df0b6a1ce4093c22f0ba20f9a08bc0350a5e0ccc51c8117024e059c51d84a2824f28d43d4858b130e057c0938a350f52261c271815f02d210cc0d3819c824f28cc13483ed0762015c157819d0b2211ea08bc0350a5e28ec4a540c9946a05a44c38aba8163290451c89df11ba25fc01a852f022e00d451c8a3b019228dc0584117811627c42bc884b023228cc21989a30cee183408b8a39146614bc51d81070612178c369871312062064408815d09ee09841f98a370e061bac2da840e822f29145018a371476059c02840c98a5e1b0435c8ab507fa2872058c52f1295022e4128a3480f3162c3e284d70b96156a01aca39011628e45208035146e01e45668a45148614bc14c408b8036) (q (ReplayFast.packedGroup 6 0x28dc520829519c235a45e782eb18da0cdc241829f083a09842998a431cde14dc6fc8e3b024e1e1c0b38a05194e01043928caf10ae29147268a8f000e0f142638c591afa0b544d282c5063635c403980e48243290c4ef897f10ba1f9c2be4107820e23dc52189df0cfa178c51d814712a2153c0908a450a1228dc0a681531479048652188f713be19f42f18a3302fa036c4bf885d0fce2524090406d838e299c670820f11b201b462b4153948a04b615984c308b101b63c3806c820f28f4083802c824f290c4ef8a3504a21ea452985cb0bf61b92083ca3d020e2904194819c820f290408383e51205041e0098a43020e28ec0a38a33086604b442e81291c9e29146fc8e3b11ee00d46dd8ce1179e0bac0a9827101aa35a4635805f151e131c244806b04a232ec0f68cc3035e05246b8882d17c639bc3898267019a0364272812718b21c4c12d82651bf229046708329076a0f241e0847106da329c6e1841503de198a0aac2610e2504a608f8abd0d720fe2066ce3b006a36ec5e782eb148609c406a8d6918d6017c54784c70912134431a8cbb105a25fc4ef84e70492086c6be877b0b2a04740948d850d7203341048a7f1c9e31646e182850582138431f8a29120a0e6431d82d882a709441308712825b290c51d8147020e23dc0964147935a289c0bb808a825b28dc1308a3308660944389410b9b8a0162083ca3d1486041c08b8a41147626b400988f706520f940858a4114760f947378107065204b417183f4825b290400f82b30a121fdc048809506521f646e7819d19c235a45e782eb1486045c52089ad17c628cc416801311ee151c0e681c709060a7c20e838907ca127c1948df913be38ec65d8577151e131c0928871024e03c42e8864918b229a42e182dd0eda021c6b884c9096e199431a812d18d60b0414582b10bea241424f8a41065237e467083b506b2051a085c0f505c60fd207aca41003e290c4bf8a4515b629a408b8a59078a3934519882d17c639bc71d8bcf0752316416e8ce11ad20bac0e38483053e10740388567151e131c6fc8cbb010e35c426484b705fe198c0538ca70829027e3e082b30a121fdc04a83290fb20e241c283e107ca26b451980030c961654531859901ea1ed410682c9013e093410a8257021615cc121845914a2118c229866e828f36ec4b38ca705fa105c4e9412d84c2279a092ca41023a0eb41fa411d8b0e1c3426b853a820f290c51d8107146e09843894107946a022c54440bd9cbe398422584750179041651e82b30652143c02283e51242298c0a2825c8203202c521897f0bc61b544ce867701e21744057c819077d016e5218a310cee2102020ca37029a14242694025836e2102009c01314360092009c013004a26f44d38a39020200945208013147626bc4db89bd134e14c451c89ad1466010402d816702da28dc0838a45133202ba02dca39004a14c44d389bd136e28ec0098a41135a28cc02089af020e29140288a3710ba266434485c700b6041451e4101946a1ea42c58679130e058429f40af8d1205e43bf405b88661fcc2be404181de036c521867d12fe25740904013802628f452083e50331004e51e8a39004a26dc52080130082016c51a8169147614c40808041015e05dc51c80251482004c51d853102fe05ec08e833902d210cc4d180fb0339047651981470231040651b8107066629144cc89d105c6268c4018a1c81f728d44c387a90b12049a057ca39004a26dc52080130082016c0b48a35147614c41fe8a330866268c0838a4503be009451d853100a1016e521825103e62872020ca3d147200944dd8013147614c452089ad146610cc07d8167146e21740808a17020e291408f8999031213a4635806b152a19cc5e7827103da05b44168be31bf20f744d789b7137a3384389819d076a099c132825b078212e405782270d160d4408e85c50bd604bc11c85d10c9217741018041004a14c40b540418856218c09280410b1a0f9c3d2875100b504960f081d902a902be71e8167146e29144cc8e4d1ad20bac1388483053e10742b38a8f098e31ac0b68e6f0002202c0d488a90fe6231c21589d110c636ec65d88b7010a207c62c84891986364c0d78d7d1ae205246c284d114fe18d46e1867b09c224144ec8e67015e398c7298e4109de28a41608c7f1492291c0c5815481f728ec0128531148226b45198a39136e26bc080812510ba1f040098433105a2f8c6fc8a1707ba39bc4de89bb134e33846b48bcf05d61c4c39c8051048e0e441328c6b04e207b4653825700d6120c05b885702ea2a3c6b884c7099212dc0838333148a06741da8999078212e408f8e3d01f629144cc8e4d1ad235c4519885d105a2f8c5e789630d721ab413e836318b21f5c3f98dbb09ee32ec2e381490dbe1bd42688c810c6a0b0433d86631b86138448289d91cce02bc7318e531c8213bc20b8ccd199e147c3408769052503ee096843310ba291408f8e3d133239346b48d71105a0f747378bcf101606a43eb88a9085627446dd84f71976209c4bc881f18b205241f38d9309a217446be86350c2a08bc6c2867b058216542da8a7f14521c9c6e1863b09de2294270831101f504b629a82270d1604742e285eb0ba2192437782030c3617cc31b8767043a054c0b58a510b8210aa092ca3700a104060808a3c823f17b413e82688203) (ReplayFast.packedGroup 6 0xacc098893a819b28ec51b808b00a101d61ab844280db0e241be405b87e2027430c40358026290c4ef8e3b19c235a45e782eb148237e451d80750a6e14cc73788dd006a254c406880b147a35f44a48a6b13961b2c00f850f0686016c0228dbb039a049c5208013148601d429988dd0a6e00d44a98a3d101a202c4a48a6b07ca1b2c1a185e7078228ec00f89df1396143c02281cd05c60f4c02d8dbb093e373c6be81171cde14a4290806d1bf238ec6708d69179e0bac3fd82b3123a28cc5f1897b02020e141a9882d038e024463581ed067a0c0c2418567118e0a7c2fb8a8f098e122404f85cb0f8a316446c80cd026616c406d40cd88de11c4054c95f1351027e52189531016203417188dd13be2ad45508677098a04142f140359486004c52080750a6623747378537147637e471d8ce11ad22f3c1758a3718da0984045833709060a7c20e809f14d61d0c3a289a304a2017c01a863d0f0e2a3c6dd84c50276131c2448749019a290c51b808b147609840098a4100ea14cc46e853700da027c535874504a21d0c4d1863d098a1d246708bcf05d631b419b813b194e1e1c1278df9029a206c4d88197073e316416a820f081228dc5e782eb18da0cdc5218a6b00be2a3c6b488dd0e8a1d0c4d180351b7605246b88483053e10742638489197609444168a3d146e1e1c6368a431cde38ec6b4889917c6121c1588dc309c2241405483c507d235f409e863a819b291472680070a9e0f1462c8a79147a35f416a8725134a083c3d0812c8153163c51b409f948623740398a3c80eb28ec5218147146601d404f8a45019a28f4054802c819b290c51d8a3701160142055c43310ba047c42c80d907f102a6219885d01e1027e51e802d148601d4520809f022e004c51d8147146610cc42e80f11c9e02a40b9816f067633845e782eb019a09c406a8d6918d6017c54784c700d632ec0f68cc3035e35f44d2831b1ae2361446e81211cde2f8c6fc8e3b0e2606741da826704ca096c1e483c108e202ac2e887c518b203bc29182851b860f946dd8903006902ae52184331afa36146b48bcf04e231ac02f8a8f134a237409084e714fe13f405540f18252202c4d180d984fa0fda054c013148601d451d8147146635f465d88dd1cde045c4168be31bf238ec6708d69179e0bac39c8051072231ac13881ed194e01ac02f80d502ea111c5478d71098e132425b80f501b208e407885d10c921a040ac80a710161f7c158828b006a09ac2688dbb18b218d46e1839d09c218ec27780a881eb290c46e84330242139c6c28a7f09fa02aa077ca7f0ada13ca066ca43022e0552054c905015102ae52188dd086604847378df914820ca41f2819d1206033204fca43147628dc045805080eb28f4520832907ca01d416f83f480eb004c5218a3b028e03bc07a8a4301de045c52083e5065228ec036850905661fdc048807502e605bc463875f0156129203aca3b0566290452188dd0a121fdc0488147146603bc42e811707ca0ca44bf806d13be1f0403a8999065e153c27b809f0bf60fd4481810705d21d7c4a489b902ae24642084107948623744bf8a411476051c519806d13be067439c83b7024a1d7c26c8136813f290c51d89df01de045c3e08075028e28cc08382b3148214243fb8091012a045c1f2832907ba051c51980030b2a04945318599118205143dd809e820f1c2412581b281eb29041f28a4311ba240c07a40ab81560ef203aca43148228ec15985090fee24741c2832907c203bc08b806d14820ed438983c9040201d2077ca43147628dc028808b8306059c045406d9bf229040098a4313be38ec6708d69179e0bac47b81070a6e14cc7378a3b00da254c406880b147a35f44a48a4b13962714287834300b6007c0228dbb039a049c52081070a6e23dc0098a4313be14cc0368953101a202c4a48a4b147a28ec00f89c50686272c2878045039a0b8c1f283d300b636ec6be81171cde37e471d8ce11ad22f3c1758499056628cc5f1882d038e120c14f841d020231ac0f6806b0ace2a3c26389a5091203bc72f8e6108920412077c0db01de153c3558e4f0915049e5228e4d000e153c1e28c5905a615dc06a8a8f098e269424480e502921a140438725013a0b7206dca4312a620344ef880b1292271402d8dbb1ad22f3c1758483053e107426384891396292c4bf8e6f1c76036c043814881b7039472786331196036a080c80d1016252451e8a4312fe277c1308167029a130c127820504ba1ebc2f187c70cee036e08e810080db28f451b801311ee290408385330a6e290c4ef8a3b01b6292c3a2825102ce09843a189a313ca13143a48ce11ad22f3c1758c6d066e120c14f841d0aee2a3c26380351b7612244bf896b0f0e39bc6fc8e3b14aa0e7c0ae8013020e28ec06d8a3711ee290429985371486277c525874504a2059c130874313462794262874912fe25ac52a839f19c235a45e782eb18da0cdc241829f083a15dc54784c7006a36ec244824f194e1e1c65d8e6f1bf238ec44c814d103628cc5f1806b032e20b40368c591ae2052424382b11b861384482812707d218ec6be813c82bb29147268007078a31646be82d5134a021c6b88d85025a153c392412d8d0a0c02093ce5f151a112c22740db91ee28f4039ca37148625fc4ef807301b603bc2a781b5148a0534284812c80e7)))) (q (q (ReplayFast.packedGroup 6 0x15c0458d7d1b0a29fc51b878706420c9445e80a719762992047cdf91c7a134431a8e4d1cde35a41588dc305ca127c25c84b3064235f45144011946a05a400383b3148a25842878a3b04c205343a38467089e023c0c1817b019210cc008408f946e291426189b1114211a4448408b9c9a38f46e182e5012612e41f18111020501e651e8a3b146e023c01e808b02d228dc5208433134601e451d8a3700a1023e5208a330d4e289c046817b10a101e651a87a90306057c03c408b946e28ec130871280f3060c0bf817b01f60cec0ce403d947a28dc51d8261148200f42998e6f0a52148400980df1b9e33846b48bcf05d631b419b8483053e10740118e3d1bf200d404c8187146a31640b3878705aa093c6538a6704a6215c16283a71ae2131c26484b700ee18d403c8e4d011600d4520803d0a4214a451d8013146e02640c38a3500f239346708d69179e0bac636833709060a7c20e8ca710ae316416a878714ce0e9c26382c51ae2132425b826102ce093c12987af052a20b42998e6f01be008c71e8df90bae23141f38cbb0b0e29940418be30126015c0478a3700ae024c01c821907c609d2047c0a70516039425c83e30545022e6dd849f029203942fa84b9120a0c844ec83871afa09da041ce4d1c7a0bac51b8c6d066e120c42b82d50f0e299c1d382c51ad20a7c20e84c71ae2132425b8dcf05820ac414582a11b8a03942208e5f1cc2250c3404079946e0984563816707ca053407385090e8e06e415d88b5010501d65228e4f084e039201eca3d147601d451b8a4107ca00f451983290116060c03c408b946e014203cca350f52057c481819d01f501d651b82610e2500f651a87a914820ca41d882a5090206740c1817b02be1d7c07d808e80472904009803d004601e44ef80df0a66292c3a2807480f328f401e80231476051c51980ab148a045c03c816f00d901e601e8023006a28ec0a38a330156291408b813100d901d64ef8a4b0e862ad2036ca4106520f9415982bd04b20ed2011ca41146e022c51d8261049e1ebc01e801300f2008c51e8a37007a01e406f8a410a6614a4290808b1476098412787af006a2b1c00989df14961d143a189a313ca13144f8897f07ba28dc19483e5013210240e489fd00ea270c05186db132e14ec442888b10ea160408480b11132024c02b806d0206233432886108163277c2098593030a193c10f87cf0baa1d2c3b5885f1211008e06f853313be292c3a2874313462794262897f07ba28dc0458a35016219fc00380eb118216ac52289fb13ea008c40d4079946e022c51d805080eb21642f6406d84961c3436689fd086625fc4ef8a4b13861d0c42c8875110e0fe44d181a70bb617642c086db132e056c3378626807b004c4ef8035063e37e45208ce11ad22f3c1758dcf00ea037c29985210a5239bc1ee897f007a045c4a982e3101a202c51e8d7d12920f944e289cb0686143c57a8a3b016e143c4a982e3147a0f941e9880d101625244bf83dd13be00d4045806d04c20a5403c8a7b13e627e4127853b023a0f3437387af106e17942a240b798d609c4241829f083a02dc1e1807913e627e462c80e11976017c16a8dbb093e007c0228a8f039a131c04384891ae2052403b8d850bea2414189809b1c9a19ec141828704f615347338aaf12ce29fc27982c700b62f8a05bc34307ca148429980df148a0acc3ec88b506e602fc048832b01e2231c1c28a450566008430c88d3027205142358421095a15cc1f78253018e068204dcd85008a290400f81cd093e0f946e78df91ad22f3c15987d90f4e0e145198be30efa20b416084f31452042a036ca45147a144c0d5811a807b01d40098035146e022c51d8261049e28f43d78a3704c233846b48bcf05d631b419b8483053e10740458a410a6639bc294852101be0c7c04c81871afa28d462c878704a62b1c16a8a67194e159c16283a71ae2131c4d284b71b0a01dc05b88c5194e28dc14a882d14820f946fc8bcf0bae32ec19480411c9a00f45f1809300ae040c328815910a616e429384f500d900f66b48c6d05aa28dc17583370f0e299c1628d71027a044c6e2822500c200f404d40b794820f946e78df91b76127c1948041029239342fa8905062619ec141828704f615347338aaf12ce29fc163887f09f2186204dcaaf06260c2a03cc6b907ed01d651e802d148228f403a8329033901d65208a3d07ca01d417183b680eb290451d81471466033442e807912fe20b45f18a3d07ca35f401a8ce11ad22f3c175895300ea1d0c3a289491372047465d87df0e0a10441948189076e1c4c41a8c5903220ed4130826504b6329c16982dd00e21a04635828102ea215c39580b70382204c6b884c7134a12dc03b80ee80eb290451d81471466033403c897f07ba20b45f18a3d07ca35f44ef803519c235a45e782eb076e1c4c16d826104ca096c6358271013601ac241829f0ace107454784c7134a32ec66181af1ae20c6c03b832903120ed4653872b01a60ca41f282370d721d7c1fb8341012201d452240d381de08cc06985cb0bf6287c4638a450e720564493852d11f61f34265883481e30cc41a240ef9482004c42e83c1065201e4737882d07ca373c18f8df91ad22f3c113870518b207bc1588061120a0c4c077896707b62af40b680d9064503be1ac8ab308a1036617082db07ca) (q (ReplayFast.packedGroup 6 0x28d40b486ad130e0f1c29e8433011d017e50186b90d7e074202dca450a1228cc131806f148a10d404782bf013a013617d824480470034520803d0a66004c06f801110ba008c50186b903a1008e5228013002200f406f8a410a66003401a80231c7a28ec29485211bf233841f282b3013214241948547006e098c04982d1013a23b41bf80c3070201340ed8103022a27ac23281510ae61d9201bc0371b762f3c175827101aa35a4635805f151e131c2448a450a12127c2138e4f197610cc7378be303f601ac66181af1ae2052426482e51b860ac402d85791536025c42c89f512c1025e5f1885d197610cc41683dd179e1ae435683f9134631644b08519058227ec44a888f12f232043e786e10dc6152202dca45084e393c262846b1afa13546c2812c806f217421985d7118a27844268a4b12c20e8c4a484510fba21ec01b400d948200f429980df002200d41f28a3b014628ec520803d0a6639bc29485210026037c00880231c7a37e401a8ce11ad22f3c175800d18d609c4241829f083a016c6708d69179e0bac006827109060a7c20e8c6b1476373c520803d0a6639bc00980df0022008c71e8df9006a01446dd849f003e01940c38a0318b205b416a809714820ca41f2852105662a04284891d066203641f08385134200841dd8a63069a0d4c4b284a7015222c204bce4d197615dc54784c70912199431a8ca7195e330c0d78d71029217d407289051cbe39844ec8943070e2964534808480b728cc5f2825f085e098c1ff8097148a39340c38a0318b21ae435f8ca705aa32bc05580df10822584194850f00b502ae42b8dbb151e007c263848901ca052416285a102e9028e51a81690f52162c00386ad130e0f1c52285790a3214f42e582b30a1212b4171846b02960f4c1f38374812f2a0424940859c82299444f406d8cc6259a032c32907ca148452282b31502142448e833107c20e144d082e102e60084531846b096202a42b9405190ba0f944f0806d148a14240328743129221043ee805112390196522850905660f9429980df01c222bc06880d706862a6c3ec88b506e61314048846b143e02e2006ca3b14820f94009803d0a660f7473785290a42037c00880231c7a00d46708d69179e0bac0b3878704c2026414a824f194e061c4cc8a030f5e094c14084bb18b21be437386f7083a0b4c6578857151e131c0368dbb0652007c00682c505ba126404980571976330c4c58ccd199e156453488070ed21a940d2818d0bca0f8c4c8850f129a22f441d879d0cbe06b425381d307120a6c2e4400d94820ca404c899907ca37e46b884c9096e0524006829b056605c472685c701ca143c4fc8e5f08be12e40918065128a08fc23683a108a50036520832904c20f946fc83e106f612e4354815101ca12d47268a810a12053419889a1001a25ba036c53301be280c35c885d13c2038442089e30e8a252428784510fba0ca43bc8051871223ca01eca3d00a228d43d4803d002205a435682b700da12745198433134603e407d406d807a014451a8011148202140288a350022004c356803d130e338451d80231c7a37e45208035084e01b451983ed0232240c0f889d11332023a042ca45133202144e8843305c60464519408f94660fb41598509085e024c235837e80db28d46be8e6f0d5a07d438e87a9056e05a41ee8d69179e0bac2b48483053e10742bf8c5708661bfc4d183c7010a36ec4e880fb142e393c37888c118d60eac16a8a67010e32ec2bb80971ae2052465384c7134a12dc142843f085901460168011007a28ec4d68a33086620b45f18ce11ad22f3c1758e6f00da2914726808518b20b4c16e807109060a7c0518567083a1d0c54784971976131c6dd8cc3091206bc6b88149011e059c028408f98d6023a051ca3b135a28cc008803d086601b4522808518b2028a042c9990109028e01e806d148a004c0678dbb19c22f3c1758011147626b416980d51ad215dc54784c709120b7465d8a33105a2f8c0388cc3035e05246b88e4d1cde028c51d816700a1028e635808f94820ca41f28a3b135a2f3c16e8035031228cc4168be30022008c71e8df919c2004c6b487130772099412d83c109720a146538dc3036207bc158406d806a28ec540806c810b1154248403d802200d401e8a3b146a05a42008085148a2664242408594820ca42c587a90a121fec0368a33080e052c05689d1134612ac56c403d94820f9401e8e6f033100f6520832907ca00f416f83f4807b004401a8a3b00f229144cc8ce11ad22f3c175803d04e2120c14f841d148228ec4d681ed0ace2a3c2638c6b00d6004465d8cc3035e35c426484b7065200d40c4801300f23934519882d17c60f940118e3d1bf21c4c1dc848504ca096c1e08c5909720bfc6538663088e07ba03cca8100d9013e5e78663014e1cac2468616807b059c51d8050802328f452080790a66004c06f803d146e00d40088079002600f451b8023006a059c51d8261049e0a546708d69179e0bac51b8c6d066e120c14f841d1482329c42b8a8f098e32bc12982610f0e14cc73785290a42037c6fc882d011e28dc520825304c22b1c0b385290a4205342618747009e06e40e2818f032a03c40428469045a0a9c14e839b087a0b2c275831d1161023e52281871386316442682d51b760b1424481491ae2023c2438be307da) (ReplayFast.packedGroup 6 0x2a3c66184c7091200346708bcf006a0024044802f153e037c01c8a0314760a543568c5900222a3c16981e503c629043af83e507a60ca41dd801f1bf223a43c38235045228e424c84c3029a1424159854705ba08143fb891d045a0c640fc8353047601540b184a5017a036a006ce4d00820034004808903ca078c0178a9f006a0a54520875f07ca0f4c06f8a030dce1bdc35c86ad11d2266442e8a3907ba08d411081e912fe277c4a986cb139601f4405810d079a27cc4fc81bf0346163421d8623077e0b3c034867d042e2044484400d9c7a003402b8093020600c4403898b0292039408784b8801b373c24f8dbb1ad22f3c17584bb083a131c24486650c6a32ec51c8023001a35c40a4803b01ca241423c89d9117a0e1c053806d1c8101064748a391ad2290c71d897f078a04740728adb0d02117201eca35022e261c3568a4314f6026201cc009011228ec14a8a9f01be08d41148035005e28e40f48a450132163c261814d0a12290c47b820502a6277c4a98a4114c6272c171880b0a8e0f9411d809f081a0f4c06885cb0fca02ba01ac089001208f4520804107da002451d81e303ca1d7c0178089153e08d444c8a45030e28d451c807301be07a428b83430776216c5358a431bf236ec5e782eb146e31b419b8483053e35a4670841d194e215c54784c709121e1c6578c5905aa0b140a484d11ae214a42908e4d00ae08841148e6f056a024c0818cbb14ca00c401a85fd007a084c01c80c0807b029c331808b0552182a01ac0091476329c51b802f0082022411a8899148a2a7c0c38a350f0e31b45e78c5905aa08a403980df147207a45358a4307da078c0f2875f0a2e0d0c1dd8cbb14ca015c15a809302061944466885b1bf236ec175833709060a7c6b48ce1083a215c54784c7091232bc162814909a235c47268e6f0e1a188c01e80710b0200d2018c047006101ce51d8089001208a40208235113229140c38a35158e078c0f2875f07da148451b832901260eec1e0807303fe28fc0dc4073801e012453140419482002451d8089005e28e40f4808f001228ec6538dbb179e0bac51b8c6d066e120c14f8d6919c21074519882d17c601ac2608567151e131c2448089153e037c0178e6f147207a43c382c51ae205246fc8cbb008229ac5218e3d00f22914726818718b2121c3318dc305ca397c730847f08fa0232020cdf91b762f3c1758a3718da0cdc241829f1ad2338420e8a33105a2f8c03584c10ace2a3c2638489001228ec6538787058a05242688d7101122a7c06f8235045200bc7378a391b9e010401d8a451c9a24144748187062601cc62c84870cc6259c0378aaf1c7a0e4a047ca35000e291400980790002290c0a185cb07b102364a18a69082d02260048a3b03c60794520875f14820ca41f283f480ff06241f2832903c607943af8a9d066203c428485470566231c010897b0fb2186416483e108d207f40fc8385027216dc0eb8a9680f30cc40094071946e333410c81f7038606e2029c98714721ea42c583e70b96069a017c02f148100ee6e7849f0be900be29982df07ca0ca41fa4013953a1d1c3ae400d979e28cc5f1882d084900260068a39012e002400d8a3714362b345228a3d1476006c51b882114661262004ca3d1482003451c8097002600244108a3307da0ae45218a1b159a2914198879b0e821af451d807110de1e4c0178a8100a608c4065822300760234379405391ea0fb414483f904661c8402980f080e3003404b8013143628e400486bd0af2131451d82b914862b345228821011e2902029c05301ed00be35e874114361e6c437879311ee20845198acd148a28d41d781f5130e04bc37682910a22240c119885b0e42090407b886d109d002e2c58987072e19d437586dc801328dc5208013012e28e41ee800d0e821e6c50d8a3b00120fb402b826d015222b4522800b13fa23a40658071039615e40e889d505e6264c4cb8237029e16cc3aa807f005d002651d8a371472004c04b800d0572290c1ee8741143628cc2ff843304c201e400488e90512291405180ca8013292c4ea80990a2e136c00488851116155c2bc8473132602243e7886881531d0450d8a3502d21acc4c384e310ee01e40e7885b0415028e01d812a80f31d0450d8a3502d2073c4d1808905ed01be482806f06260c7c71d8078813b373c24f85f50cca24141898e4f148a039403c8e5f1cc21e2c0cf8966812f100451e40799c820bd418582f1078a0a0c727818080e3032c07f400d801a28e2037c90506262abc19380df0615019652083e51441016e5e7806e807b188c2c68691054617440e1828f0c4100763428149003a0b3452c8086806b029c312400d947a00d400688e9007a23dc520805b01d228ec032406f82ea06ec162406594660fb452282b30a1210bc049845b06fd016e009800d11d2291446e8e3d161a00f447b8df9148200d46708d69179e0bac1598a3b01320da4284845b18d609c47378483053e107402d88e9148a290403c806480b728d462b87a90afe0b5415b8a671afa1c942b38657151e26943c8805b0dfe0a3202dcdbb0d0a01d201eca3d146e003447488f70b1e28ea006c00d1479008e65d8bcf05a62f8c16e80710325004617582d30906215a006ca41007a14cc00980df002200d40068a3b00be29140378035148228ec011805a80df))) (q (ReplayFast.packedGroup 6 0x37c29983cb147a0f9419485e712a6290c00e8a35004623dc1c1800d1475008e52083290796006c00c8a3701be14cc51e83e50bce254c5218789003a28d40048a3a801b291419883cb146a0954159850900f60d142358a1f118e1cbc01080ba801329141988509001201ec1a2800f0ebe003200eca410036008c29980df003228dc51e8a3b130e0f9452283cb0652151c2f389d10a32131447b801c8047006451b86ad148228f41f2801b01be290c42583d0803b0f9452282b30a1201ec40e8aeb001d006e5208a3d07ca1572009c69b016a089a007c8d31145002e51a8255148a234c09c88f70dae0e0c3974003947a10dc001400983c62a02002c85514f9000e51e8009001e2a7c00780df001628e44f08003146a1bfc51987a90bae14142c5800903d208a411a8013109a292c51d882b139223dc0198a450a1e29c444c88d3027e29045198a3507da03f4002838a8027290400780090452002c51c8003146a1bfc5198533000e291451d81e30025003e0018a39001628d437f8a3b001207940f18a9d07fe1d742668a4080070024309801b001e28e400182b91485006e005800f109a28e44f080030c0a175c00481e91482106c013875702ca28ec522886f0bbe08cc2ce8331012a1182007ca3900060024520823d0456006c51b88211476078c0f283ff0ebe0192001c0091476002c51c81e713c207a4520800f109a1d5c0018a3313fa2914287884d03ca078c3af8a9d03d2046411a88af0d3e23dc52180f106620084230841f03fa0312001c0091476002c51c800f109a07a400180e9148222bc0f281e30579004e24983fe801f002451c800b000628ec0f481e503c629043af801314820f940f281e30ebe2a74194800f077623a41ac837b05561d741db805107fd004e52083e514861fa44bf88dd016a0074194869f07e9003e522802300fd003646380208007002c51c800903d228dc51d81e713c2000c42687570a1e27f45228013115a130c0a682ad1466115c21984050281000e51d8009153a2b1c65381e703ca078c0068e6f146e059c670800b147207a45e78025148a39344748a411bf20f9465d802f01be061c3ff88af052a10e462c8343105a000c5e782eb146e31b419b8483194e215c5478caf0f0e0b541628d691ae2132414f841d098e12dc03b8a65068627cc4fc800b001207a451c88e914820f946fc83dd13c239bc3f4897f003a35f433b88d11b0a24243d289310a1a29fc030806f044a04f45148be3005a029a001c00317c6015c04980b3001e040c024806280072914041800314c500be0048a3b03ca078c520875f14820f941db402d816629a2012ca3702ce130c284881b148206fa00ec8c510aa0092006ca410a6600b2005c009011208f401a8089005e28e400481e9153e037c00e8a6b0022290c522800b148237e40048089046a28ec54f80df005e28e40f4801d14d6290c01a8011148a079450f80f10042148471e800d04523384159832907ca14242a383ff077603a41e08037012623b41bf8385028a11ac10382110ae5002e51a8a41066228ec0f181e50eba1d7c0448009005e261c06f80350d5a138c2c58a390f5203cc118801d045207a41f283d307fe10cc074805300162a8200ecce11ad22f3c175800d04e2120c14f841d18d602240048a9f01be00d40178e6f1b7628e401e8ce11ad22f3c175800d04e2120c14f841d18d6022400480df006a00bc6dd8a391476215c54784c7091200e450186ad18b20b5400e8041003a00346358bcf006a00bc0448009153e037c01c8a030d5a316416a8dcf093e36ec6708d6905d609c4241829f083a28ec6538857151e131c2448665195e39bc51c84990a120acc2138a3317c629043fb882d00b6007c2a381f91bf235c40a481cd199a32ec01d82c3009e24146e2863b00b238f41f440419c9a29046fc8a9f1b9e127c3328ca7195e07940f180df1cde36ec0f485210a52007c19483e50ebe32ec66181af1ae2052401d83bb120a0f0418980411b9e39bc4ef806f00fa35f44b380451b0a297c0e68a7f14ca0372020ce3d01ca276423c84b9070e22f40ee8084807b28d462b8117130e15fc35682d5148638f453d8a671bf2159c54784c7091201d40438148803b00346358bcf006a00bc0448009153e037c01c8a030d5a316416a88e91b9e127c6dd8ce11ad20bac1388483053e107451d8ca710ae2a3c26384890cca32bc51c83dd1cde07a45218e3b12fe277c1e28a411bf22b6c19489cb00fa35f42908529003e29644f989f9134a0b1465d801d1ae2039404d8e4c807328ec04480090072008c520403999c22f3c175800d04e2120c0048a3b194e215c5478d691b76291424c8a33105a00d45f18a39195e31ac0358175029235c414f841d098e12240448a9f01be00bc7378a431c7637e43fa809c80472914159850903ca078c11a852106520f942a380f10ebe24743fb83e100420e140fe81f9144a11a422c81390e5215ca006c08900122a7c06f8035005e28e400680110012022451d8a9f01be28e40f4800d14d60264521401191d2017a006ca3b0112037c01a802f147200f4004808914760a544168ce11ad22f3c1758ca7097610740f281e3153e037c11a8221045200d40178e6f1b7600e45018a411bf21ab435c85210a52007c3af832907ca31641dd83d305a600441e08cbb195e) (q (ReplayFast.packedGroup 5 0x29041948019146e2904004801b0a5e14cc06f8a03000e28d400982550d721afc3608ad1002223a44cc85290a4228f41f2800b000a003c42081bd156a268c0f483710002149c127850f05361de412d8067146a0e0c1f2801f001a2a8c1ae835b045a11dc4da400b9482006c29980df003228dc0048a3d07ca004c0038a3504aa280c360800b11d226641e585e70706005400b800d0086219c01482db05560a5c0d1842306ca0c3200ac019146e290400d80df0a6614842978009133223a4003801114061b040098a3d07ca0f2c2f3840b146a14a412a83830f12007c0058015045a04e445f81d503ae0544071836a802b0f2c05080bb0335004e520801b0a66037c00c8a37001226645218a4d05c60c3c51e400b94820ca4520801b0a5e00244748019146e266429980df000e00445688a03146a1b0435f86b904aa28f41f280130016001400788411542268c0f483710002149c1c1824f0a1e0a6c1b98091040216fc3af8223007e00840508a6280270f942998007146a095406f8a030d8223a44cc83cb003e179c526840b148626245458789002600341164013948604e41ea80a5117d003e297853301be001454d8853115d002e521897f12a623743f4880d101600140094009803a28d45208a3d07ca291400d853301be006451b83cb0652179c4a98a430662002c00484c5001a23dc0128a3a8013007451a800b008628f45228a410036006451b80df0a660f2c1f283290bce254c52182550566002420389210ebe0204076802b00ba0c1a004c01d146a002c00a8a410036006451b80df0a660f2c51e83e50652179c4a98a43001228ea005c00f1482006c00c8a3701be14cc1e58a3d07ca0ca42f389531486002c00e8a35148a00b447b8407089a0e0c01180270fb100b60078a410036006451b80df0a660f2c51e83e50652179c4a98a43003a28d451d8025948a151c012400f9482006c00c8a3701be14cc1e58a3d07ca0ca42f389531486291400788f7080e008c51d8a45056614242358a62801f290400d8019146e037c29983cb147a0f9419485e712a6290c0078a3a804f0d741ad89650729008e51e8a41003614bc06f800b13c2292c51d81e90669003e52285090a8e003a006ca3500860f2c12a83830af21b040188867005203b409a8081112d002e52083290796006c00c8a3701be14cc51e83e50bce254c5218789003a28d40068027001a131452083290796006c00c8a3701be14cc51e83e50bce254c5218789148a0cc400e8a35089a125451d807b068a002c50f8022804f28ec012ca4506620acc284807b068a116c50f88c70047012c010804c801b290400d8019146e) (ReplayFast.packedGroup 0 0x51c80031476))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400600000400000200000000000000000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400600000400000200000000000000000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400600000400000200000000000000000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 157, 182, 205, 206, 218, 235, 243] 0x808000400600000400000200000000000000000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
