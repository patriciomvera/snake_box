import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111d9)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f841) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf4de2258)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1025fd260)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12589a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5a034)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1288a0)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1005f93f0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeedd63aa)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f82e)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12d8aa)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4d897) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe45c1380)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf825e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xda1341680d)) (.fork (leaf 0x1422744c821) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1161a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x12223c46889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x105147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x114197) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6604c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1308b0)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb215c2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4768e9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12b8a6)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10c169) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439833) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc758db)) (.fork (leaf 0x1422744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11718d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x103e00260)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151d9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xca58d240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac738af)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4246)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeddd4254)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b44682d) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12789e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc6d8623e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf55e3258)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c728e3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10a16f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130830)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4781f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc8589310)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xba1540e815)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfe5f525e)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f87d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1035ff3fc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeadce252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb836e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12581a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf83ee)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021e43a859) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7c881)) (.fork (leaf 0x14227c4b81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xee5d53a8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c434831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdcdb2362)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101df)) (.fork (leaf 0xee1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2944682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x117197) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x13224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf45e1258)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x112a23)) (.fork (leaf 0x1b62744d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x17e2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2844e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x388a153c37b08d50a966ac83191ab50a6e6f38de9119e234409242998e861d1c0be42978582119a149c62511e10236046854913490a466968d40851f368409c8da284fb392c13e40ed934a082c076428d86f6118a129c2531cad09f61298e5484bf097c4d8427b86c226ba13cc61f0c02088a13bc95f12b226fa139c5b7147216e2137c5630a4109ae23b846484bf0bac50982ec84bb19e4338425b8cf219f44df42599bce0f246f442579c7611fc71e42558fda26fa129ce4f027e3942128c56d0b09093e31288f6849b1cb44d440c5818a036c092424b8cd2296433542498e5a26a2122c0c9024907960f289aa83eb07d44d841e183c226aa121c7ad0d6a15b4290423d8f56047a11dc9af045e285c150422f854a26ba0f5c1eb135508961348263023907be13881ee844704b435385e70bc508864a48934843f1a4434a81f2843b04b42f386290bc508660f58a0703c9085e18b8313024108564d9894112b20822109c7270e5e26fa104c9b3127629c449b41f38fc607ca0fcc839106a26fa0fac1030f7a07ce3f3812483df09b408e41df8ce6295433641dd81ee03e409041db92ae252423441d9891a11820eac46103a70b44167811c820726c43dc81030f79074616482c70239073e15582b10241073673a8e8482ef05dc65041c982ee327a0e1c177193907060bb8c9a828b05145da41b9828a2eca0dbc145176106d60a28bae836705145d6414d829a2e9a0d8c14d174906be0a68ba2835b05345d041ab829a2e7a0a8c151171106a60a88b86834f05445c2419d82a22e0a0cdc151170106660058b78832f0574591419582ba2c820c9c15d163d06460ae8b1c831b053c580415582aa2bc20c5c15515dd055e0ab8ae282db055c570414b95a605b40a58ac4831305b4560412f933a04ba0c3c9a5011606161af80e8830717ec33841818cee17ac32c417f825614b43cd852082fb03b44d2417b996632d40bcc249135d05de64a8001192d05d65c585f1171905ce036806682e321e443d811e82bf25f44754021935a0a04010828882b32be457d81538a6e26a20a8cb7d025a2dfa0a6cb9b0c0e2e720a4cbb71772051e31389a6828b2ea409b8baa816b15cc05a89aa81cb2da45b389f1167903865a880e116a5002e0058b6316a22d4c0a1800b02b605745b180e516262c8c59a800b02ba053c5b180e516ca2d245a58b3d16622c840b88b1082872c9c4f68b2881cb2d4c5a88b0913c22c2a005c17301ca0574592815b162e0564583815515ee051c0a28149029a05440a1800b1d063a04543400b80162a520a1c143154505460a88aac829b053455d414982922b2a0a2c14515b5051e0a98ae881cb05740ad814f02aa055c59c8b3b164e2ca45918b13162a2c245858b0315e22b8c072814b028e2b0c5628abf1566023c55840e595a62b3456780e502bd05ce0ae815b029e2d345a78b3d02de2cd45918b1502e32c0457c89dd15f505be59e8b2713d22ca20b6c16d155e04a4558416d828e2aca0afc5a31349057658c81351635056e0a781591609053e0ad815d029e052c0a38ad515ae2b3c5618ac5157e2acc0448ab082bb055c572415b82aa2bca0acc15902ae054c573415982aa2bd20abcadd00062b7a0aacaeb02562bb20a9c145029e2b620a2c149028a2b220a4c14d02922ae20a6c151029a2aaa0a8c15102a63a0473f8a8482a7002c549415182862a820a7c14502962b1a0a2c149028a2ada0a4c14d02922aa20a6c14d029e39fc73e8a82829f002c548414d82862a7a0a5c145028e2ad20a2c149028a2a9a0a4c149029639f473d8a808297002c547414982862a720a3c145154a051c0a48e791cee29f20a4c00b1515051e0a18a98828b05140a38e7b1cf229fa0a3c00b1519051654d814393422a5a005c99d151100260048a35001505060048a33001504fe0048a31001504f60048a2f001504e60048a250015001e0048a0d0015001600289cf000d04de00289cd000d04d600289cb000d000e00289c9000d000600089c7000504b600089c5000504ae00089c3000504a600089c1000504964d1899f137504864d0899d1371047e4cf89a3136d04764ce89a11369046e0058999001104264b9800a820f1e2400341038f0a001a080c783000d03fe3c0800681cf1d7400140e38ea6000a06fc61b000d036e309800681ab183c00340d18c16001a065c55f000d03262ae8006818b156c00340c38aae001a05fc555000d02f62a980068177154400340b18a36001a056c519000d026e28b80068133145400340978a26001a04ac511000d024e287800681231434003408f89ba000a044c4db000501fe00384d5000901ee00384d3000901e600384d1000901d600384cf000901ce00184cd000101ae00184cb0001019600184c90001018e00184c70001017e00184c50001017600184c30001016e00484c10015016600484bf0015015e00484bd0015015600484bb0015014e25b800880a312d4004404f89260022026c4330011010e218800880730db4004403784ba001201ac221001100c60a68004805f025c002402b812a0012012c08f0009008e02e800480430164002401f80a6001200ec04d0009006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6d61c98cd8835f06bc0da817b197506d61cc8cc8835f0e4c66b41ad835a06bc0bd8cb8835f0e6466341ad872633520bbc177035a0eec64241ad873a324a0cec1c9033a0eec641419d873a32420c8c1c303220eec6404191873a323a0c5c1c103160eec63f418b873a32320c4c189036e028c5c981ae831305245df416d82da06d40d6819d172105b60a48bbc82b306441b78159031605b40c4839e83ab26cc24481d4876f26cc24681d4875b35646ad833f076d0d9633b836486cf1b6436b88aa84eb251c4a68949075a0eaa04ec00104e902164d3867b06cd019e095809d010a019a18ac94706290a9e4d98477054d09ae4d982c108ee09ac503846a86a309ac4d9431b82520d42187c8b911760c6c1874123825a058409d812284df04ac13742438256090a23ac8fb121623c20c0c181134d0b4e4d982d303b111a62c38a3d0b19119e4148a4b1061079e4d582cb13fa079a232c9a90da628fc3684463936611ac503846484f321dc13c446188d226ca22dc4611365116623589b288af1b3c4d444558d9a26a2227c6d31351113600387508893196c4d342e785ce26c2222c0010ec104fe09f897688871c644d544418e2e26aa21dc1350ac110e63df89b0844f000411344378f7a26c221ac0030a390dce096812285cb0b944d842e985d226c2175c2eb13610bbe17789b0827304e41b94433826e1872218c12b00cd0a0614089ac885f04a4013427f84fe26b2130c00504c110b609e843880c3000c030442b825a178a14fc29f135d0a2614489ac850f0a1c4d64283850626b2214c659134d109e32a89a6828305044c9429d853a26ba212c9371365108e49d89b2801300244ca4421926626ca20fc71b1355107636589a8883324f44d94417926a26ca075c0eb134903a607489a48823118c4d9440b83ce26aa0f4c1e91355086610c89aa880f16dc4d243fb825614820d3c5b31349064e38a89aa82af002425c40a3834e028c5b880e516ce2da45b985c7134a2d4c5ab8b4102ae2c9c05a8b2882872c9c2bd8b2881470fec0c98b5316a2050c0c98b5107f6028c0ab8b43165606441b78159031605b41cf8189157a274c55f4143967a2d040a1815681472c9c0518b28880b26ac38b8a5d0e31100e4d48535129217c4365440197d619fc5f6437f86fe0472077c0ef1349060e33b818281a3077c068867b02490a863f787f7137d008e4d7829d054208e40118120873f0e7c568419383262d6a12bc2571c850ff612b8e4087f7064c5ae415982b22bf21b7c36f16190fde48588f287eb26a429983eb93521c1436743cf8832102c4de43c79c2a245470b42b39a120acc68543c5987a1c2461f43c193521c0c2f586d2877f35643f48d5a877b001409043bb98f6084463c43b9989630f45048c3e876f1fc44df4285850a26b21d9c417135d0ec64d6828913a20a121d7c23505cd0eb611a89b08753250c4a089be862b25244a689b1046a0e8a188c7e50fc226fa15dc23508ee0e8a151c6290c5e047a108c741135608443a589a48333071c0e2811c832b1814334418d854626ba0b7c37b07e60e8a0aec12909cd056e31c8633023d05464d486d314a21b3a0a7c5fd0e061bda0a6c79b0f2e047a079c9a502fa277c0794145862a0c444de40e19a120aec68540dd905629b4413400b87520eb40a2814d02aa2e640a88195031a002c0a7815b02ba2de45b38b7b164e05bc06e8b2916d215f457d40dd96022c540708b29164e2da45b38b09161603742c889a481c32c8c5888b21166e2d240708b5e831b0634598819901ca2d120cac19901ca06545a48b6100162dea1d6c14917850ea65ea8bc4835305245e0415583520ea40c98b6102aa06545a543a996ee064c5ad8b5116a62dd45b489f316cd064e0aa8b47168a05bc0abc14b165905560a5818d1665052e0c983a9075a05540ab839f02950eb60ac8afe87530dbc587439f873e2694567850715990e7e566804b159d0e76643800719110e66660800519850e4e667878f19a10e466c9827b1b290e3e70482f31c15095e12b8e3d08f238ea12bc25713650e1673281411ccd065e73680091cdd06560c68b37032e0dbc0ad8b12831b06541c2815903190e161b78b1086f326a44a385ef0d950dc611e893286df2c240468b0a86db2d9c5b485db0baa04921b5c13502410da64d989470d3a24ea13ac23f04ea089a1b3c4ef0cb50d962fd866e86c711e4492846a86c3379c1e78de886b323fc47843518aca13b427343478d9226a2068c66901a219b21a1c7430bfe19a219fcd591ab60a943fc89b0867723b452f88f4866f119c4d9433590ce21a408f43338cae269a05ec9a50b6a02f401bc5c1024900864d6828900420eac1d1803700620482198c0a5014e04720f6c38d0716047205ec9a50b6a02f42d941e383c607b4505871e865f1ee44d8432d88ee0dec236432b920608d4140431b8bae17644df430f917e22ec45c88bd024a17442e989be861b379c4608de885ff1fd43fd812485e7100c4d6426b858209aa025c04b135d0bb62ee85df137d08f63d6823c805300a44d642579c7638f412b894b13610b8e3388a390cdd0b86438886f023d0b7e15089ae85bb2fc460342db8b86171413b40f181e2269216cc9ab0c421c7216bc7c113610b5629182428597078c4d542b987aa26f215bc5c30d221d42154ce21027a) (ReplayFast.packedGroup 6 0x10722b0c0030249157e3bb844488130234078439393561cec1c940ef934a03dc04080ee87e30fc420441d9936606fc0ec452786be022c18140378b7e00da26cc9ad046a0fcc14044a181f603f44de428d936611dc14642e593620b9450e82e6893304dc092447d935615c44c08404878f0f1c26c439f8a4e1262147c527051d05d60ba839e831713f40c541af89fa06ba0dac4fd036906ae27e847c82ab05d40aa40a382ea028a0acc17502b206aa0a4c17502b205220cdc17502b2066a072c17502b203921ddc00b07750e661e3839883930f1c0e441c3878e070a1c8c3c7072107360e684a08937073424d41b78a4e06da0e0c5271b0207022aec1cd1b71156e0e68dba8ab305840b1811c817b05a40b5811c80f7269403d85030179155e382815082fb26941af80ef02fa021c022811c8aab1cfc31b871e86971e7c3d0811e864b20ec1a5431d863a0c944de4287935a0ac401982868aa72da42e38b668aa326ac0b2820503d1153e4d384ed0e5a109a2a6c9ab040e0284205454b82b205d40a4840105b913fe15682af137913ae27f84eb02b915261598cfd19ba339a2a1c6f514c61bca29bc69f1351148e13d829c801705d45e28523001507366d788731b6105d64d38175135105664d3815909e20732293cd850136360a291c155014514862bb854107f5147e4d9896310da082228ec40f07dd046603781190241146e4b1886d127d146608f815b0a2f15e4282815c8a2b1dcc22241e5934a09ec4d58515041610bc07680cd03c9040608088b28a2b011c4d744d78aee15e408f421d92f6135a0d3c11f05c2180c10e408f92fa219449f4089811e02240d34407880e024c0d345139476161a288c5c30b8a26fa264c9b1046e0d2e29a832e84df150413740db883a036c22b424193521cb426440b18482089a04dc09b069626b204dc841136101f6058809b0b0501a603e806882030404455450f8b9617244df42b5856a0482033c06d00cd13864d5820509c1143633b812488ab1d8c222416d9a9a358a0a5c9a908aa293c22b40e5829603940b6425f99ce33f2037c9b100de0c5c12f43299ab20ca46ad450b89be0cca17fcdc71bb502560ca8605012906f660a8c1c8187356417f8d5a8177030c05d8436837706ec0de811c8a13179c08f44fd994608dc65244fb83ee07c44de44f98c0a244c0ca8095812a19c2273c70109cd13ce27989a489ef069421644f582520662279c20b01d1139e38389be89cb35446b3406980d210c2271c9ab041613860b281e089bf23ec48089be89bb244c0ca44db9bbe37c226cc3990722094c1ce818904fa06c226bc91700111356382812489a71c1421d44d1841a26f2267c61f0c46047a266cc1d1861132e29683fa899317ac20e40df8a520fea06ac0df01aa1bea204c40907dd131e29a872d0b09131631289a6898718142a3896b0de50c4e392831288ff255c23f89b0898316fc297858885b31c8416c437f882a26ba189c6210e3d08ce23b837e823326c4119831305dd045e08c8117137912fe29d870b0de9032e06480cb089912f629885bf0b1112ee4308863023d068e4d8853308ae032c21b419f833e068c10b44b9917a22fc092437f88fe105a1bec37d06fd12de1148226845b08b4113438987120e1c08e44b581660d5c19c44b38706124623b846c883f26b441e834b136108de11b89ac872726ac3108721083d0e3e69a8d4e870b34d46a4436f9a1e349216acce319f106b66718cfe8317062c0d642b798863162154cc191859095e60c8c3284372f2c5f141b397962f720d5c1ab072630ba0d5c1ab071e306a0d5c1ab070a30220d5c14903662fca0a4c14903562f7a0b9c12b002607440b94149833605245e64027801e00340948045044a009a003c72b000e0ada0dcc12b0a720b52098c21b026101de24880768297052c0dc416d82962d5c0b6836f16dd066e0a5819b05522d620e4c1c904ad0e661cc82568963378c6fb44af9bca37d2256cde31be912866de8dd0893736f46e744999afe070224bcd551ad912566ab8d6a892735546b5448b9a5a350a243cd051a35120e6838d1c88fb05ec677417798ca05da23dcc6702ed11e661d8c4e88d730e462743fd987631421ddcc0f1849002e0058bfe83732d5c0cd414b8372052c59741b996562d0a0cbce5b032d06c672c81968353396c73041899cb23982051c0a317cd002e051800b17d105560c48bce81470eec0d481b90362028c0aa8b96877706245e9439f83122f420cbce5d032d094e726825284af38dc12b439d9c660ff20e4ce0703910e6670281c88387380c0e143919c02070a0e0cd91038106de6c781b6851f363414783911b350a3e1478da882f732c40bd41b5995e06d20d7ccad035d06b665481ac82ef31dc0bb419d98ea06720c8cc730321062e637818a8727305c1c7cc05070b2fbc0d9cbdb035705245e4419b96da05b20a4c36f029206cc0d58b8f16d6066a0a4c14917750dbe5aa82a996562cfa0accabf02b1073655e8158832f07340cb83851cd5065e0cb8e72839b073415483851cd10aa60cb8e708393072470f838f1c2507261548e2a8387070c70e838f1c21070e1548e28838307041c88d9e83830a3c6d641b7836e0e446ce41b7851e36aa0bdc1b7038205ec65f41c1873233320dbc39319b506d60da81b702f632f20dbc3991995))) (q (q (ReplayFast.packedGroup 6 0x122e314848a852318a41484159816a19840ac4149816a0522072c0b501c90b7633082dc877719841dd400b8cc2002c6078c2684a711e4129427d88f209f2346c6291a511a2e3308c0c8d13198460546878c5234aa0a8c15108ad1a164d9846f0902116201dc03b085d135638184d48ce7026c140463d92d6184a22bc45708ca11fc31e466d9076040a333c9830ae21c7a027c9b308de116402783aa8ccb0b0431a435d91fe0e220abc35d02ad0f0e1cb83c288f339144b68e46877330dc1dc419f833e11e40a2450989da1422331c9b10f2220ec21b4661980214dc601465f936611dc16284108cb726cc166848d098726cc261845a8cb3042c07546578aee377a32ac9b306f616764d9848d06a10b5e0fc82d6856f0d242ce428b86920a2a0b7c23502dd062e15b818a8ca308d4328465389e2269a328c4770755193e11a8288851700cc145421d909608722cfc11f0b3e11120cdc60d11d5050e0cd80b5964e2ca40a180b513490a5e24682968c971234160854c8c87053423345278aba3402261ca29066d066e0cd80e50aa62d4a1c4c8f314d623c2091c3890245007e3a184c2803b007c00e828489330c8c3fa849884870234121448f848e123c29346418afa0d1a31fc191188e3172182c303143a0c1220cc4190841189e30288b681b70fac06d44fd85ce00bc177419189fa06420c5c4fd0315067627e819c88f713f423d417789fa05da301c9630c25106653284188933126409040c588ae10742c18093018917a64d485350c050e4e4d584a50725159e3a186050a76150a161c2c30f3a26c215ec33d057a0ce2110c9b30f320882279c9a5009213ca2a8c5670e461c7a270c8690bd106f662583b9078a06f2079c9a5009203ca1c9c9ab0aa2279c27042d98d2e26ac39d8393149a0b6215acde71bd2234431340e19a12342c07082b48c7b0e8c2bec57d135118ee0b783f3006300c41d546398a0a156a1a6c6a70d56047a1a2c34d0689146e34e851a8c6b26cc2f984208a6311fc23b8422897b14c451b84bc8c6326cc2da89a908fe11dc19245d18ba2175c14d44fd98d60ecc63440a389fa028c3168be08147028c5fc462d97d62fb45018bd88c53348468f82c30f3a26c2313cde70a7237a230fc73b0e86187c4d544078a8e101a311ca6b1059188604681790fba0d7c18143fb8a560fea30fc0b31349187647a8a5b11d5052e4d489490d3a052a301c9a912921cb4353860286e706642f083728b2305342c8461b858216dc2c889b08c33259c004408f92c61a744a3808e87eb0fd406dc0db0249185e4b68489115509563f582548a0f244c28686250ce9012e283804b134918560a9858c8c27181448988aa8be70b0c3cc89b08637018c18d45f18192160a2adc743032914c629885bf0b1511e60d081a5042d0c6e151831a87fb11e41fe8c3d187e30d45048c288a9b178423b846289371e3447641e3837e15320e6c1e3088107060e081cc835f070424d4191832206ba27ec0a317f507362ad81cc851f156c6e641b5851e357c6bc417b836a13f40bd8cf08bbf06d4676455d836a33aa147c28f0ab906de6be81b68b7302dc2f84581854a26c4061868b0d0e0eb22b5c0b50ad626922bdc0b50af626921d9c733135108ee11d83b2866b0cd42f9419394d6064a035c06b0b710e1e031805d0f1a16c20d1c1a3135101ee03c807a82e700340b9407380e6177a058c3870161158628285808a730f642b041e983d226aa292c69b0a4a14e41fd407182a62674038421b82ea086a308c83b0ad220b2307c211040e150a306c78d0f16047a305c961083118264d280f113d603aa1ffc3ff07f226f2026c04d1379181e4d984a5082107b60f682268c07179c20e4379935214d439683788c0335ec0db45f790e621b420845f582c6011e023842e8be7047c0ad85ff0d3217a22f8c0b9023917b627882808bd317a421545e5917a1dd4457442792a605021d2c3a5075615f417984268bc7177c08f45e187020e0c08e434793520d1c20e435b86b60ce22efc06500be1a640d345dd815602bc08e439f873e126a0c9c9ab0e761e3431b81928b9f20ec41645cd9ac616f62ae8d77051d064e2de8192820b04142e389a481db269402480ec8b97162451b858a8a1b19ec28645bd8d5e1ab408f45bb96d22d9c0828553134916e619a8765088916de3ce82c1136116d64d98411144211821edc89907b512a62548987135516ce37c8a530ded11fe23f89a8858f15b4294869b058d16c6489815b11d50d1e53183468b5b30a41e285ab9862311a2d4c831148e209a192c3251361169e4d4872d0781169633b85f90ce1168e4d487030295167e3d187a7023d0b1e3d3854507f502c6163822904c602c22cbc16b001a09c401685968b3b00b414043b9989a0ee46148c308b330b04246832c83d307a44f381e085bf12e4459418d935e063450a82de84e709cc4d24597823a0cc421745958c4613b40ae45938f32164641d88288b03188c18d457f815610c215ccde71bd20d8415c4283935a0a145078282875f107c41d89ad075e26c22bec5f1134d10c604384308ac30f5c09088cf0ac10d161a289bc8af335ec6ef81b70aef156c6e5457585120a14278841f0b090bae50782ea860f0c2450a83068ae726c417789db05d10ece16f822f076605e4455456580060c8c09045639292) (ReplayFast.packedGroup 6 0xe9e2f0865e852f06fc14b43a1874e28a41d043e599be26b44d78cf5056603121efc8c50a21025e04b8584878f234429c431f9ab2356c18f832713790676630819c86ff1a5c391844286f32fd434443578a5a0d5a1b7cd130d190646623819086cf15b42c843578d3614821a5c69b02fd064667e8c5d0322339a0f2c1e51bd10d06381843286730b7460f432f85ba0aa2169cd591ab60ca4169431399d233f2169c7fb09310b2e689868d1a710aae13b893e852b26bc11c82ab045d0a0662e8190849b0b7460f8c308493012c2ad89a4844326cc1a68220821f043c4de4241847e089a119c4ad0aee136c1e341e587ae0f6409041cd8bd611920d1c9490a35064e0168026822f0b341a080a9067103664a9894f137d035e1598cdc818b0b541b740538d321a6c08f403b8ece225201cc03b0ae200e420789ae807326a401d89a7007201cc2b7814c8073269c31289ab135214d401d856b01b226cc12683e307be186c3028073107615a42b6856f0c1a0b8408f8001007214dc0cc845700a60f941f389b31352269c1f180730ada15bc08f82e10ad2269430686050c4a09344898825059a23dc25a89ad067a0d04062847f0d86118c04286170ee61352062c62512260d1c081832f0c8e193407180c506ce0dfc0ef405380a61b0c04281a709a9014e4d487050c0a269c31283e507d209341f183df07ce244c1a3857d074611dc081832f09aa038c277833306ce235428384f90b5207940624039807615b44d489a707ca0fa41f383e301b226ac039856f023e15a44d2883b0a6a15ac4d9824d07be244c0f082cb0b6a18c4271821100a6080c23f846f08ee11cc3b1818309f219c401c8347086e049432280d70be101463ba805081b326a43cc80d8815b02b42c140d9929225f428d40d193521cb412081a3024900ee41d803a8087269c12d850a8077269c01d872d135100ee02189a707c60f7c4d48535129209241bc84030746045c4d3804304920de41f183df08060e8c4d483e707d20f9406889af0502269c021824906f20f8c1ef8403074626a44a4886d0076111c4be84168077010c1f483e507ce0f7c20a82491352252429a89a70c4a244c06c897f007503663128555007503464d2879903260344059879906ae26a44a485350482189422382cd087e124419c866d034625f409281cd09de0364263419390da064a08bc79912fa164c4d382410c4a238447288d704660ccc0d181168503269c02185e90f420d2c14a8560849326a434e8042807726ac4d6803b01520d0416580d7050100ee25e803b049202740928a3906c90a5602189a70bd21832124c4ef0b8211a201dc03b0b09069e3b98454832725244be8416822f040c092403b807617b2068c9ab12fe101205dc5ff085502760c181250a060342028c8cf1159013e4d386770bd61122021c9a700861cb44d44043808614dc4d989a707c6013c4d480510f3a1e6c3cb81a70252066404e89ae80a3269c4d980430a6e013c4d485350c360f7c1f181511076244c3128051081e26ba028c60500a2235446e833309aa04044b686df04d60fec081847f0d860eac2a788cf034e1dcc4584051922614dc4d483df07c614d40a880510c0a269c039862511c2235c306833309960b4c26a4051935e20ec419827b134e14dc02789a90a6a0f7c1f18829059a07141f383e907ca02740cc85b9067226b41a084c70aea13c414a842e809f26ac4c1862b0881010e4d380430e5a26a2021c83b1366269c1f183df07d20f9412489ab062626a429a861b01761e743cd879708b61044027805112da11fc239834700e618142be8509029a0e9c263858f0a32165402181e9022e26944d7804b13d6183c1af8408817726a44d3853507ca0f8c2da847f068e17ac41d89b308ee10dc08185250c4a0c4c124819307be0f9c1f489130c0a0fd430285b508fe26cc166845b12da02ec27c82110c3e07821fac82911aa0ccc1fa81250176032437186a8817714d421b8103024a135405d80c90dea1a3c319c21103d1186e33089a88a4b10544d74313934e0f8c1ef83e707d20f9448988e111d2235c3c689af0a3a0ccc302831307ca0f8c4d385b508fe1a8a189c9a90a6a01cc0c0860d029a1a6c292845707f60494169c6df020109264d389830e760c4c34b89a8832726cc4d38193037e26a44d5872d130618ac3194193934e064c39689a883271a9c4d3819307ca0f8c16982490c4a26ac41d89b3122616d40ec865b0b3a11fc30d89a911aa14d41998181086e0d1c081812507ea032437286e70d53163c32286708d4f10544d7466192aa1a82124c9a713061cec18986971351064e4d38249134e1e2c0c983e507c6235c47482d3107626cc19985b503b211fc50f89a90a6a01cc08186610c191a8e4d485350d4317bc1a34333934e19ec27783328c6714dc0df8440812f025c2c444e18c6617fc270469f8332116a34ac83b0b090c8e19481211ab20c8c6ad45659ab2356c1948565018509be295826e8d1f11a432986738ce6162201dc33d020500a6014803a8cc31a6c1fa46299ab20c7c6ad40938126160a2a5c8c7119a26fa23cc69b04dd0e76467812484fb0e7413e404d88f229ac2a5403985020a1401c804c8a9720ec3c8854a8827104c27f454b8ad2212441744798f22212430840b58cc202d42a543c788f20f1a1b7c62906dd)) (q (ReplayFast.packedGroup 6 0x2460488092856f26b411a82b687ef23ec1fb43bd8b760d9c1de836c88931434224445f8d3e26ca229c9a90a66186a202c47d0b310c0e4d982cd0946116216ac5b70be626ca111c57b0ae2078205dc11f0bce02ea0b8c40519ea0b5206fc9a90a82117c229853702e215b43d682c701be02341af86210606091c4b18605122621b445541718f1a1e2c0ad860d02e2088c4d345418a8226a43c6878b0c1a05c40ad8223134d15064d285410f5a26942b4853701be26a2305c8430c150d6642e83588bff25f40d1458b84ce059414245138a26162a111c5ff044518c66ac87f11ab5035e67a89af0906121c06b855c85870b0c3cc830b062e26c22cfcbd9080210b22b9c1bd03390dc64b1869d10da01cc1b843e188fe251c2da433b8f1e0bcc1f0833a8a8b1ddc2cf451186ae20ec2a641fb858204740cc81fa8907120c67a8d008367050c0d9437f8ae20dfa07bc0f7010203d2140c9ab18aa1444140442d97c20de20a2c9b1028a15ca182c83b0ada10b2012c2c1004909b604685410a8a26941af8304844f09b41134627935a09c415b44678f3a0b342334447936612241bb826a882b099c20a408980c626943a1844710920222311cc351895187e4d984890582118a308c85d122622ca290c5290a41183e4898626842f0b0c1608611136100964d8821702420094174460b906e102225bc23f096d09be3cd826e8b27164c4d946038c1a20ac53788288bf717bc32e458d9362085c174451d90de187201ec9a5007a1962217c42f136510561f9851c85130bcc1f988f2850b0fcc20a83ee81370a2404d82848b0f16343394285850a194c1d885868bef0fcc01c83ee82bb1e340ae45f182f2091c30144cf936211dc08c40bb899e02ea2f6c9b108fe08d417245e98bc204740e9854f845609020efc5030cf6077a271c8d109c512862a786330a85007e29b81bf003d0d062f58340893714cc21d43cf8422082c27c40a78a7e1f9c3ef4047814e00b4023422192fa1eac3d6823d0546126a0abc78b0f1a088202dc62510da244c479405980b601641e7815687a30f442504511837e26a4609851085270bcc14989a68b7b25b43028542851b26cc0cc828c8b5b11fc49584588b57244c0c1459392c2164c53284208113151c0444369936621941b4402f8c4a00ba2cbc5d1088516362c686528a73120429c40b5816a269a196c47d06590b5e0518155178906ee16b89b0824f06ec4d540478022011a027c04f134d003e007812683531a5c0d444b58e7a12d21b9c00f06e501a616881c7014a01a2290c7ad0a41048e00781228b27182c4d9457f8f5a037a155c3a90555104629b847f125a10421b1c96d06c50fae39a8140861326a429783ea8377081c0dd81e083fb0c2447741fb80da15fa03bc1fb00ee07f20f6c1ed023916464d2835f01d5163e4d683f30c9d0fd64d982cd07e91616254897d082100be42e802e809f1cb402745218d6a1482104c9b30d3a258c10445759aca16f22b1c2350c7515562b189a888fb11f44d44245812e09122a8c23d011d11f6252847c81e3269407b80f0804313f4010454f8e7a150a16bc31105ad0a7e50d829e861329dc476422984520894120402f92260e22012c02f004a0c222a6c60d0c850bae43989130c39011e2ac804685d326c417582e8837b307461b81bc8a9726a439686a086bb14d441d8588828f051c1ae42f1846a0bc2221c4431bcd0e8e20089a6806300c41d1452b806e172a268c291092510b629585ca826708042684127824e04cc1b943cd879a10b20f9c54703e61dd44b587de89d713ac08f4539890a26f20abc48502ad14b660e85ab050111062208de68a4b21cc47544038286100a245cd170915146e0c583c51351100e10d837881ab100c0d940bf8de61bec05f80d48a330a04288cc1d0b5906a639d86370a21002642389690e8a002206ac8b30202035409241978352065a288c7230ccd03c604080f0821b04345b441b79ac606da285c5df1a0110c60e984308a0f181404a867109c20492176cb6905da2d9a278c1a7024906c63028100831306240d8447d93561a94391847c89c717ec45644e18d021a0c4df435b84ca0d6a26dc0e50365132e68b8468897b01345a944b58d2e154224cc04b0cd5124601f806088f7354c6b34373802e004c1b94123838a004c091406580ba0192129c011001e165a0bdc47b02f505de0bb817a835705dc0d541a984a606a20c4c2530311122e343848a88f31a1c69f44698d0e34f2051c0a30d15115e5fb868881a3040c06843a7874e26ca22ac54d1365111e306851886ff0dfc4d542b7856e26b20f1c1e313550c6e02e831a80d7018c03541fb876607ea1abc79b06ad0f4e34c84e0832714a423c409f813e064a10ec74d04390b6616c89aa825f15f409743a18c820e821e8c3d107a6077209fc3110e1a232c09f44438a9637a20f2c1e51bcd11064638de8887f178420844338ada15bc08f442f88ee16d2215c47703a217da16ec2dd04ad105e42484d70811103e4b5877710de184a204c623105d05b60b681b6880b34543464117894e045a201cb5301c90d9e5b4810b16cd01960328366820f041c456410f8a7222ca086cb67021a043a1fdc4d50db21b5c080436b9bce37a414d83d907ae0daa1fac9b3037e129c261428f851e377a08bc35504ca045a1f3c6530b09) (ReplayFast.packedGroup 6 0x48c6e982a300e6135c30682611bf21c142298dbf019603740fe8849108a24046a282331bce37a422188cd0b92096c09d419f853604940b98d45046636fc42e85ef12aa00ee47f803a82e721243c881f28197038406181a90432028c28d83c51852095c62a819d02f6035c1488d6f1b7e1c14043853b135e05140f383b304c237e44bc804d1a8a08cc6f38de908822334287849b054219e40654145835226ac10f89ac82771ce42264113858203b408984c28247122420d824706ee0754091813b07861182089c34908ee0b04036817305f20bc2047c8ff0442023a017c8ff005d03860d489ab135e03841c183810a9226b2070c11310da26c416081a9135626bc4be89ad05ce03841a4823501e60cec1434113835226ac11c849d093e26bc4d882c108ee26b417380e1069208d402082b1006603cc17783f9033e0514089806084c31d2442583e6847306a44d889ab135e10bc10f89ac828f05940a34231863e04f41d6421f838e07141aa40cb8fde25e44bd82a1019e032a10cc155178907766fc8390834310340d083cc829f269c2f581fd085225e44bd8693043d0336039860d0546033207bc5fd029e14dc25040f38aee26b2076c477087d033e39c8749137d033626b84ea810f26b40d489a5135e26ac10580a109c2021c02385970ba6086407980cd019e127424f80fb01ee03b42de800f039e0774118823904fe0fe41ff83d104c1174e0b085bc8b2f06a44d589af008e2694050820b09c2021c2de857f935605840e281e8884f20e43978426843f269c1888727043e10a21a9c47f0cc507366e9865681fb1c0c0e640ed934a02841a980fd01d904fe06c813f137d152602389b103a2152203bc00f00ed15de01982b104fd15166a682830595148e0728bc48467124c272839f046512be258849704b2374a235cdc708d506d66b181b4892f15dc257446b8aee3782231cd531ad110c66a88496882b35446b4425784ae11aa005c00b08d50ff612b83fc8733002c1fe43759c5e0e620e4ce2f039109f6717827c857f089429142298a8a047a006c00d0861041611489b2818f0b042314089820a26ca02fc56d0afd00ae063802a80bb017402f808880af0dd420a405580ae015205ac21b0169098e13182be808f0034023446988d226ba10dc14304351256148849481ab035419744718b2e174c2384581935a08d43134523857e01da08cc031023103de1af804901ed06160438184854f26cc16082a689c306144d24355808e16f215ec35504ca0af2183c33f0c620c1a267c86f11d50c1e27085808107020c18b830681c3011c4d88349058216f400784ce803704ac30640198032006c07042338c0238bc119429f935e09ec14f852284ef26cc2e285c304ed176e0b88d38802f001c26f40158582005c1c080148ba30dbc23c43af8c2a0eba2a4c07705cf26c41a4806d05cd11a62858468823b339c08e42dd86720b72082c48906ee1162075c9a501020414075411d8bda047225cc00f0b790d6e17a82f901d10bbe4d8823508ee0bba173c9b1046a11dc173433d89722252162c2c5067a0d6a238c5d1053617642214469899615242344463890211c4231458f8a3630540de454199ce17a21a8c04b0bfd01661bd8058865b0b041bd832d06a1138e0e380bc835b33a40d6445b8692166222bc79d0f32116a205c41f067a20ba1f3c97b122218620f5c9ab03d627fc2054283935a0acc4d740e181c226ba0c3cbd90a8104762348cf519f901de023811c80e326b41f9858f0506107c1f34035934a01140c3402b805600d403b80708273049428684ef00fa176c21a40f5808a03d2088c11102710fd64d9848d07e910160df840487df12941bd83ee873b15f42f7847702dd0de645684e30739050e0a1837908ae18b40d9462193520f1431f403b824a12e401d43a9978a039213bc3a904ee108a30dcbc5055117fe02486688bbf0a84286455583660cba0c2c0490309152e4d4853512aa152a072c0e506f2115c31684da8a8315045f084570b3e2f1c26d4403934e2f14200840287770eec2aa457184ae0dc41fe851b0ae1009601289b088d3346423444799a3211e2241c5df090517b62ef8d028abb157424145e98aba340a16bc2d7184112de16b8c2280170b5c00540a3814630821b8c0a31845095e051800a816b02d412b42a9816a0aa210dc0b5183d050e0a1821a82eb050c0ba40e581ca086a142c4b7136508a64be83708177014c05d4015802a08a202cc2670509015602a80588b7b08942f442c38f4a0b0a2dbc7990bfd1016202865486ff0dfc4d54599929217b22a7c2630a9d085e166821682af29ac0ab404784d2011a149c3f30525106624685bc84e310644d94029815e09c40b5802887d724044bc883f07d5003e0b0800e8ae7217c104455587fa1552284c2d718aa14246118177033a304c0de4571833a05da2aac57302ed15060728174896b12d40d489a88a3730a41e28622896b12d40aa80a318aa06ac00583fd18263082284c00b18460ff225ac4b5035226a225ac4b502ea028c0058c5503560ff46098c20896f11f41b842bf857e12da25ac50901ca2d4c4c18bc70c5612d44d4450985ae31540d5800b07fa304c61044a385c223aa23ec86d070d0c8630688f684c30c84130441d935214d42aa415982b2146a049c9a90e5a14d426385090839)))) (q (q (q (ReplayFast.packedGroup 6 0x11c45b4404191fe093a003c0071366011c4a4804110e60822023c9b1008e010443989a7000e26cc34e89630846041409489ad06921664036837d0509011e003897d1365010600389b30b6e26bc02389ad000e26cc2f989b112fa0d2411a804104ce0fcc02c804c8083001c4d989b110da25f4020812d070e08f202cc2b1051501364d889b310da1a744b183690a620462023c007136625f4436896304e1010600389b3035226ac4d782bf00da116c34e851e802f26cc3d2897d10da164a003c9a70352001c03980e1010e0d5c30689ab037e0e4c02084a9002e21bc489861c802f06a400380e1135606fc1c98073010e0d5c306804109520a8c2f1801703f901060d4800701c216dc4d581bf091a08140f4857f02c6074c261400781c216dc003403b92f2109a003c1a9135626bc0038165094a01644d6400781c2001c254808706ae01cc306803b10de244c30e403b81c2001c254808706ae01cc30682a30bc607f400bc7430c0a244c28b85050c9219d2007c11500c1001e67a8df9135e06a410c83c51852095c070808718aa26ac1ab8145000e01e403a8283019a26b40008047022e048c6b78dd31826028c28d819d02f6035c0178dbf001e0284052857b0662178403b857f085e16d42b28211041a0804697847308de0a440208017085e34bc0d48c550432028c28d819d0996337c29340178466018c6a2400f835208644d580471826028c28d83c51852095c62a819d02f6035c0918dd3022e35bc043800300ea33d40f3811303ee07c46978291007635646ad862906460c9c00781d30986121400b8538807701344d581f103ee011c6f38de906c20ad41ea80690b7a15fc1068133068a13fc01d404d809a028c28d819d0506132c66f8526809b08cc0268d4480c72124203404189fe0d8415a82b9068a00ee18e834f0221005e27f83ff0341001e4d6800710de00044d7814500e6038404383570c1a098467a8df9035208641e28c2904ae31544d580470566045c0918d6f1ba6304c051851b033a05ec06b803b00fe17ac14d80631b7e005c052857b066217842ac857f085e16d407b820d040234bc23f84731a8a0a4403587971ab60cfc31882d3063e010409e840d04260d1c3da87b1088a20bc0bc829e80d708cc2658cdf0a4d005e07080070076018c6df807f053606a462a8219135e05144d580471826028c28d819d0246374c08b8d6f056621bc3cb8073010e0d5c30681a709aa098467a8df903ce044c6978017035226ac1d985fd10de1e5c03983570c1a0984424854712d603dc3bb86f502ce1f7c4578739021201ac0a740179a8a005c2658cdf0a4d005e0d482190146146c1e28c2904ae31540ce817b01ae0a440f383b301c2021c119833f0c621d0c2628017030101ae3f084de80c717ac03f886f12aa23fc3b2833c807706a410c89af028a26ac0238c130146146c1e28c2904ae31540ce817b01ae048c6e981171ade0384003886f0f2e01cc04383570c1a069c67a8df90186049429d803b1b7e01ac6a28063014202945a885e1085e16d4697829101ba0e5c6f38bc50466039428c846880c706a462a8219135e05144d580471826028c28d819d056633d40898d2f00c6132c66f852680c706a410c89af028a26ac0238c130146146c1e28c2904ae31540ce817b01ae044c6978291010e0384003886f0f2e01cc1ab860d034e04940358d450a7600ec6df80c30246374c08b8d6f00c609846fc82331bce37a422088cd0196153430e8835107207e444d889f019e12fa035c797109225ac3bb80a6807721bc3cb807306ae18340d489ab0bde255447f876500d62254450889d114a051c2504007935a06a44d589af022e35bc159814501c2021c1ab85e30252048c6e982a300e6183467a8df904320f14614825718aa304c051851b033a05ec06b8007014a16f42f081610afe10bc2da820d040234bc239846f052213fc09d803b00fe0a6c060891306b103066df80f71a8a08cc31482d3063e0ffc0208033081a069427b8061072a0304079403b83523154043821919ea03841ab85e3135e0acc60989ab000e051409480a50bc210bc697813b0146146c1e28c2904ae06740bd80d7052216d423f81171ade048c6e98df9018600ec04381a9135603841ab85e3025226bc00380a5028a17842da847f0a6603742be872d068d00ee14d8125027e217401d413f82e636fc09f40f78a8e25ac07b413f9a8a08ca09dc0a30a3606742658cdf0a4d00ee2f7803a81bb06a44d585bd0afe05840c78372800f06a410c8c130146146c1e28c2904ae31540ce817b01ae26ac4d781171ade0acc0a280e1010e0d5c2f181290246374c1308cf51bf201cc0f38113076634bc14880dd00fe1c0c14d8cdf0a4e132c2a58dbf0276240447d80070bfa09843c8854712d6105c2a188350e7204fa003cd4504660cfc31883ad019e001a09dc5eb1ade0d5c15180730c1a09846fc81fd085225e43488693075a08cc6a2879112d604fc41a841681bb06a410c8c130146146c1e28c2904ae31540ce817b01ae26bc0a280e1010e0d5c2f18129022634bc14889ab022e35bc15981231ba633d46fc80c319be149c265819f135e0acc0a280e1010e0d5c2f18129022634bc67a81a918aa086460980a30a36067466f85270996030c1e28c2904ae05ec06b82911356079c1d981171ade) (ReplayFast.packedGroup 6 0x4425384a9134e00dc4d8883b0e5a18944898535025615b43cd834b060a019404b85cf011a1e3c13d89af007a022406182d30b4a08440314089802212a44d584a7006e269c4d78cf5078a337c6b78201005e10045a98d2f167a05d45ec859f182636fc6a289ad0566315459e8175096e0ff40d5848709a20e7c0de819d0a4e132c272860103ce17346a682cb04be18fc16e84db1789011e30680450c3900f64d789a5135a082c02484f3007a0a5407580af09720482022c86f025a0b82008c9b11076269c312891300e600443cd81f4802304e423f89a700e60f1401b89ad135608040178dbf136200ec41d8d450e5a18945a989130a6a34bc62a8b3d02ea011c29b81bf078230a460982570146146c0ce817b008a26ac02389a70e5a26c401b89a5135a20ec2b6834b014a023432989af06be009c00881f8808b18344d781f902522f1420185e305c20a040d388eb08ea120c1b6897b19be0aa408e818b02da06b42ed8d4d082a06bc0228631075a0c1c06184e70e6e04ca022c97b036e022404d84710b9a05846b74027838a26940cc85dd004e01140eb80e8811336fc0db809b092e17340b88d6f03120b3413e8089039a060200cc25f09ca180404d86570b9a12bc6a681710596062400c827d06d60602023c9a7006e26944d58625122604e423f82010b6a21cc1c488fb07060e042ee837700e618144d8803b01821834175897b135e03dc6a28d2f134e00dc4d289ad13561894489813908fe08042da88730712337c62a8b3d02ea304c03b81ab01462d4c4d8803b11f6253c0398605005e0ddc1c083830bba030430682eb12f60bb429181bd033a15745e280b50c4204740b689af0566374c1e2883b0a6a33d459e8175014606f40ce897b1b7e011c0c88d6f08e2058641285ca818320ec396853502561a6c2b680a50182025c32686490ce20fec2324139934e01cc4d8883b0c4a244c10281f5006e269c4d289ad135626bc4d8883b0e5a189429a810302c214dc0e281f9061203442d18011015e0f3c048813902f905864d88535006e26944d5883b020610dc4d389af00e61814396862512260d1c2f581b51ab2030c3fd867b012e0f3c048856b044610cc09c866f02c200040be41b5967a26c429a80371076040c4d3872d068e17ac1b68c1316a62f1405a8c550c4208044d7802f1a5e083401b89a7135608044d789b10a6a20ec081872d068e17ac1b68b3d18262d4c5e280b518aa18841e2802f1a5e0fd46148cf51b7e315459e817501462d4c29183bb037a06742418d4509a226b415982a9031605cc26584e5035e0c4c1658d4d036e026c0da838519be0312106cd6f19ea36fc62a8b3d02ea028c5a98523077606f40ce84831a8a13441cf89ad056611a42728601013617346a682cb19be097a0fac1f50246053207bc0f700fe0302023cdbf167a05d41b883fd0356121c268839f037a06746df8b3d0a4e132c27286010136195c2e684af1a9a05c4165818904be09f431f8181008e02d2102c9b1107614d43cd843702061cb429a869b040a17ac38186d4840b20ec2b68245060908062db89b083bb11fc0ee837703fb0ed41d541f39a9a07ca0fcc1c5038e16f20fac81b0ade205c25141f38b9a079e23584af02e2079c0cb41f1856a068204dcdbf03e100de48989b10c0a269c312872d00e615a441d835704c200ec1ae80e10c1a048c170814d023e0e240d38649006e026c1a041f188d612bc0b8818903cf09f40c0818f04b2374c17f40998b82140c28980990ce9060e1b28a39030507761bb81da828325440a041d589aa04942fc86fe839337b40c241918a4e132c27281af095a05c40c4827d0302195c0db8d4d13060b2c62a8190834b05cc26584e50c02070418982cb1a9a173414784b102e206940c441c3851e12c40b88197034b09f418681808343060413e419f9be607220c7cdf303b906166f981c2830337c40ee417399d217b20b8cdf906e905b6148843082cf122c249416584360ee20b1c3390771053e0b88478828f0dbc69d40c1818226aa076c0ed1365015624f8054828325e40a04111822226a2030c4a700c103f607e89a8801b004c006400992f6002201dc9010075031e06389b280bf1aac02f4055841e0152004c9170011050641f88fd0281029e25484a5014d0516274850102b9024e4d4872d107614d43ce87970f36115c2d68537068e024c2f38432815b0264056413f8bae10d209ec9a7136223fc4aa813c82271cb4089413d936214d40c0833303e904ee05e80568267175c226412d8866048e27684c6823319e433e85de822b194c01341138cf613bc2fd41118a5e155a065c53b019500d601a89a482170b040e381990bc208fc116410982f20de207bc307075a1cdc33840f387a61542072cd45054a1392070c5350d29037629785d50b1103664d98799129221b421240cf843630c2066c9b3128e15ca065c52f0b7e134a055c9b1062202aa060c20b0ab2078205fc53f0e0a16ca059cd45054a05b2055c0d9086d029e4d5873b06fd02962948250813700dc46583df006d021e1e5812080f3129403c407f934a082c055818480f30dec2c54035815e00d203bc0a307f901d63a186050496140c05f406d85620ad42df809a80d714f41394063934a00fc085859080c302cc162405984220d42026cbd9134e2f142008554808f)) (q (ReplayFast.packedGroup 6 0x31542008cdf03562f1420181bd033a120c2a08167073e33d412f85d101ca180432b84af02e203ac13e8181031e379c6f482ff07b223442e683bd1a9a05240a383e5031605641978bd91852082c03f8082810f00bc4d34083891a00d422a405f8022269c0418477135a08d44b1869d12fa00dc4d7835f058201cc48986050c4a17c430e82890c1a14a402f81b90486169c136830b08a2122418b810f0755020e039808e80f716ec1b380870219016e4898011134e1cb44d7805b136600dc03989ad135601840448a6b058211dc04180af00f634c459e8175078a261414b8c2904ae35bc2238dd319ea08d415982a51a8a315404b8dbf0132337c20f81ab09fa121c15a80b68133025c6df8011134e1cb44d7805b136600dc03989ad135601840448a6b058211dc04180af00f634c459e8175078a261414b8c2904ae35bc2238dd319ea0acc2b482a51a8a315430287430c4a026466f829b0356121c05bc4d1073e12b40b880eb04fa060432b860101ca132c293819d0a360dc420140af8ad220ec1ae814d0b4220ba04bc02f134d02264d689af1356004401b89a700b626cc0308d6f088e374c23b82c119ea08d4159872d0ad20a946a283c518aa2cf40ba80f71a6201ec057885d01d236fc6148257016e2cf40ba83c51356004405780e91852095c42e8dbf134e1cb44d7805b136626b401b806101ee01ec6988d6f088e374c67a82b300e615a41528d4518aa183466f81930a5206ac4038097090e2f1414d84d102860e7c1b8858f095a06740b8852701d6132c04440b781060b8429480c119be2f1420f81ab028613f424383710b1e0ad4268819d073e149c25684cb016d0226044827c815f244c00889a70e5a26bc02d89b3135a26ac01b806101ee01ec6988d6f088e374c1608cf506be0acc0398569054a351462a8b3d02ea18743068cdf0256064c29488070b96025c2e3829b015e00bc4d340af9b7e2f140a1837107fa06ac24384d1073e12b40b880eb04fa060432b860101ca132c293819d0b1e081c045848d08aa02bc07a40c18b961684415405b802226b411a897d00b5020e3968569063613b42cd806c80f70b042b489ad0196130418c805d883e0bba01bc037002226ac03d844700b901ee00889ad046a269c4d2897d00b501ae60982dc80bb26942a38849058e25ac2b4891300ba1d0c035807b081e0b8402981b103a900de4d282610ad2004401b89b310da25f434e89630a42082421086350a62250c3d589a70e5a041415184ed07ee09dc036c3af0a2500de62a83c5021618fc4d28037130a26ac25389a701ee34c44d680c1135e0acc00884471ba61cb411a8d6f05820a946a28b3d02ea2d442a9852306e20ff42b48913005e18946df8cdf19ea06ac24384d1073e2f140b280cf033a30a429380e9091a020c265861d051203943c7860100da0482085cb3d02ea2d444d285530a460dc41fe8c5519be06ac01b89851356129c4d380f71a6226b406089af056635bc00882a51a8a00bc6df8cf504be121c16584d1073e02cc072811d033a05945e240f780e615a441d81230a2103064d28011006e26b411a89a7130a016a05bc0e501ed00de4d2855316a22cf40ba852306e22f140b283fd18aa06740bd83c51356004423b80c1052e30a4067863f090626b44d780b71ade0acc1528d451826186c0c5817302ce042c6a289ad135e0acc4d2855316a22cf40ba852306e22f140b283fd18aa06740bd83c51356004423b80c1052e30a4067863f09060a94609861b031605cc0b380b71ade111c6e989a719ea00da085cdbf027103064d289a7002226b411a810a8173099415e80b9018104e61cf8cf5062617440728601013617346a683e5028d00de4d2855316a22cf4609854b0c3634c401b410b92fa016a060c10b018102de13282bd016e02e408583a6826712b407bc60101ed01b64d6806d03c9030603282c1094e0af425985b880b7016c179886d1226016c23e861d120223ec0604121892e03de32b8171030209f4075c189130a065a059cdbf054a351405981f2818315a43c5878f0e5a09e411e834d0c1a14a42c385c50b860302074c87310da26cc0df859c81830b6c10e82aa817f25f443687ab0f5a20642d8407d838601f2035c9a50b7e01aa044c18101ca15e203ecdbf03cd01961c082cf0a9d00f63c789af06be01fc01e40458ad214aa01bc18b034900464d88913134e18940088017006e12a403982c70c1a133c0234037802226c43c88017134e1cb431289ab008a019429b81bf00e625ac16380fd017e1834023886f034e11d4092803680cb00444d88791134e00bc00b872d00e60b1c306804710de018e207877712d6244c29a89ad0526157c3078237079207741d0404780e620ec21981230bc500de4d88791007620ec39686250a6a19ec2778085012201f421a85d9006e02942f380ab0c1a25ec4238830808b00444d887911076005c4d3872d122626ac0318537037e03f4039896b058e02fc022804680c726c441d8011134e01cc163804500e60b1c306802f1076005c3968625122614d44d683890c3a0a4c4128123098e178c114864d081e08dc0ee8346808f01cc306883b0e5a14d430e88250246025c27885e2806f13bc048807d027d00464d38625122626c400889b310da055c0af4011934e244c4d8883b002212a403980471356) (ReplayFast.packedGroup 6 0x258c4d7802506be099c436897d0c4a04142f882710a6215bc276801d02ba012c11d829d039e0f8c01840459352000c4d989b112c61a7406c40299ab2356c19f8631075a1fec3fa890f0a0d00964d28003136626a44d3897d0b6e26c439680031366148434e89630ad221b4012810504c201cc31782150a621994276806d0b8a170c13b84df12160c82013c83b010500964a183ea803b0204161400591fe244c2c2860d049d000e00889ad1352000c0d489ab00f226ba001c9a90022029c4d489a70e5a00444d6860505b201641bd801d0a6e06fc0e381c503de000c23f802512da1204510848900a60e7411a8563135e01940fc84e30bee0fc401389ad00220dec2b183f30ca20aec4d4839d0c4a244c302872d0e0a021426a8379000a04041ed83dd026204ba013c44f0df6054c3a1858d00522692012c9a700b20074001847f13520b644d68011038e244c0df853707e60dec302802705821944135856306c616b44a48929124e26bc03281f90172037c09d85a9116601d413d83d7134a00a4012402788fe26b4008837b13520b640e381c503de189448985370c0a1cb44d8883b0a6a024c4a480fd0092116418182cf03a6138c09485f7046e01cc21c89af008a20ec29b89ad0ada09bc0bf80a508120234329827b004d01163068047008a0b8428a4053935a00441bd89a905b2071c0e281ef0c4a244c29b86050e5a26c441d853501fa0124029819909c617dc11b807300ee10e44d7804501fe041a029c9a90a6a26b400883f30c0a08ac1d58151044e1c140844045935a011409289a50192177408a8582800726b400883f306f626a416c81c7038a07bc31289130a6e1814396830900c225b45108489087a014c1ce82350ca2158c1a381530a6a14a4174858d05ee0c5c00181ed078e0de409488b301ce178a030c53713521cb418489ad00220fcc1bd82d9038e1894489860500c20e7416084770ca209ac1a38963083a054c1748317078e26bc032813b10da22ca030c60513521cb44d8883b0a6a024c02480d0803b26b4008805907e60dec4d389a905b21814396806312da288424489130c4a007423f84110c0e09d418a89290afa040445988d1010a018200ec9ad00220fcc1bd89af04ce18944d48a210e5a014c1ce8477046a158c1a381530a6a0ba42c682f505ee0ac400e822e80c726b4008837b134e26a416c86050e5a0cb44d8883b0a6a024c0ed84c9020626bc13389130c4a17dc024816b02d213540e9814b0985018626a81250a5e113a029c9a91226181439689b1040a20ec29a804900c626a439689b10a6a0d1c2f3883b091225b430b810101b60184096805280ef20ec3cb812d0299018e437804680c326c43cb80e3064901664d389a90c0a1cb402c8537022201844b6848910ba01da030c9a9134e152c4d8801100c2251c15340619352269c39680590a9626c42f782d9135a0d1c29489af00c221cc25d826309e901864d489a70a9626c402c89af05b200441538537002226b40e389a90e5a04442a589b10c0a11744b18263027601da02cc9a900c2269c16c86050022018c4b6848900f60f84439838b071a01f42ee89af06be26b4008826710e6181431289130352184c1f183ed02f20a7402c81e080fb26a44d2856700ed01ee031885d134e26a4244896d0e5a17bc1a3852f0c0a01de312891311fe044c16f4063934e152c4d8832d002101864d3854b136226a416c84050021017e25b839880bb0ea425b405b9bda06240c2827c802300444d4404f85ba1882026cd45054a26bc1598166806f180401b40118352004200dc52500361782024c091015a19ba01ec2e100c6047a009c013038a03b201bc1c100f900463028913006e005c163896b002226ac4d682c1134e1cb4039802f0c4a183411a8477007a21cc436886f05c209ac30f804708661584276859505fa0bec180804f074a012c28082ef00a21824092841f01b900f601b8017002211dc16380730c1a18941608913135626b430e815f130a111c31e840f0fb21f5402385e3086626bc205812903f20bbc17d8336806f269c01b89b3020a25f423e4037982626ac01e801100f603a461483c518aa14b401e8873002226ac436826b134e01cc4378433135a26bc13182c10e5a016c01b804d0416012403f805d135a26bc008803d10e600dc42e8477046a26ac02d8bc518aa03a459e81750146146c0ce83c51852095c0bd848310da09ac2428dbf018e01846b782b316a60a946a285b5093a337c2a08167073e017c0c58077055101ee59e840280bb07140fc85dd044a04a42fa835b05c2194c070805d014901de08683f9006201ec328404d98aa26ac008803d10ba03a459e81750146146c0ce83c51852095c0bd848310da21cc1358dbf135a00dc4d780611ade0acc1528d45009a062c0b98167073e017c2258cdf035a053c0728601013617346a683e5028d017e008803d10ba11dc4368873135a26ac01b89af00c235bc15982c10b0a337c0d6814f01ca02cc1f28146807b31541e280770c7e00dc4d3805b002226ac59e8403178a0a0402f8c1308ee10045a98b3d099a02d416e8c2916d206cc04582970b3a2f6401e898505d500d61038034810715bc091407780be26ac0088087088e374c6df8b3d02ea304c0518077135a00dc4d780611ade0acc16089a700b62d4c1528d45078a))) (q (q (ReplayFast.packedGroup 6 0x1cc0058027004a304c16e402792260d5c011819a804b2d4c26d8bc48033001c312840113662f6400c8c29037e12342618bc518260b540aa859f05ba136c5a9883b0ad21d0c20485af09b90066003800b18261332005c40117b210b40aa8bc48007003401789b3001626bc1af80a1135a0acc00689b10076001c312840118aa2f646df80030062127c24e8025091e00dc5e281550b3e12dc02f8039033a058c26d8b531076085c1ab8018804b000c0188dbf135e33d46a289ad0566003400386251a5e26c462a8dd300e6337c25a825f090e0b2c012811d033a00a44898027030d00a625b8c130379006623385af0f1a1e2c30680bb11b20d0a001cdbf001626cc67a89af06be351405089ad056600344d8803b000e34bc62a8d6f03c62f140fb8c1302aa0b5c2cf8509037a121c0ce846902da0e7c0018055006e1394300809b0b9a35341658cdf04bd000e69789ad0566001c00182cb19be097a001c6051ba636fc6b78d2f08d205b41cf89b10032000a005c00d005e26cc015849d006200a44d78055000e0f14614800b06be02844d682b3001a26c401d8c551b7e00dc01c819d0a36304c16b403999ea35146978d6f02ee035c234816d073e139430081e70b9a35341658cdf04bd00de3128d591ab61fec3fa89130c0a143400b866f0ce2012c3a2829901f608c2015c02b0a9626c2015c9af185233d46a289ad056600340038d2f18aa35bc6df8c13178a0b5c0aa851b0b3e15c40ce848708d205b41cf8cdf0c4a10041e28d2f13622f6412f82cb1a9a118c300809b0b9a15d46ac8d5b070a1fec3fa89130c0a0314286818b05c60352014ccf51a8a26b44d782b3001a001c3128d2f136231546e9891300e600bc6df80290062337c25a825f090e0b2c012811d033a146c013805c8053304c6148c5505ae146c0ce800d000e00bc6df8d6f1a8a34bc62a83c5001605dc06b8cf508d205b41cf89ad135e18146e9835f01420acc4d8801900060b2c66f825e804f2d4c31c8510804b353469789b11ade05b4231839f0c0200dc00fc6570b9a12c46ac8d5b065205c43fd81f101d5000e6df89131a9a118c300809b0cae17342588d591ab605c43fd81890006068200cc6251226181400b802f1ba626c401d8d2f1ade1d0c13084f90052337c00c401d873e04ca00ccdbf08d20062006c9b306f60032008c03305621242006c00d136612944d789ad07e61604217823504ce07140cc81d1048100364d38c13000e2f6416b801d0c0a18944d989ad135e244c00b8073001a25ac4d8803b0012337c25a82b319ea121c1e284010f220efc69784a518aa35bc03285b5005611fc6e9840f178a0554012859f02c6013c0ce811d04be1254165847b0c02070400f89b3094a001c0ec82d1017a009c008401f98520cbc0c583e5071e173414784b10072007c30840399b7e001c5ec80250f220efc4d984a51ade30a4197818b07ca0e3c2e682ff033e062413e84330392182c221401f9176222445c81ba803b26cc4d689af001a007c4d28065009207e2006c9ad001a26cc16089af04c626cc25283f30b020a32006c9a7000e244c66f89ad096a315401c8bc502aa167c25b89b3094a05ac0b481d303b20f146148623033a15744d7860507d2189469789b10566099c6a28d6f005601940fc85bd0d0a374c609845f066216d403484cd12da1214239863f023a05b467a801d04be011416586010382353400684f9032a1064061804b0b9a063414782af055a13fc25884fb00a207ac6df820310ba0b7c29d89a480a3244c27c81950186012c2e6818d05fe0ac40cf81e500b50036108874302fa07ac00689a4807326bc4d683f31366099c1f7802b1ba6129400389130c4a0acc6a28cdf096a31546b78cf5090e01440fc85b503d211bc2398211012a169401c81ff03960edc209837307360ec201cc9b101862f140aa859f19ea0f1460982d71a5e337c614851b033a149c265816d099a18fc12f82cb1a9a118c30081c10b9a0a3c258854b136226cc2528dbf05fe067c0c4827d0392379c1ca803880a3027c12482528093138c04f40478cfe19c2015c9b3094a015c0b4816b03a626cc032837b094a122402b816b08bd0036015800c808b34bc08e825f1a5e151420a403d8c9626ca018c4a912fa26ca013c3570c72178c4d34025897a136a011c3570c720b8200ec9af026e16ac0c18365134a012c050835f053203c401140178e6e0972008c9a5014200d40934005830e2f644d38bc50802136c1264003856a0a6c07780f10cf6084424c4001800600444d48001094a005a000c0011352005c001400180220dec4d689af07e6244c3028003000211dc4b58235135200941638005003a103c2b1816f0756056c2be8051134e1cb403985e3086613b40138448800b000c4d48011135a00044d782c706f608d423b83f30162015c09d89a709c605ac0b482c900e610ac236800503f9009e4d6801104ce04d429781cf00e100960008405002100761e9891300060024302801d10ba0b1c4b5840f0c221794219833502b622e4187814505be1354297853f0dea10ec39b8254803b1cc40a040018006000400b89a88003004425289b11352000c4d689af1076269c39686250f22009c09e82c700e6011c3068001081e00f42718056800726a44d38045135a000c066823500220fcc4d9869d0c0a) (ReplayFast.packedGroup 5 0x8d423b82c10041001e4d38003122621b44be80410f1a03ca002c005134e000c4be8284800b000c4be80050f32068a002c9ad135e099c00189b1069221b426c80d30b320822001c1a9134e003401789a7135a0014001800d001600340038625135a26bc15980090e8600146988003136611dc11a8dbf069231546b78d4505820a94223806f05ca304c1778dd302a60b5c18c89130c0a156c0ef867119ea012c33f8cdf096a2f14243815509a2167c1cf81bd033a149c26580e50c02195c258817101d609f40c0836b056a00cc15887050a76003c21d4009934e00240028003135a0034005c625069226cc16082e705de0bec489826b08aa21cc0168389135e09a41954009934e31540038bd916a601740c38005135a304c0de819d0006111c302800d12260eec1a489b3058201bc1d18dd3054a35144d280a11a6236fc3128bc509b6013c4d78cf505660d7c00c81e501f200fc0088299008d00160018007134e00140048447004d002600289ad135e002401889a5134e000c4d982c1088e005420782c70bc604a400981fa8013269c00680051226002a002c9a7000626cc23b800d000e0014012801700620a5a002c007001a269c0018447054a26cc6a28bd9178a0554200842d00be12dc23b8dbf078a31544d68d6f16a6136c0b1819d02ee0014018829700d630a431f8483135e0acc67a850b02ce0e7c66f825f0ba200240a380c50316304c197400597b22f140aa89a7080210b402f84b716a6136c0b1819d02ee36fc6b78cdf0aba26bc159801d1852001431f8541009a0e7c67a825f0ba20394059814707ca062c609832e803b26944d982c1037e019c01a803c803335bc243846902da139400e40038006269a004cdd31b7e35bc6a684630c02007c04d4003800e000c4d889a5001a00240188024801326cc00c848d037e001c00189a51362130c16a83570e8600ec31289130c0a01cc011826100120b8c30681a7013a04640654027881e0022012c62500e6009a00cc007000626c44d2800d002f0d5c3a1803b0c4a244c3028073004618e413081df00120b8c3068475029a069c08c809d09aa14cc2b3853b0876257428740038006152c4d84009922618941ab86390bc5000e0038003135a00340048003000e18944898605002e103c00c40098c4a244c302801712d601cc4d9837713621e44004803b058e14d430680190eee21bc2af860f08ea0a4c11b83c906220d4c1d5400b80e60b1c306851d0015006603989b10f22002401d86250e5a0b1c41d85350866178c30584ed0156046c021400b858e20ec219860280070f1462a80030c7e26c400c8031001a001c312840117b2)) (q (ReplayFast.packedGroup 2 0x12ac4d9886d12c602fc1384005935e000c0028117135900164d989ad000602a415e85b71361000e0038913000621b4002897d135a269c31282790512002c3c7878d047a068c4be89b100120adc1bd801a801726bc0038913135a000c4be886d134e189414480050c3a099c1bd80090f32068a004c9b10692) (ReplayFast.packedGroup 0 0x9a9000606a400089aa8007000c0d489aa8007000c0028031094e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008005000008080002000000000000020008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008005000008080002000000000000020008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008005000008080002000000000000020008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 101, 157, 175, 183, 204, 206, 219, 231, 235] 0x88008005000008080002000000000000020008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
