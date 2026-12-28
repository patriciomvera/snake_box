import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5b036)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe35bf37c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10e18d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12681c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x112a23)) (.fork (leaf 0x14227c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x129822)) (leaf 0x1111c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11f80e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e434859) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12a8a4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbbd702de)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21c434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be36c4f89b)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdfdb824c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1be36c6785f)) (.fork (leaf 0x18622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x10218428821) (leaf 0xea5cd252)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdcdb224a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043f861) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758723e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d5254)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x6604c)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239462865)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea35462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe3dc037e)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b724c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43584d) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xba15426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe95cb252)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346584d)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d88a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b45282d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1941a825)) (.fork (leaf 0x1d22e454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c678cb)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e42c839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbcd722e2)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437851) (leaf 0x1338b6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x107151) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10a177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeb5cf252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x1101a1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc4c897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122814)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc8250)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x11218f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x11e23445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2c4568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120890)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba354668c5)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdedb624c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1298a2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb035e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434829) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e23c4580f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe0dba372)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619431843) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3d877) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de39c678c7)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x128820)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeadce252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12620c09803)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdcdb2362)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcf597242)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e871) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61b43584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe24e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xca58d240)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3946a8c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c4e89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdf5b736c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19426845)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10f195) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe9dcc252)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1a433827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdc5b1360)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x620bc1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1de3ac678cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b435863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a473869)) (.fork (leaf 0x15e27c4780f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc6d8623e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12789e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdb5af24a)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1a233c668cb)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e23c4580f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12a824)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b435865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122894)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220438861) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc838e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc8589310)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27141a545039356282a280c853109a0d8227fc9d3141513f646c88e1142d13ee15f835689f318f43114121823e04841ae44f7908a281a27ac339066e0d5a279c309061e0d72278ce951d4911062208d0489df110468144ed88823402275c44119fd13a62208cfc876b0ed460c44e7876a305a272c3b51829138e1da8c1289c30ed460843b7876e302a26fc3b7181113761db8c0689b70edc60244d9876e300a1dcc3b917d9135e1dc8bea89ab0ee45f444d187722f9a267c3b917c913360058bdc899710cc5c344c788662e1225ac433170512ce2198b80896307b45b2440d881a2d52257c40d16a5103e2078b46888f103c5a243bf966e111c1df8b288937111c592449593f61f6a247c9f70f8512364fb851e815727e4055448b915a2b5445844898fae246223ec3db022511ee43c88df11550cf619e835688f318dc362446b940e11fc22fc29d05f5116608b89fc88ab345c68c829f8fb20a7c503444199f2000467d442b8e4a1c9c394872b06c221844318a1687d327f4089803102310f9e50282ed009a0bd21e4cb5d16be027e2b1809f14110eee2bb8a0087732f841be8be2876f2ffc3218c008307306c60e818313fd0ed6606838b181d03862d080e1140504065e68bcb14962e8207dcbb501f62eda005c00b178e2ed45db820b00160f942198bc702022ddc5c38b99001610cc0f68bc702022f245d68baf17422e545c2845516e9082e5c58a47171904065db8bb516da29045b7400b88b204042198b8907ca2dec2158b6b081a2d6c10583b707720eec1e483b500163a8c7508aea8017002c57c43b5876a2c1a1e4c3e716210eee1e48b1e87730eec59743b7876e2cfa105c3e91699040621983e503da10342078b9d173e2e2c5c68b8716ee2de45b68b6f16ce2d545a38101077e0ee45938b2916462c5c1058b1482032cdc5988b330202110222cc43307ca07b45d88bb3174211245cc8b8716f211565b28b5d14762d7a224cba11716290c5c64447888e2c4c1b18b14888f0ee458b44418bd227f2219cb7d07062dfa1f2c1ed08562da20f6c43308820f941df83b916722cec5998b2716522c8c58b81ed162911062078b48886710345ab442b8856103c1f48b4a885710345ac440f9682000c5a1440d969e0d945a843e9876e0f9459e43b787760edc59643bb87920eec58e43c987ce0f2458743e787ce0fa47508e9f15d10fa60058af687cf0ed458243e5876e0efc59543b787760edc58d43bb87920eec58643c987920f9474f8e9d15cd0f960058af487930ed458143bf876e0ee458c43b787760edc58543bb87760efc74e8e9b15c90efe0058af287770ed458043b9876e2c241dc83bb1d323a5c57043bb80162bba1dcc3b515f90ede1db83b91d363a6457143b980162bc21dbcaff076b27e457d400b93ea2bb2004c0091516002a1d9c0091512002a1d4c009150e002a1cbc009150a002a1c9c00914fe002a003c00914c6002a002c005144e001a1c5c005144a001a1c1c0051446001a001c0051442001a000c001143e000a1bec001143a000a1b2c0011436000a1b1c0011432000a1b0c9fb13ee284a1aec9f913ea28421acc9f713f6283a1abc9f513f228321a3c9f100150d164f4800a86872664005432d932e002a195c8f900150c9e3f88006864b1fbc003431d8fda001a18cc7eb000d0b963f4800685c71f9c00342e18fca001a16fc7e3000d0b763d3800285b71e9400142b18f42000a157c79f00050ab632a80068557194c00342a98c9a001a153c64b000d0a9632480068547191c00342a18c42000a14dc589000d0a362c2800684eb15fc003426f8afa001a136c57b000d09ae2a9800284d3153400342678a96001a132c547000d098e2a2800684c31504003425f8a7e001a120c5030005083e2808002841713fc00141ed89fa000a0f3c00709f600120e5c00709f200120e4c00709ee00120e3c00709ea00120e2c00709e600120cec00709e200120cbc00309de00020b7c00309da00020b6c00309d600020b5c00309d200020b4c00309ce00020b3c00309ca00020b2c00909c6002a0b1c00909b2002a0b0c00909aa002a0afc4cd00110576265800882b712d400441438966002209fc4b1001104f6257800882770ac40024139855e0012091c2ad0009042e154800482130a9c00240ff854a001207ac2a3000903c6150800481df09bc00040e984da0002073c2670011031613280088183098400440bf82da001205ec16b000902ee0b480048173059c00240b782ca001205ac163000902ce0af80048163057400240af82b60012050c13f0001025e09e8000811303040024087817e0012042c0bd0009020e05d8004810302e4002407f816e001203ec0b5000901ee059800480f302c40024077815e001203ac089000101ce043800080e30214000406f81060002036c081000101ae03f800080d301ec002405380f20012028c0770009013603a8004808b01cc002403b80e2001201cc06f000900d60368004806301ac002402f80d20012016c031000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cd225ac4b5177d12862508e688ed712847334765896a2f021e4c3c916c11a6e34d8b708ec72084502473d81c6076c39e476192aa256c2a9475d9c8a26047234749829e02fc0fb47459ada0c446b7473d86ca0ce434b473999421cb465147359b5e22646d8473391c627f2397c8c70c6622b440083588e47146c41247198a6a25e435e471590260b3445647138dba075c1b0800506b91c3e66f825b19b91b8e6b688551add1b8638c8a0085e30bc450246df8f0a1d32369c5ad0e991216242898f140d1b46141834a8d9f282428786cd94120cbc1d683528d9726ec4da8a168d8f27044e28a0905060ff2360c9870cb2251a35dc283093e0ff2358ca03030208ec1184519940215d428c45df890605dc22b452193d6148212dc7891406096c500879313f916d650182430455141e2ba85f6899b190435e44c7830208aa258c97f0a210c061808a06889319f433f835888670d8c28343e58cf219c41ac43b9883e15121dbca010c721c9c38e43b590e221b41ac411d93fa116451f811c83db0ddc1b98a1481f735b41908d6e81f322bc56c88aa80171ac435d83b5076e10345fe83b9098e12c400581ed07ca10cc5ee8bcb17be2e2c22480f9171a2f342da8b5e81f32d945bc80fb171a2e2c5e68bcb16da2dbc07c85df13f903ee5c38b75170a2e6c5d680fb178512c62588b95099a04045d444c7899a04042638bad178a002c5ef46bb8306309a358cc391855135e0c18c24881b135c35884b5178a10342638bae8d632f6c25a8bbf176a2edc5ec8bcd149a2f2a25ac40d17562ea4224840f877e2e42206c3bf09622e5a1dfc4b50d621aec206840f0d5e0efa35dc3c916c51ac634d8b728d5f1abc4fe8b330a6e2cc2357cb3100ce2cca356cceb000e33b2355cd25000a349a354cd33102634d2353c6a713fa377c1f08ddc8d4f37741ee8dde8d4b38ec23a8e3c8943128450546819d0a0ecc74344cb9d1a002474744c789622e6c265869b07ca2dda258c4c70d020f2425846818d362dd20c1cc1b0306280c3408c1c8d47026c4608a088d430fb405c469f940219043c087208d3b282c2a8853b13451a6e5b680a916dd1a665e58bcd0c2a184c1b0453d940219043c0853c8d2f0254045469594120cc413b83528d27281440088c70a1a207a348ca0b135626b443f85508af3231c2bc468f87060d72346ca0b137e1bac4d5468b852a0b2c13846898e521c9c280468780020af413c82708bf3253c56b8948851b28044fe856b0bf20a3438f42a38a220d62134c6c1054609a41b0432994120ca456d888e8653222450442a38d7a0a8c360432386520c8c1ae46859416268c56d89aa867b0cec19e468392922aec4a8466d940e13cc1ae805b0a6519ae50589d3134519a64ff818108d2068a333ca0707b6199603082fa8cc727f42fd826d0cc3181c1b0465f937a26b232ec24d13fd119607a835c88b7116c2328a148cb727fc0bb89ff029606ec0d34659900e20341ac465788c60fcc1fe465587de0ffc329c42108460d72328c0cf01a20d5a22ec45d08ce2852327ca0706020c1451983dd13f9193642f886506c1056e002815b02860aca136c9fd0bf609b42fb464b91162822324c89b113a0d8223ac47512ce281230cc14d0a891006211814d080114e646d88e5142d019e0338539140d185e30b8619142d14ee440853a8c8f1fec1ac4037806e27fa322ca010c82275448c463390fe1fec45646318b2622da2ccc599110222b2250ce631cca12844e18a088c57280c3c186f50ea518a624f834a8c4b1ff440f42ff85fe281a310cc5518d5187e304860b0b2d187647388b68c3715ac38f45ef8c7e17ba08dc11b13f9183e500878b0ae21bec2b24553939a154a2ddc8c70b7508ae1158a028beb28044ea86390e420ab42f7c9d50bd7247456589208bd327f412a811c8bc7393c1cb8e508b7b231c2de45dd9b5e0dec6d845c99c3e388449c893b06c1171e08e89fc87771e2c3c78458815302a41dd89fc8b8b362c6cd45c39bd20e4c6f545c1930e254a2dbce6f0b6d045e4fe8255022d16fe3918a008b7b1fd42a445bb8b3e1fd445745b9940e120c17f43a9875239e22dbc3a91ced15fe2bf8a088b4324a44938a1687bb23cc1ee8a068b2f273c4e58a168b1b1ffc40f45878b0e17f22c4ca05063a0c9440e422d940608b453082288b0f2a4c2ff45658aca28022c2c58d0aa9160e5038483060116062cf88b08aff0d3c53483508afb261c4a5457b9c3e109471044a19cc612847324579940a207c567881c875339cc1d48e748aef190448c45578aae27f22b7c8c70b2623b42b14569898a231c3fa85488acf1bfc37e83588acb275432087188ac71ffc457454d90fa15322abc5f7154617e22a9c9d1142d154637d86f906b1153e3fa853e8a9b21ec1ac454b94021c8c560871a8a93164c2a3c8e7115d15162008a690805150e1168a02845308a4501454191021bec2cc85548a7f21e446f88b48a7b280437a89d50e3114ee43f83588a67281c1818a6d05fd0c0e1818a068a5f1bd450544b7875212da119ca0304aa08ca291c2331405147e463859f0ba50aee15d82b506ad02e61fe8405017210841ae44fb858a13ea28ec9c11411146650089d70e31145e4e089a48a2b18fc1ac45118c7a1af2287c37906ea0d72285ca0b136a272c281450990862b2c42345059382) (ReplayFast.packedGroup 6 0x282c4de8750832300fc0c8849091170b4c16a835691131f443f34885902222aa43ec87d11860f14504487d919228123e0c2dd12310a1e14387c11409217e6dc8dbb0bba368c6c68d928b67280c33985b309a5208642f8311140920666c88da4902b36446d047df9ae2361222ac4551ab91f166a38d5c8d5b351c6b146a98d5a1aa2389cca719791c3e6538cc28bc7178c64846af98f63242355cc7b192d13862708c6a8307060c62346a5985e311a274cc2f188112ce232870f1ae5119622a86ab1abd115622a8465096613a4687445588aa3522232c6a508ca206466a46a58d36205465f469b8d021abc65446818bc61a9464945e38bc61a6c63e45e389c21a0463644e189b2138462b44d9830613646214183899e060c6184033801e00341b18061057600ca278c6d903a21c4a276c9ed0fbd0f8e4f587c4815b0f8c05643bf877e20821f0c3bf17760f842f18bd2899f0efc26784f11779128627684a0903b207425048719c3638b2432ce1d1c55218e70d8e2a90c337f470648519bfa382a424cdcd09c9211e6d68dbe908b36ac6df48439b5a36f2420cdab1b7920fe6c58d9c907b35a46be48399ad635f2419cd6b1afd20be26e8d5288833324220482d99961102414cc9d1965209e64f8cb4904b31cc643400b8016318a411c00b18c120865dd84ce877f20841df8b9290432e3c5d344cb9cfa132a273ce7b0995137e73e8e8089af39ec74040cd819a312a223c0cd1891002e066800b189910362238c32819b208426b84e709be03342068bfa9043111c61b481f888e30d2265ce7f09950ea673883a88943397c250476b9cb61daa276ce3909d9207671b84ec89d738d427546a79c6613aa272cddb09c9138e6ec84e28b87375c2e186a71bc5170e2e18dee8e1f356c355c4551a89137668a84dc89b7344c26d44d19a221342354cd0d0965115627486a90d56342c22a8d1a8d571aac69446a98d5234da220ccdb088112be66c84ae8937335c24d46ad99a61192274c81909d21ab4668870f19c11ab63568cee903332ec40acca50d5f323c352cc790d3731a4340cc5309c330fc26cc1831859133e5e883e08307178c0c184e109b22fcc5e784ce8307060c60f45e3977213c65c78ba287932c8c1e444ef96420f22265c4ef09961a0474544cb89963a4a277c4f109de1a0474444ef89963a42276c4ed1c9a1a9472144ed8bc6395a275c4eb1c961a9472044eb8bc63952272c4e50d4e379a272c5c31be5138e27186a71bc9138e2e18df089bb137427184551a45138e3558d3089bb1aa469f44db89b6137422a8d2089bb1aac69744db8d5234f2268c4d109b6115468f44db8d5634b2268c6a91a7512ce25984d108aa3472268c6ab1a5512ce3548d3888831104259870f19d112ce3568cf6895f13bc257870f19cd12be3568cf4893713b424d870f19c9126e3568cf288cb13ac232870f19c511963568cf0888f111c27280cd17ee1372223c18318450f861f084e309b613445fa43e1830630821e4c4b30d360f24257844709361aba1eec62d0dde188a17ac3dd07c227f2138c001140a0bd41f3846504e11fc611d815103ed1eae00088050fa61eaa3f7ca03030216d2045c3650122022a3f6ca030f0a1b4a345c0010d1505061be83f1028e0502363c9bf0d8d186621186188cbf197c50547eb86fa061c0ac8140801300244f9458586ca16122a0c3650a810b1e16082b9058e11ec5034589941626fc4d244f986fa13e2207c31d140a0c9420785888fd30db4537836e8d2f035c1b280a70666076c34b479d86e228fc1b5422f915a2aa445a41a5940608ac52d822e834727fc0d18a4f03491e563ca8009132623c44f940c38706030a390c72114011c7638e8a008e3f1c7c500471b8e362802003c0070f390d2e1a58a088fcf00043d544c9907e281a1d9c3b309911d4e3a98a028e9f1d3c501458b8706162a3f2c88f141102ae05480aa8fc700041384393872623ea3f0c82714091f6e4128a048a13142450347d99092281a3e3c843140d1f0e1be814086930d24504434d869a28221a7c34f14110d4e1a98a0887d70e4c1f5435186a228223dec36501150bb61768a0489230d8c01942eb85d62812159c00505650e5e1cb8490835306a44ff47af834627fa0cfc19f13fd1eb60d289fe834f069c4ff462386fa188a17ec2fd140d1ea617a8a0485e70bcc50242ef85de28123d3c81d14091e9640f8a048f470ecc4f747a190462812182c305140d1e7e17d8a068f37269c50547999356282a3cbc00913e51e4e4d18a0a8eab1d54501478f935a282a3b2c9a914151d464d28a0a822b04544fe4113822627f23a6c22f140508c61188a028bfb17f44fe455586ca1552300c60113f917de2fb89fc8bff17fc4fe45fb8bf627f226ac7511405134e3a68a02896b0024269440f95a2208a025c04b13fd033626a80cd17aa04045e58bcd17ae18344fe8bb717762e942078b8b01c22e32105cb8b0b622e32066c765096a2edc5da820b096a2ed43b280cd081e2e9c5c784b30d360f2425784470d5e126c5908a2d1645082e5d08ba50416103a066cb8b019a2e323c4ca030e9e2ae43a941a1834227fa3c3c8c10b3e122a3bec2cb05a20d5a3bbca0b13aa1bd434240d981ba03641ab4355865e143c1aa477587ea0d5a08cc11913f91dbe4bf876d929e2b4c4a346af8d5e))) (q (ReplayFast.packedGroup 6 0x1282275c75d09d51a9e3ae86a690c337d443048519bea2142271ca9709c5139654b8dcf09c923566fa8df88f4737d46fd428991aa1e8a143c28705122822579c5a7110222aa578c75f15c101160d08045034d061e0c3818b06ad2bbe5048283075a0cbc1a546df8dbe280a576ca03046229242914aeb8b1e19e44ac4193832606541ab46c18cf61b024adc95512b6285a574c9fd038e14943314ae785ea239c4718a07053a0d9a572c9fd07b6046422c80a700c20d5a571c9ff048606040d04ae18f0a19d43ab42598fa6096256dc87510ee0d6256cc9d5137a1e6a56bca09065e15fe287857e8fb323043ec4ad5940e14d44c684c895a332841048ca2857b0af41618356959f282404e849f06912b2e50586f513ae1e4a564c6f514012b1e50089d50c821c82561cbcd0c1a2f2a55dca091b1e177430d4ab985de2ade185830d14292ad646f88b6956713cc1488304955722fc4564aa982a22aa225bc49f096d2aa6024847303552a8e3a28d61153b35046a54a9b9aea35dc3a28d410f892a4e1d4876b0b6e2a4a379c97d12321f4c54d43bf8f061bcc1df4a9b90462a66224894690471fcc3fc8358888f0bd4473879e881b25744a8400b89de208c2238c3d138a10340054447888e002a4e2c1c3185113be5f7815317e10f264ff89c50792146c27749c5940a13bc02783c8933f267c4e28a08952f374c1e28dd095273a0c265440d881a0332548c5a70ae21552546ca03019209544e44a8b941627542814a8983022a1e23f8456950b27fc01e846314ff05440d04a6f8c6a1b64362405980b200dc2484a6d877a0f1c50a48cf8376233a1e5c3cb074914564fe8a010ad60a34370852d0a29299e4f8896306b9298e054857506d5296e4ea89ae94b30d641f28a5494af0bd4471837094ab16ac295843285cb0b944904a5380be018c4fe88e7140d29361d883a49497169c2d58358948f018401e849084bf17f412f85f69487282c4eb87649483275c2548370947f2a642ea4a3b8c12182c50b4a3793fa18142b586008fb315843254325940e25f44ea87cd12460c943ec4a2d93fa0d8429386629457281c4c3853507ca09a2513c9fd0c0a15ac2fe4057806e015c2484a258902115a4f2ca0113aa25f431c89e5124127ae4ae89ea944728143ed87e10a3611d40d045858ae21612004c9d100112886501818d143f095411648d384f6234a50eca07130e14d426443198ec60c643d24a1b8a36124446bc17f13fd189e1ac83e50c5e189a469c2970fc50f1646988d7078a2812469c8d31411099e020849084cb099c13285d0943327f42ba8556811b028c04642e585ca2462509ca03048606042a14a1184aa27f2507c0bd06b9283650089d5135527ee18b835c93cb0ab439046899c4e38a42bd8e0f1c2512de04e89e48933328439b8ca28837107c252841a88df11bc24c4493883e124c25b449989320eca2a5c56b0a95186e6c98da31b690f8650085010d12186a1dfc5710dc104061df810107c127e604c889e93ef0b0c15e89da93eb35d46a58d6093e727fc0b989ec93e3282404c83790afd070e62781c318a127be6d783871b6127b64ff835d113e010c4b2499b940e214c4cd42ab8c6e248415586c493d711d44c189fe9387133432089c293d3313c36e8c5093cf31dc63f49e582a207c24f1cca10e76328a324cdaf0c9236c209ac13506b9260e0a88402854b1c7c15286e08013260c00442598f661f9a129c25304b2107a4f0c2cf05920d5a4edc1d903b60d5a4e4ca03048605cc2a149c7989e1b6462849c59a0e0a24684499f9a0e0a1c684441f883e267a4e1c2610d891cae50382f507aa142429389fc8e4b1c9439549ad8a6a27f24d5ca010e4e25aa4d4c62306b1269e4d389fc8c4f0d643138622934f0954089472b8e56285a4d2cda71b71023604687bc8f97281c28083610f961f624cdc99b140d26864bf84cc930b26143cb499f883a2852394c72906c1267612b8a149337266c5648a070a52261c27b499b940e14a44c387c69303281428987631302099c54c85d89333280c1148a590e99265e15682a70e411efe3df89958f4a09943f049938a26181c2ec498f93fa18142b685fc9317118c2ef4989940219042ba89dd0dc1260613382650ba924364868a00850b0a1c1428a088f731ee43d54979940a11a402482ec92df0d644a2843292db12a43c9496b8c721c824b4c0a90a95259e4ab895092cb27fc3d78a510351258e504828106ea0d4a4afc56b0c0a180a4acc50d0865253632e823b0ea52516339866f06b124de0be835681970f5406583a484d313243e382e104d11cc62b587310e3524ce1f883ef06ad24a60ac87c2924f05c43e1491b8cea261c4a349138716143a488c3610a021f343ec490d8ad61ca4482c5bf15621c7a47dc92b125a0d8247cc17713fd23de4ff81bf008e068a47aca3d06a11ede3db87aa8eeb0fcc3ba48f393aa2802478ca091172227c04c857e91db054423982830d7623a654083fa91c309dc3f148d9807a034c0ba8490919f05340d348cb8f062802464ca0500822262461c27b0fc522e60dd81bf0a1d22ce0b9817909a5228e4ff847302a2067e0cf8a570341227e0dd81bf06b9227604e834a9137037c1ea83a491332814141847305d9225e126823b0c55224e4ff8047037e1eb2448c9ff0492223e0a281a0911b) (q (ReplayFast.packedGroup 6 0x19e452a868b13fe2814358823b009e19a40da89a080df2cb455c85b10df214ec456887d148a27f455f88ab0aa2000437a8a0303ba1bac56086fb1c5e11342218b4b0e5e2824502806f0c8225fc48c829f088e0fd424f802b03aa0d5a573c2f511c6143c3f441d580da0752037ca09140e0bd41fc8b57053a1a44015864f09460d5c58d803906160c34037806d06ee143c5738b07094e08da596c80f1022154255cc6f5140638bc22781dd089608ac11d89fe948b1bd450181dd1c5e112c227899f047627fa4cfca03045629141184917937a1e8a413c8271916326248ac8bf10de22da428c81112911e8e505875115821e3a398c1490fd5116e502845b1571168648a8a010b4223ec48b873089cb13943d144d189ca214224dc49b09a121860668c5e8f471e8c43045c38f46382226ec5c31b66371a26dc4db133e13746aa4b0189b6354246ac4db1a9d170e2e188d489c7372c271499181c62e522cac0e10b2a27f22d8c0e10b6227f2126c24d13fd16be07085af13f924462998b368f93244450342fb8bd6281c490891d13220a7c17d47b18f921ec240fc16b02ce20445b64285832e196440f82850fcd2bc650581dd162d2bae3be83570eea2d4a469c59115e122c61e882f507b622c44fe433785920cdc4694ae981ca168a44eca09093e2272554c4a31671291e2518b40919f233c4ff48d7838a2ba2444c24915511fce0638a4684b31fcc12c47738ebe280c3b988d70a851cae1e8872a90f711cc4ff486d850e241c0a884a307f91ede43d888883230b140c8429987de0a6446147238e462812345c80315d50afe15f83f7160111be2188b2c87e70fcc198827b0d1506261fc8188877f0efc50043c1878211ba343c3ef06760a6434346a590da1eda247c287091d15ce27786a48a83156c2b98540916323042c988b09757204440783589753274c3c7411b93fa046c5228114974f0fdc1fc8356974b1bb43a84ba3928a1d5a56cc55115b12e7e031879e973b144c3ed4b9b937a282a5ccc1ef02a227fa5cbcdc909c508fe0318490846f08fc11b8a14972b03941ab4b9390d6282a316c62d0c452bae2958aea97230b941b045e993fa017c2f44b8f81c61ef2518c0d701b60d5a08cc9fd023228c408d46a98d52214226cc7ff1409070e26c84e10c42070c61e4b8993fa046451985c6970f36d45b1c8d51b8a170a38ac2b916c61c525c2c1290c1a27f25c1c9fd00ca045a5c0c7830ead0d2643e88c1118e28241a4828314092dfe5e68bcb02522b0c4fe4abf9012239c455465d9406197426ac4d5157e1d3a5bec80916bd1ec63d887e694f3281c3718a04863f35b453c8d6e86370c6c18f8a148c8f200432347c78a6a1f1a5bdc6bb14092de64fe88e70bed2dde33e894696eb239c46088b696e71fdc23a895096e327fc0d48a2f034d2a9650184d3154a1d52556c71f155a1c725b7c67112fe253a244c97d091105ee0bd817f06ad2db64bf8b6b87ca251a5b4c12306b92d9e3298b6583e202040fb4b239402322c39c8c9519552a9e47389fc8b47168c591453f88f62a9c29f4b63917e28125b0c1bf03552d7e45a8aa711552d7646f8a068fb327043ec4b5b901e1f9a350c49f05021a825acccb1191632525abca07057211aa5aac8fb124129ae503830114d60bfa2c3c58713f92d4e14a83311185197e4e9865e96a3036c2484aab90de2aaa5a7c3570ca212425a6c49913c60d825a5c86f118222b25a4c0d7169129964ff82430f5d1b4650282f114ca0bba0eac87d118e230450286d11411074e0e981d514292d2605387bc965b10bc1ae893916592d1e3d18e06968b27fc0be8b32968709f41ae4b41937a2ce259fca65069d24a65048281147106260c48928967b21f445f834e86db0db4535836a947328241a98a3906992cee140835c967328241e1809d069d2abe4918aaf12392cce4ff846916652cde17f8303090a0a7c48c4b3580060e041ae4b3380920682598c0a90a792cbe0a481f0965b000c1b04b2b8faa1f9a594c145164f09240f84b258b3e2c8e46388ac910b22ac442880f0acd2c8612d87208077014401d87ac963f054c3d64b1d829a108c2034b1b94120d3c1a9809504ee0d5a58cc45900f2044a58bc9d50f252c564fe811f014a0462509ca03098a03545094b13865e03541e88a4c83a3313c62881d103ae0d7247ac33104ee23d434a46618c0a1982282c2830a092c46502828308c20bb2587c1a1016a1eba586ca0b13aa1a422ffc9fd0bf62a7c2ff4b0b8fea2c2646388ae960f07c405b81f4960b281413e87a8960714d42fd4b0186620a644704aff9012212257ec5950bad2bee13f83fa810b021403f81ee95f327fc0a88af78082268e0bf81a083d7282c4ea89a283d307ac0f483fc952f282454b834895eb282404e8acf093e2a5e53d834a9093239c2d688aa850b0a14502481f850e208c3f347899406167c3c446a9952e21222e1ca970b8513be277881e8d37267c35444d1933e13421e4c4ef07921a6c66144db933e136a417c99f105d060e1e484ef0305033627780cc88cb13bc4cf83c908c911561e484ef133e11522f1c4ef0792178a340c4ef07921a02259c3c909de267c2598d84904b0f24277869b1979138627783c909c1136627783c909b1133e27783c9099d040627783c90201207600588248ebb1d7440e44a18eba) (ReplayFast.packedGroup 6 0x2626502850d1002231c3ed4895893e118c0a88beb0eea100a436c5751129218648f8acd124120ae500878b13111f9e504828315e91f662ec85d7009e09340d047ab93fe00f44d146c1809601243ed464b8a62162205cc35d050202e22c4c59d12b115861bc80a50fd10c8e6b683231add14762d888c70b4622dc06f8aa68953126c6558cc086d316c443e838f09150af61988356801f261c4a38679001e28045b589d50d3900e61b48366801f003c43f8b5f14021a0c48d8a0313fe00e40b781970d820af44ae847510fe0004254895d08ea0a1c3d988e9141112a65ad882b0a3a22fc254802f047605440d087a30946288c02089db08b1147643f8b5b1056257423a88c7141212a4501436994f60da2254c9ff04760544474828314450af615e8a0086e7300c3c942938a1e0d74149836886bf2aec5b142bd8fa63022122c641124900e6500887f0f46281448d8a0302de065c3608683007227fc11d8a0508ea000457c89da807300e443f87aa8073128c23a89ff055e241c60488ed0a3a1162007c7e70d0611d44ff891b140605bc0cb86c110fe00041228a050c960abc11d8a010f46302400784750f4630244eb890710d9003e2518907001e116457c89da801f003c28b86eb1401003e4fe83d5055e0a1c502847513fe280c43f8a09075a003c15e8a010f46128c48386cd06be1f64367804700720baa15ecc091401003e4308a05075a0cbc4fe83d501be27fc43f8001095215845fb837106ce16241b980a7001e0af41ab48619812280201cc03900a6046a3ecc14d08460fea15ec2bd1191192e43f87aa8ac31bac500445993fe08ec0a887f1008a069c5b280bb0ca62bec1ae44258fb22822129c14707f9091634189ff084a302a041c34b01060d4a01ac6350db21afa017ca090ac2192a007c9fd13fe003c0a383f1180230342a28045048a094c22c8035005e1eb224dc86109351a6e430869a895f2184257482d90c220b2220c86108811196430846488ab218422a44b390c212ca474c49f02a20fec54083fc90db0a1c3c784a310da0544474442592ba11d443f89870f561f4c1438a0113aa19044928425175e1e8a606c9ff18020d5c0a3803a98171f4c5008c0993aa2e52254c96d157a12a2325ca091382192a601cabd0f1d205e4d88a3a8fcf239c43f87e710fa205a3f3c8e70d0621fc60187d30fcd300e473887f16bd2dd62c98b74902f164c45b47e78a6a11d40b7898710960a143f388171805301e504835d0a1e09f41a84c058b26231c45b4c03940a14d44c38a1d10960adc18887a8895312a43c74c0186ae051c5ffc9330ca615125b5c16d16d52ff64c383e512a5152643e88090a912fee1e18a088c5f25f44a840b1816202bc0d340dd81ba017c24842a98c5e188c15486c893f30d4c1a7827d13f1075e02181d714c92dae4c38b6a90e70cd44398a0897f3280c33787ec97ef0dc403e836697eb0eb419783a497e7018c50d4bf193aa18fc1724bef8a760df45754bed865e0cd42454517941621bc28b49a793fa01944d34beb82a208ec4ed809503e12fa650588790f25113e0cb816d0a6a113a5acc14f0846100a4f3ccaf16b21ce44f34be793fa019408e4be5893e07c25f1c4a3137e07c25f0c86f141121666b688591add2f0670f8e2112762f025efcd6d1ade03ec4fd4bdd800a0d822e9c09f0ba52f6e2958b388b07281c27985828b5720442d54bd98ffe22fc1174a33940e0c1451983008ef3255c4bb89528ddf1bbc37883588eb31d643bc875697af35b43268d6e97ab281c24380650f3d2f4e5b2874906b92f4631f8622979f1ffc55544d988ea11cc26c894894b71bac52d45ab8b562ae25e4ca0b16ae1e4a5e3c4a30f312f1659b8a0a90c3333c1268ccc819b21840668a5f188903360668c5c94bf313c6288a5f18792f0e6c18d81066a21cc5044bc19c3e11bc710459b8b3625625d9c7810f162ecc5014bbf85020fea5dec4a30f312eee33a8aa4977300d401781a88f4328143d08a8f0fc11216242847f1241232e12d88cb04591fce3ff897f12ba254a2d4c1850fe516962d285a906b12ed60e081bd14292ece06f89fc976328141d6828307cd1e5e4ec8796975b275437589bf135d2b06501823b13b608aa1dac7b3076a1f9a53ec5b10a7622aa227c3e50d7903be22487830b221d5a037cdb51b6e1cd46cf8814805700ac37a8a0303ba38bc225844f0b6208ac11d89fe80571bd450181dd1c5e112c2278a7d15820a7c03780ef1c5e112c2268443089e0fd40154a7d93fa267c11d89fe80571bd450181dd005608ac11d89fe87232d5c17a8a7d16bd00ae5ab86f5140601d41c8899106ae00ac55f879e95832b045d68e2e975f128c0a883fa8a6f07dc5b280bb09e5019e29b806713f92eb61f68b958c8225fc48c41b5886625640da4b57866a21bc504439185ea0e4459685b1115603e419a8a0880df38bc37a8a0300de2d5c07180e50ee92d5e717844f08961bd450181dd045608ec4ff4b41940608f406a822a96731e2c2664a3d81be1a2c4fe455f8abe18142ec43f787ee0fe44c84a1993fa23bc50c41f983ee28f40fc4b3790de245a58dca0301be288255cc87911c622aa522c9ff0476196a4d0cca1040a328a334ca0906a228f41a941d5893a0eca0dac04f140901be5968a4513fa1bd450181dd1c5e112c3c5806f0a56)))) (q (q (ReplayFast.packedGroup 6 0x18f41ee46ab8c421aaa45ac8bf0ffe22d24dcc9b90f1d18c63ff88e30c6131064608593188128a64ee87d517291eb60d38a290f5930be6bb8c2e953f16443c1875294c71e045524a518cea31323b8ccb306e10a264b087710511113e3c5844e8aaf1e741b88a6305ea155a3ddcbcd02562f2a206c7ff081910162028a5107fd00ce06d803283a7074c1ae412f8f7621343ed412d825a04ba1dbca9f076d33561c58bde991b1ce4646468f9c3e38842e48431085e1a3a669c17b0455334602382ea999f235c1b04cb1885e101256ac809128d1b4e3c186d283872e846158cb10c4200140e148599a8628145038d590e8a31a242bcd6d1ade216442b49318fa62b5236dc931147511be49d846e800f1b6c00345b5940619442da4ccd9ac23292665c9db046933260938a14998b22fc3ff88ac889f18ec2274cc39b5e36c4660c37f070a2852609c9ff0092304a65fc6350d7d32f619781ed06e132ee66284ae8ea71b943af8752996b20240074cb397ee2da60348b6898b331646144cb1974230ac4ff862101c2271c34c4ca986122c1248bc9171415329e2788c50994b35d46174c9f8092299264ec5b1179d325e50589d50aa21a1208cc9fd13da048408c4c9380f602241b64c91809601243d24a919b26368a374c6e9152131266d78db118920e141bf81d285670c241594a4f8e2238820fac6f5154907ce0f98a4f03e9323e3108c80991318843574c878c7224ec2f546018ad6180263eca3b0bb10a8e1f282a298f727fc23982e903410c5e6b683171add28b65168c2e98f3149435f4c7593fe08ec0b98b7098e7021c1b74b4d988e00145a64c71989e31440e883830db130766408c1c9777280c3c08bba95f327fc11d8af898df001434c4af795ee27fa636c041034130766458b23192a30725c8ccc109350bc65028047061e0bc252dca0b13aa2cb4342412f825e2852179c2f3140928be404800e943f27fc0df804d0345276614a87e28c5b18b461742f38f5228bc17942ab85562e424c2c9d913091c46217843106b914b650180df143d0646289876280df36546d1806f0e2236d208cc0a50231031e02f80c7032104d62d283590a5a10ca098c13102691f7e4e08a5a892300fc2484465917e1ffc45b445588aa11943ef8c6b8e8a3502634c7c50fbd319e3d98b2a98cb1ffc4a94c63800a1982630c9cb0f1d10d621a89fe98bf2bc45004c3193aa30c262ec1490f85315e5d58b4a98ab26cc3b241c78ace2b820e2c1c5038d314e37c86238c76188a626c7810ead197611d865c838f071c32449f583ba1bd4115823b140518b66ac8a07140a350c3a289f489d719c431d862c894313ac2504c4b81ca276a624c9ef06ba30fe6d783811b612cd64ae87f712a52a6e61580e0945b35645038d4d1ac22a6a0e3c1c7039630fa324ca27145916166d78db113de2cd432441c5838a072461f455b8ab6161236cc6d90dba0d8254ac24d152d18060e581c90cc2180454a8a26988f32845c68ca298871f4c1f24c419756238c45b4c3f91f6248c2f587cd0c720d8261dc1450f8512264ee8488886b282c437843508861bdc3d18a0094df29bc0d34c3987060d8237bc1510ded30de4048b7485db2a3c17685d689ef176428d81a080ab13dc1b04037806e015261ac027034130ce0a38ae28c971ffc33c864a98631ca41ac4c018a5a256242bc85706c12f0e12885428e2317746c6470d8e221c3448c476b8a6206d23a7c6430bd516de3b585b68def128c4de83fc864f093411d874e83871bdc19340e18dee03840e147df97861f7a1e4c0e10dee0f2241fcbc3107d17165e185c4830703840c1445581c21bdc22a45e381c21bdc2f1468181c21bdc340482581c21bdc41244e181c21bdc270410181c20402310c6f70c41207637b881c80171bdc0058c7319110ea660083a88b6f30042db4c2f9786361a616c6f718e130a637b8c6e971f2f0c6c4408f8146023c5c74c2789461d42612c04f0341091e12381bd034d308e33a895d0fee1702610c44912a513de50387cd0f922a5427b47298c7e246202ac055092118de31b892d10c11c9e39387288067010401942ed878a0bb260fc1470f852a4e4ee8b9481bb010406e44b38b3e1d5a232c6f71786038423287df063e12ca250cc0109422a4a54bc9ff02962dc405d81f6911b128c4468a96983b32b463b86ae97c72f8c446c9bd013a2822136ca0b10de2232134c53504da09a260dc8e7101222ba60cc4a5094e2ed2387c70f0935305e23a8948974b282c4df8ba4982b27fc0a38c1388e60682608c14917c92c0e4fe88e7160502fe09d80bf06b9303e043805316d130362b88b6a981728143ff868285d7281423982ea980705445f2431f9aae0c7c6ac4c01940239ac4ef8e6c975f25143c28756951f175c54785da971b0824102835c8def319463381dd83ba280c37b8a00904335b44108d6e8da3011c18786d097172d1c70b4b6b900a202c1ac4b5b8a1e0d32566c6750edd24de0c289368e271c4c34d404f809e27fa561c59d118e2004457432781c227fc0e88b7f03850b8e1718327155d1f9e1e187e6954f05343d644cf940e0f6c0328a0709060ae43cf431d9756251a105c4cf01c32e2c5c6820b01c227f216fc2df063a2aba540c8d51ac9260e231898294f71ff44018358934713cc0ff8ab6899f133c0808ac3176d) (q (ReplayFast.packedGroup 6 0xc3c6684d0b90fa231c3d44d0994161bac4ea85029233263448c428b94660bfc02d806106ba0a2c1ab4d0790de28241408cec9687025459f46a390fa28242878b3f06a61a8c5a143bf8c860efa52bc375051e295a682caff1a0719f433f853a9a0321bc3c341d3870a074a3fdc8b90ff533f60bb8cfc884b28244378424975b14ec5d64c9b88c6094a4d4c63d135130ce0a88656922b1fd448a485b94e20bf22c6ca0512ba1632392c9ff08c630ca215c72510b610aa373c6e70c4508fe0c3823e967f282459f834c93cf31fc5008c9b13cd2c263ff8b0898e727f40528c73023501f603b811b010e01fc1a6407780ee01f41a64081811202041a64cff82e627fa08fc379014a047c061446b80ce14d42354cfd88c6233a5bcc9fd0f16164c29a8b7899f711d40d34659940e0a741e88bd5014e278209ac65902692fde1e8829d17ed307610584ef188a316460e4a63928a298a26ac44909a92e764fe83d701be269a387c85317391a06340870e8f5b1eb44ff4cf987da194c4c14a77940e0bf453b83028be3282c29d875083a307444ff4113815217c40894b998ebe127c04d824d17312c5e50586f5162d33de4ff824d02a2068267ac9d5140133ce37a879299e321cc197822e99df282c43c866a8c63231c43c863097d3282c4e98be899db2d5c1ba8a3899d7143c51c4ce98cf214ea673c3630ee929fe53f89fe8eb319d43bc8759142d2a164ff824915092a9e4ff850f11722a9a310c473140a1fdc23a84630c5d0f2610584ef188a31642748621183a31dc64583c8964f11a4544485d88c62a22392c72510ba10aa558c73305220bf2211c77714010ffe0a7842307fd27ee1ed846a933b191c602485582a22c9a399c32113f503d617f80f50f3d12d614f88370f3d0cee19d82c883fb0c2418781fc84bb097425a46ad84a226720fec20303f90c5e032873281f73294356831701f6311c38947bf8f7e281241dca0b0dda145a32fc3630acd04de02e82fe826704cc09b835c884f282c435865e8407081c101835c872f109c1cb42ad855a28120abc15703711f8641d883715610ab63cf83070fea21543f0410981e2042418042a7854e0ab438d45f780ce01942fb45df88d2177a672c0f1021228ca655c05d061e29aa1d2c3d107491cae429872a98431fdc4ae8c2097bb32ac2574b8d8e6e2f745c64ce388921db2558c9231562247a50cc8d5143133865b2835c99bf183407b4905920a280266ec5750e3d336650586f513aa1e624f6c01b003200744f645e39af220fa12fc25f13f905d60ba85e319b1336e3718d4299b31ce43894cd793fe118c653c9ff0476329a64fcc9f13fd05fe172817e99ab21bc505420f841e1e9261bc8a909a5270e5008641138627663708c370e410b2616489d8998f28044ea86410aca2b1c4e18c3784de30da653c151034d32364f18c5b95a227e2571c9ff08c605445714bb384b62ecc4cc4c5193aa1a12627c7810cea283253fc24914fd30de49082e5132e0d82560c9ff1406090c0c08a85158130be501823b13b6267a4d6c9ad16f130964fe8bb70255132e2318151093e101a1d4c3a90995252e3ff894a941b1d7c25943cb941a30921d5c3ab079530b63768a0a91df1b7435f425f91de097a387c70f191a0f22614c5310b35074e1c081d2984b2434606461d8b5a1872606ca070a021f24293850889c736d42714c0180de138a5f5cb011ac92e3e6db84e2966f33545eb49a9928a26a2550caa10b7d05f60be8c3a893312641b0412b9916280463b8c3d18562e8410584e902552c8e5e686171795070e04280c28257070c357812a8d5b35645038d4d0d5a35846a0874519492ba60548564899b25141ac85310f021332569c785140214f432089c313aa15ac15544e78c820b9226bc4d709cd1e2650186ed0ebe1e2236bc9fd181a2de236acb231721126636a86d7142d04ae389849915a22b4c5e68bcb0d3204ac0028c46956f04042744a199aca0e1e6bc8a9e86ff27f429a878b1431074e1c3837f03a5268e6a086ac8f8b36a46dc46ad8d5a329461786e31ab21f120bacc77191605d20fec9a303fa2ada569cc2b13fe1c4c0ba89e313f3329c627482d989e1b6462847fb94120f0c4fc46018c0227f23fcc015001a2faa1dac7fb032e0ed22c7c7f90b1e3002398c3f103b21cc226dc82d09b5110622084da905f20b441744df888220ba1d4c3a909bd135e1d484d6907f2e3c41f4abb971e366254fcb8f1b2d03360668c2c895f331c2574a5998b630a2527c9df140114763fa851c944f0d8c29d8ae893732eac52c46278dde189a4c2c9b914151d4e3a98a0291eb1e344c246d38da6280a412c86f186d1b463688a04848f091c4ff447788ee30920ebc1d713fd200659b8a0a850b05bc14246a18042007435047e391ea282234dc3ed02ee118c5124589953e280a275c6e709d512564008588866f0fbc19b429986620a620bfc29f092901be0378aba817f022405f403382fe00ca151c97f00ce28d415142c385161f8a06ec2c301b9122631f848882eb209434d40dd82ea0372430ca4f1c3d1e9e3c086e50ead126e655870e87930f2424d471d8fb62b4c3d345fd940218fc373871c84bf27f42ba89dd144e17f412f88fb10c2248c31c87cf0cc132ce50384f306ba0a2c1814b7d91be2df2626c8e308c922fe03d81ee87bb) (ReplayFast.packedGroup 6 0xbc6a88a09044a088410881c71752300c24f81510fe207a42f386f51401179e50282c912161e620f4c09b093e11d44ae838f050207a2258cc03093e054404d80450c31071e0178d51141205440e3895508ea255c5bd41c788ea182c30489cf1396187c4ad896116f500be4798225044227fc0e38d51141212c44c88c1f0c86051c1e886750c0a181c108802f0f0a2ea45dc849f0fe2179c50086f50a661cec390402f844e262c01789488bcf25fc15545df85061b32258c27b06750bc6504832f12c5071e33a8211044e35442d789ff044208940e382f1096228142ef897f15a512c64bf894e85e32c2446387ff0bce179431985990b360d6422484b1131625220e3c85d150e071c46387ff0c6616642248948838f2a1c2398a0905060bc433a88510ebe071a42eca05118e1ffc3198599089221744a4485188e60a0c601849f02a2026c3298406838f2524428880f038d151e3fa854692d7280439b896a98c7318c1ae47d98fb213dc5024b61808e2d825dcc53519f92bf611285af15fa13dc3a18463129114ce5dc853300d234ba6a9cb65071d35463bb8a00886720442194d4f93fa1e142d689ac90470d644118ade8da3281423482b90da132c60a6835c958b0a7c14e8c0894cb0a0465847fb86ba227c0218a648ec72b143b147af8ff61eba636c9ff08d206ec0d14c3384f230ca4d5c9ff08d21dd40a88c6c8c8f292c32388ae83ab0f1c0ea47e78fce2822486c0210046281c15c84f3052211fc5194185830a0b1413343498e4209bc370412993fe08ec0cf4087810e01fc09483490ba90f86251849f141221bc3a84055940e24344d583e100a93526407895097031bd45c04d4792fe253a64fc9ff02e6327a6a2c8e70fea30122a1c25b0f02150a543c46905722a1a5adc64319f92c1e5838b5a9a7f2cc401c46198c321012665c23b199534f642985089a7727545004d3986ae1dd460f4d37940218fc5e887030e4134664ea8798835706ec0a681aa8caf09ec32b4cfd930e1af2627ca0707b60a745ea4ab395660d722e0c8090b810bbe43c88df1016167445b859d189e2814405867910960b1c43e87d711be25f44a984750a620bba425c97d128d0c46504832f17190bbe50284c9109610cc18882ee99db05ac0b38a9992fa2a6255ec1dd0f2522864e988a1157a1e4a655ca03047a276c2914c679362140a627c87911be231c405859d116d31360ee86ed161d1d2e2d8874b0a4510161ae865308091f6e28d82e70fb5310629a898d0a2104ee085813b07f530a6473891497f3118c30c4a8f97f214ea2edc5db151e30760278a04961f092425b4b0593fe05340dd87ac80af015c1ab4a519416153433543b5853e0ed2070c0e113fd1c6e37a8a5085370a6c13a871a93bf27fc0208b0e9353278c500496f86b214ac4b7497182d226a2255ca0113be12aa340c47512e11236502804f09190a2e1458a068323064450243c98d020f22433c867188103be37a80ee826b112409a44e1960a281211fc4e118390046008823e984321bc6764a958ebe2a52531ca631405135626a8a0281f703ec5034bd390ce31325d4c6ed11a5166e0b3859a971b3464504470f8e1e28124fdc9fb140d2b7e3398c288bbf0ae42ef4aaf9956281a372c6e5189d21a64348c66955b282c3cc8adf0ea12a865568a00823f026408f4a0f99fa27fa4b3ca0115421c82089c25b022512d617a84b48e771cec5c6425990ea09622d4c2d10b510a264dd8288876b05ac1da47c78f8e281a464c09b167d22865d48a0a8f9f007400c81d08ea7282413e83750cd11c5e4ba896689ef175c12684f68de325f459a455992fa30821c7c403141e069a158c53b180900be2ac89ff08e60ac4141802f093e229c1c788130ffe20245d88a0705e60c242398151080e1ba45018b1714011ba60a8823b18be2f4a35dca0b13aa1a722acc7ff1409155647d83610f9e2aba164c1510d750ac65048a5b140100be50588a1114e00bc158855514010ac650589ff073e229c1c788130ffe2024408880f1756281450386ef06fa1d44282806d11920b241ab402f941200bc4e082b110221bbc3a84555914e16c450586f10ab215540b7816702da1ba44fe80df0ea61c5c34e46bb88e61aea0cfc19f13fd34d669a8a0a9347268c5024d358aa207aa1a5c34b141133ce6798a0a859309e41644817936e205a54dca9b13fd34ce2798a35940e0c0c51a83049a63282414186289a5f01340d44d2d893e09ec61949a98c7a26a448089208943388c72c84a09a571dd44c541d588ce07521d3c3af074e2ed2694c3af074e107a202c28108092efe3888bbf06b9349e1f6835d0ca60a042654a0f808a283a177c04f05dd2c16504827d160a048c3344d2594120a0c44e434b84ee0d2a0fac1f51405348e4fe83d700ca2c6225cc3ed083e15121d9c4b9076534861f684c5059a217268fc09b03dd166e40184490b3534763cc868d094602e20c8c3610c9a064268dc0670f3d03e62d688e701f1346604d8379069d216e503848700ca216c5ea4d1793fe11a464f4d1581062da41a94acb941621e45654d1396ae21bc33441b993fa0f6c08a418786ae061c03181b883e713cc0fe809b03e5344625187988c9f281c17a864f146a0c0a687c2f507aa22ba564c25b04aa280c5648aa49a1b25743414677830219dc5014cd1940a))) (q (ReplayFast.packedGroup 6 0x1ddc500408793fe0544609404f93fe11cc0274075901203aa027c08713fd00be0078a83044a088410889ff1356329c0a8807500da01140fd81f1017620ec016ca090a1e2cfa007c02d140a00bc4098135005e204c02789fd0b5e282c058802d140a035c1128211001e27fc23986ed10260df460a81470d8e1d44440887f017e14ea007c4fb001d04d650382b901f319d4074c97f128d02fe4a2876a816303e410885af04420894017802d140a013c4fe80df102602c45048a0b093e0a0c4ff8a9708e60b2460181510fe2101c022809b034224bc05f835d05b2344c07f8669115603a417a8a3118ba190c09a8a07057219d44bf8946826b11ec2f58a4f1a7d03e610885af04420894017802d140a013c4fe80df102602c45048a0b01ae03e409a8a0709f6003a09ac2110b5e0884112802f005a281402789fd01be204c0588a091416035c07c8a070292003c53989ff008a214207cc2bb077d02c65a58a0a809f282c0168a05005e013c40985af056e0894110821113fe11cc07c8c15183e011c16c82d701622d2c504850f1a262c5c50040f9805a28144ff8a0b005e013c40985af056e088410882bb00da2d2c5048ba91805013e5038a0b005a281401788130b5e0e8c47380f9109222bc5ab887d009e03ac27d806d1a6103ae682884a810f233c45c850f008e2592027ca0711ce00bc40983a31416212443f802d044a08445038af3140a0df460a804f026900b601783a3005e204c2d18a0b010e281c440887f005a1bf4411402d844203ac5048a0b10e6021c503802f102608942d78211005a231c129402d893e00b40f48b0b12fa27fc0a88c030fe22d9404f8ca7008a068405d835d0a3633d428f874312c60d0420386530e22248c41a8a0112b217bc29d402d810e281c2d780c913fa239c2a3887d019e08840758a091416021c503802f005a204c1128211013a127c57a827b06ae0df462e814914fa07ec67680b313fe2b8c0218a6684a7021c503802f10262b7c0758087140e16bc505854713fa25f443f88810a76338c1be8a31141227fc69689bf19ea1e6210cc27b146107a631089fe81d700bc40985af1556282a043c67501d600bc0168813044a08842d7821103d200bc40985af0ede08645048a0b05e60864504802f0ede0b2c11082110ca209c410c8a09141600bc3b780eb11ba23ac40985af04a60b2c328872501da021a179c8c7164a166431982f30dda1d7c5d742f38442282c01782cb01d600b411285af04220bcc463837d1822052429d843f013e12542f284f685e70d5c03685da83d327f406480d705e6204c59281e914161dbc3768a0d068e0a243af88c717de142c28685d506561d620f4c5db093e27fc0a887f103d225fc4a942f394122aac5054271813a3042129c6ed19e2142c4628758843300bc40985af1556282a075c02f102616bc46388ae810f27fc0678a09005a0894110821105962bac2318d390e4a02c407580430afd00be6a88a09093e09c45038a0b005e27f406f80c91aa228241128221043216bc10889ff04a60a1c141827b0502281451888c705da0df40a386330a7614342cd86930b1a019c23a838f16ca02943af80870371094e4ff8a0b005e27f406f85af05e628c419a88c70ffe18cc2cc844904a611d4231894884a71ffc129895d12fe254a19ac02f13fa084411082251aa228241798a3113fe307c32181471416281423983bf04a6101c4978cf512fe2482179c271140e35445a98a0885db1ffc2d14271941600bc4fe80d701b635445048225044208441768a05050621ec4ff827113fe12dc1768a05005e27f406f8a0b10f608944be82111aa22824141880901ae036c11085af078a0da4457859917da21fc224884b12a60bcc5058a0911860a7c6048a0085e728c469c837d04a63054321853b11fe06d441a891e84e30bcc1f3827113fe28241418253028e307c5b884070162345409c8335174a1ba2138c35706621a54041850f04e230b469d814d0d8e1e6225bc2ed140a00bc4fe8d51141208941108211053228c41dfc9ff182a011c50086e510a10bb601789fd1416147443f88810892354450488090ab2212c4ff8d2d14620df4411427184e21d240a78406805f282c01786f5140100be33a802f140e0bb425b85bd1aa228243fb82250442163c1df89fe8b1f264442586f11a5a27fa2a4c67f0b1d12de0178a0705da16f407180e50fee35445048225044215240178a0705da16f41128221096e1d1c33e844913fe00044c88147183e23cc50087eb0c861bcc37087211286179a25bc02f140e0bb46a88a09044a08842d7821111e628045e384b7170115263c28675123614d42a489ff16b634e22f3c7d30e19152650387f7000215644258d2d13fd12de3fb875f13fe176c3f8815103d225f44a942ed85da1bd450042ed842208841128d51140a00bc25b85af05da2b821dfcc1f11e60efa25bc5af140e2bfc5028a090506152443d83e716ae306c5d4849f0d462a5a0e3ca050786012444c402f93fe35445048ba9093e00bc11282210b5e084425b8c0302a2027c04d81c7175208441108d511412300c04f8151096e127c3f8802f044a231c3ff81e915f9071e502828308e6179c54a81c68bcf027c141847309e6342c3ec45db980627fa176ca090506127c54a89ff08e6054402286ce838f176c176402f93fe) (q (ReplayFast.packedGroup 6 0x22d2469c67509a504060808c5914b2297c55b481d91a6311452c8c2b156d110640e8440896312c44ff4949832e25c22eac5d51415060e4698182928735ec54f49319af62aea41fcd7b107d24a66bc8aba8b032c042c049239602359a46ac8d50b0112be65684ae923f32b45c840cd819a320a357c0cd1909002e066800a81c30384357457381c23202105c20b0ae513be10584ee820304042b948cd960e282241ac1730765187630e8a088ff705cc3fd4695906a282a2d2c695140513260cb84c8879316944b7423f847e0f22308c61114050aae46682aa83eb19d40fa44d988c61362378c5930de11c3643c870c90470b3441147df90de1f7a41cc83914051d663ac8a0a8ec71d8c501447b898a11ea085c10b140922366548a04849f167c58441d5849e07523a5c1dd0e9505c637c8bd081f703ec316414182e2050243bc16b11190dce1b98a0a8c4b189450242c581b60b140ca80368ab721dc2ad427d851e09f2434c7fd10d1166e0b5859a92331fd455a49099176158a47fc53b1a891bb63ff88c70a7608ba220c8270dda1102479c7ff1291234e08084ee866328046458739078906ae23981aa85470cc415148c99756254a31ecc49039a073c66143b78cde0eda308c66f0dbd0ede3c28c4080ab0edc02a414182b20502288c8c70b3e0342155c84f0c220e4a0fac78103e90986288863d0d8a098415548c588c624dc22b45598ab2281a38ec71d1409230e04e8b2891571c44201437594120dd449444cd931a1332450c9371a712266504832f0ea516b62d68c28911b065c2a68b2a90f707745218a0090e702745f24315940e0c54182486d96ae282a2d8c5b10b3e08a242ec6411231214650483c31a4920ee4bf8cc68f9309e41fe451994021e2c31d85188b4f27f42d38571135918a64fe88e30605156e37d855a8a132774436449d9412025431443b384aa332a1d7ca070a0214244c685290f91092e24e824b075e0eca2bcca050a3615e241cc4c5168120d64eb88338aa21e4a411c4c516251fb651f85d88fd725d44ab89528e6f1cdc50047db9ab2281c2c0883d18d623523e5c46302a207c404f87d88f7b2024317401183b6076432883570efa00f400847b58a7607aa22fca0707a2117a3ceca0302e614b2311c62306b11e1e1c18cf88117276c045476b93ae33723b1c17304651d1e3a38a028eb3273462a4747898a2c6a392ca0707ae089a391c67910222952378c78b0de11c36439886f06de0de450446f3940e0a5437946ff8f16257a370c36f0f3a02a452786e08de70b2c3cf46f18a6a239c4af45478a8e280a376c9e719751b1e2628cd50f0d18964ae87b50c491a5611d8cd28c372d8c316861a88030fb4200469391ce2bca33fc8c70b3119f614387da8c3f27fc0a580b703ed187628788c906b9179e54d86ae8bcb11244a345db8eb61d9c50b45d588f234622e5c87f175d10fe4098475087e1a0a2d7c67118c9163e33a87f28b0320cc41c831f1ac915fe463859f0c6616645d1455980ca120c3cf4527941209cc29344c9940e239c3e98b6b099113a610584e8825f04bc5024557940e1fdc3e545478cea1fb2293c023003a33ac504410b8ec61c8a078c0f102160dc2283c931140d13de50481ed1471024e04987bc89e3293c5e440bf940e008401180be84fb008c00e827c896f28043ce855713f911ee0c080df13ea280223cc1dd0dea08c219ac3c3066910e626284d2884b1fd430e43e78b9626e21e2cc99195d0f063dd8b4c877f16541768add16110da65038d570dc63332181c9fd0f16141a161ca07060625fc161434792fe24821a0c9090c450cd64de888c817f0f4405f432b940a033c32884fb04ee25e2179c5dd14110b6637a8798848b25fc122427d8a1e09f415942d792ba3192161c8130572251a151c29511c10a2e495892d0c9109c62938d3c816f02dc05d81a684a722845054227940e0a5c5ea422591be16ea110c2730585084621c8c16826f281c2798487026e2aca0fdc023003e27fc0a5889f18e907a65038d5917be20f20adca0b0dfa2fa209aca0b0dfe33ba068c8af15ba22b2017c0670bf5003e01785af001e038c50586ed0dfa0d9462b8a09093e1fe44ff400f801e03440728775005e282c37f86fd175603e2075c151008903460178a0b0dfe1bf400785af175603ac226877506c6009c513853b18ae22b40688a0881d700bc50586ff0dfa2eac07c40d190fa2c4205fca07056e34ca058ca4f177900be01780e5001e038c3ba80f9114e2c5c500402f805e28044fe8781001e035c06d877514162c5c440887f089201b450383db19b2128c3bb8a0913fe08941108211141a300c0a8809b01f2204c3ff8811175628141be8473152e13cc518828b008a0a8c659406d9012212a017ca0b044a0844058806d140a00bc4098809017e0344022847313fd034650280d108e627fa068c5af044208941f080bf140e2814113821113fe069c57087430e7e1d7c54a81f703e22d9429b80d1013e342c1ae87d9000a0a3c0ad86050cc203ac5038a350c9e0f641e68581176a21bc1e08a0881d725fc2788478805f01b450283e1005e03e2068c287050609fc2128ce0817f05444ff406d844216bc1088bcf141203440078225042201b44ff8151159a2a0c05f40d191a6176a05fcc350ee902c600780d1019e1dd45668a050fce) (ReplayFast.packedGroup 6 0x24fc0b886bb1496191c21986b70b7d06b6500805513fe282c4a18a09139627543ff837310fe22045b64161940201544ff8a0b128628244e584a101321bac4ea8bc90f32128c1bc8b3d14720a1c4f883c7077a28945018375003e218c12989bb02e6121c14e850507da106c0de81c1035a27242608bb5094a324c0b0441b94021e444e587ff1406090c4b286c10c821e2c20d450580aa28044ff8a0b128628244e589d50ffe0dcc43f888116d9106e2158720835b095c35681ad0835128602a89ff141628044a18a0913961ffc37589d517921e642518375144a280c121817313e6207458243cb93fe282c5008943141227543758bc90f32128c1ba8a251406090c0b980490786242219fca0b140227544a1805514120dcc5128a031046229c440887f16d906ae3968b208233055c011840480ab282c50087df141227fc02a8a0b140e25f450081ab140a1fdc5128a0302e6090c4ea89ed0dd62f243cc84a30c422c1453383b106e6341c43f88810232281c50086eb11ce1e2c1e5411993fa03245058a07144a280c4ff81730c422c1412189ed06ba0e0c3fb811905ea2b0c31383ae85ef1fec25041ab94161f7c4ff8049141627543758a25140628241e187991792128c5548505067e18840d582f71a2a327a236c64b11fd01565038a0b14021bac5128a0313fe090c0b9881313aa25f44a1879906e62f242518621110221fc68387af160a11b4502838316da114454689fd11ce0152414cd9f0bba20a24a1c9c10dd627544a14a6d85022bd21f8c3f1090e24cc4f08b9e90c727f4064812112e908e611c8bc284a7282c43c82529053210443147978b2e20a2138c8e70b26192202ac271181a015450047918f2223ac3cb4351941207b453683508be7032411945bf8bda17cc2df4a738b262c22431c6a910c5055e44f815706b925262cb8948905320a41d449c58d5620542688b8f1089060e08089c50305218e4d2886294e32e1c3538e030d11297e6ab8a07107a336c46a486390c62e5c2cb8b8b12930ea4713882890cb1aa45cb884590c62e2c2cb8e2709ae20a6353849289bb36d426e45c38b862192413c5c31c311fee5a388648ebb2d1c70c46ab9b4e2112005c00b105116de00588268b2f39643ae44939cb216da0cdc597141505860b084928273066c09c45df82da25220dac59d036913263558a0a88db1fec4ff41ab82e606aa233c5df141109c61388a06872f05bc26440bf817e281a02cc2d100b10ad6236839683eb07d4501424b88ce092a151c2b50545211e42389dc811b02341ab41838306316217bc47305ed0da65028d4106d128fe2898a3e94b30f0c6034a5581c2126a50cc05f030922b64378b7488fb22b42cc887f1289029e053847c8aff1e042bf46e1853e1b821efcd41140a281c6ab86e314310da66a5836884bb0f7c12e485f9b3e217a528c3d1056e2fd242fc85f063e369a521cd9f108a21046d385dd1b1a20ca498c97f09cd0c7e494831f1261273e5e68615179520866458a01145a329441081750392273a2bec6750af927766ab8a0717d6277205fc28f017d28fe30a87ec80af278402b4a258dca2802506c29906ad06ae121804903551ebe50489ff00921eba484c9ff11e2259246ec8dd12111cde65187371941215e01180210645079e0e581e710ad006e00c801b064527761c38cdb106501be0378b62939f2dfc59b49cb940a01241e18283038e29c417549bd8a7622b24d7c0410ee912262448a5090bb167c42e4821940e32945168821135d14463ff8510908f2fac42348339a9620ca4dcc38b064526be34c8174909705e40bb884a935b0b34695411593fa02945c281149067248c419407f807601fa44dc2c1075a226a394c97d16ed0f3e4ea87290a75049e4fe80a5024e0f3c08a44cf8bd6247414f84ce90b7281c14e83db10b51096463853b0849217643c885c926f27fc1ab89371509207623a84630d0515ce40e8572928721bc4d74847870e2a8c4a142f785060bda39acd4d1ab228b46b08d93126236a442384d11b7236ec39a8d9f1b4502e65ac80b8929f281c23f894e92f70cc463b89e692f3003c5c145f780ce17da4bac9fd04aa2f9a45bc8b7141124660c68a2490bb231c48c457793aa15da199c9d510b90af619982bc8f2f25ec3cb497181c232245bf89f8872f073c1cb474d9406148c52e874c8cef19dc4ff496f93fe118c02248f793fe05dc23488f680df367c037485797ae215c5028745140d0c8e5ef832314f120fe2f1831f107d0e265048bb5074e0e241a748bb841630aa087c10f0f3d220e14088e8903b30f440e4833870e250c18fc31f1ac10c061808a7505f90b8e6c688831b1d03ae4ff823b01d506d640881b4846b060411d823485bf0a3c53b419585c60b7c3f24059832a0162392c593118e22ba2b9cc2b0ae5005e5038017002a2784392419994062bb4625822c8273227c0cc828102720fea28dc51b1839082e1058c5914b2297c27442299406037c12a822883a31c4c0e88c888d57275441942b38d560acc48f48b787622272365c8dd117622da2cbc6cb0b2e1e6218aca07051e0c524b1cd17016a2cca35eca070efa313a2fbc0650d790c5e18b85f692ab003c11a494f853a0f6c332ca070efa19941ab447d80ca11f2159cc8b191101fe504832f15ae258c03f835c84ff09fc15948b590de))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc0e5c15108c6280c11d818110de1e8c2518c3315ee276c22c412f93fe27f40048a03140e072c09741e3939e0f02097ca050fea0544231823b03020fb4460886f130e22d466b80eb03421e8c28d84a30dee04bc67c82870cfa0e0c3d2850110621b6449f86350d85072e502815108c6280c11d818107da21bc262847b01be267c2a181db03b2222c07581a108ae10d4143851b02a2118c4c388d10fee0b9c3d2812f0e1e24fc5378c270f0e0d820e2c3c71a6906d64ff8339059100d612c88d1098a3354245859d1a6900265058035140e00244c3867515a9030e5d081c5191100260048a008057389c17b400983ea00d40158a0704d200d44ff86f50f02072c2cf802b140e030c5038809140e00ac01a823f117a0022061c9fd1a9e2c0c2d38535036a02a4305860901860a4c40588050dae2ebc4a2863b0ece1c640f1429391ce167c45788490b9e172a134c3330fa627544c686f5162e140c44085df0999078e40b85530d21002637a87810b3e19d438d875b03c62394004423f9412072c015803503be281c37a87810b3e11f4457875711ca236c3ad81e3930e254c3b08c6712b5077e19784c51135072e01a802b140e308c50241c998ee2e8445d8c7f192a077c0e481cb1352078a0efcc77117631fc64a8c3d09d227e44b881de83c71a6452a41df847e0f0424d41c5938e03844b881cb0d3106d64e88794830b31dc61e849b18b608fa086cc8913521c4a07ec1810476127c231861f01f900d65058a07006a32d2083c98d13fa1e2c4ea81c4806b28045038a0313fe00d44fe859311ce060466b88090561030e504832f0e7a11a40c0823b1412127c14189ab01d6132c58e84210c3900d6500802b140e00d44ff80c3196a1144225880908d2280c0c08a090d2e08ec083833313aa190414f87d30bd606145ab888111c22ff41f288fd161a0d8c29881b5021906163d184c911fa19e42e0410d911e0d5a083c03513fe28245038a03196a0afc234810715f2276a083c9ff140e030c01a8cb50896280c2348a09093e0a0c58e80fd830208ec0a880eb16ca349a061ca0913fe00d40158a0704d2280c65a81810476267c50081dd10120d04501823b0302267c0ec81dd08d20afc6178a31030a0b144ef8af7045a03f4083810d0a1e077c0f187e9018613c4149434186662a2c4ea864118be1f4c2f5888111fa2ff2134ca0110f2275c1bf836b04d2280c23d879285c3209c2e189488563281c4fe85350f1628dc4c38a1d0f8e0b8432486d9197d09a64eb82690ce219e42a6878f0d2a201c3db89070d0509a64c389470bf2203440386950aa215341a08aac8217281c13489fc8073239c3fa89870c96113c1584035940a00ac5038035130e103201ac02b140a231c50387f5140627fc11d846302a206040d0851b006a131433f8987166a18941f240359402281450387f5140627fc11d846302a206040d0851b118e00ac085884d19ae261c01a89ff140e280c4c38a050056231c11d846302a206040d0851b133e077401c8987166900d64fe85350f1600d413840ed8d32038201cca0512ba16bc33c858d121e17c2015ca0b007200ac37a8a008057281c5178a090056280c4ff82c9067100ae0158a2f140d00ae5028ba109de31dc06688bb13ce32e465d8441140600e40ee8a09093e37fc5038c7f187a0d942628a5d1b821fd429f89ff02a208ec3f8846316ca2804615896f016e13a467c886106ba05c4707828101da00ac1fe43c78fa6068a1b2ca091406009c01c81dd13fe0cfe501823b098d068e4c685768073282c0d18039001e0cfa0d1c0391412281c5018a2f004f127c4ff846302a234b40c0823b0ff203ac0d080270eea22544ed83fd0e922d9459d4039941600e45178a06807300e4504849f140e27fc16488ed0672068c501433993fe118424f8af90ff21dd20d6ca09067212720d1c98d08c228044ea87810c8215dc4e189d90fa619dc4a281ad06ca26bc0d1436b90f22df201cca0b140200e40fa433f83ea2802107c7bb188d06b629488ee807328240d689ff140e28143fb89871402127c0c0846302a208ec01c864113aa15dc1728921008a1f4c0db844b13060ff44638711190e0a1c3878c38836f28044ea85430f2615944e1826b07c900e6502849f07da260c23186a10ff208ec69681510302281c0d084b1071e276c1c1809b010a00a401281ef041201ec04480390ad208542e3403987da281c3fb8a010a862314204840b0072281c3fb89871402266c46f89670c6a155a01cc03907220daa0d6ca01140a282c4ea876f0ce219e429d879282e3322c64a8a010952323415940ed9b1e282452f80ec82c3384c17b40ed93ba1714414405587ca1dba025ca011416275402a86eb144a280c4ff824312861e641b98bc91412128c4e5887f0ffe0f2c250809906f227c459e8a39050e09ec02580ed0ca20df40a386bb033e11d410784d88097280402a89ff1416250c50489cb067e128404c86eb13aa2f243cc84a306f22cf451c827b144a280c1ba801f10c60dcc43f888102c206b4241804b02e21144604878b036e0f9425a8d370c8d05c65128ac0809727fc23180551402282c4a18a0913960cfc25080990dd627545e4879909460de459e8a39050e28945018375003e218c3c887ff06e621fc44089bb048605cc4b287ad00961b0464881530856) (q (ReplayFast.packedGroup 6 0x103464b8b65078e0b6c6ac8a2d0e6a207442f812f01d6187c00d871106ba07446a04421881228240688a5d19aa25fc225843d18be03ac4ff81510476280432089d5081a24845b288aa883734d4500440d93aa128c3c743398ede27fc11d81510ce219ec4bf849f1402183c32089d500aa29ec49087c1103a317c19c440988121dbc338867b0cf225fc500864113aa24844ff823b02a2127c29d82e718be0ce2205c76f0ce219e42a68a290cd61bec02a433981d60ce2204c49f01a200242628a5d118e114422287ff12fe112c21e89ff004e05443fc823b054e06843458a73045e2fbc01284b50c890d560b481670b3a1cba153c9ff0476054424f83fd05020e3c187809b010a08540f7807b171106de37c81ea81a3002406882a706aa06dc1f6847f093e27fc07e87f91a5a23140ec877c836f282c1aa82a7036e03421e5c69715d506de0138a0113aa27fc0c0823b12fe27d45ca879305ba06da1e0c56d0b0d0d561aa8a0a86cb08245cc432793fe26ac3ba865f064d0d560fa8a008683280c37a8781162e16cc269866f0a750a9e1538a0a861f27fc0a88d5281f7352c07d42e580b60c3c48840fb9ab2358407d42a79412034400489ff068227f415382e507da118c6908a891026164c5a542e594060d5450042a781a228244ff846314020d940c0834119ae054411d81a113fa164c437851b1182157c32089d50f16164c11d818112fe317c3c782e512420dfc25186d906c21f2c35f85e1054d0dfe36e8c7886cb07d4500435590de0fb423186f50f0219d42cf8aa50e2a2a221a0c0d113fe282450081f5047606044ea8777133e0774342410d93663182068ca0b021a03444fe863106810d0e37c8518868303440868a01140a27f41a1834114120bdc4ff42e390d20152134c97f14b6251a068c10d10f20d0c50081f513ae00244ff8269118e1ffc0688a01021a09a41a182e310f21bd42cf871b05e61d641aa846481a3282424f87f906ca0bb428880d10f2616740ee8551000216921b2c49f03ea1fe443c89d701be0cdc0bd89f50f25006e61e801a86ab1d6c3b384fc84d327fc5008151021a21e41a181f5001228142398033066621ec25182688687280412c810c8683275c2a088670df21a12199c9ff05ee282440f823e84b321e4514881f0d29056e4218b870d52096207dcc771742329407d81e70bce1a645bf89b8826b04d407c815b17550b9e239847518150436505810c84d3076c4ed89330f9104360868269174228041738cb905c1043650589ff06662804086834105ee2814171c81f0ede0b8c338853a8683043450083331406282443782e314122814437881f18be08fa171c7ff13fe280c11d8151103e317c3b7881d0ce219ec022822b144e168c0718b0d1266128c5b38402847f25fc4ff8473161a296c25189470cf61162086ca0113fe0ccc501823b02a225fc40f864113aa2484086849f047e1ffc3b7881d0ce219ec29d804518be0ce211fc009174213bc63b80cd11760ccc65c844104d2279c65d87db1ab22fac1588d9f021a1774420897f140219044ea8921103e27fc7178d430c5a352c42f8b0d0392370411f8da31b2636546c782e310b221bc52d822f18490ce65b2861f177d072624f8151140a11cc14183fb08620eb4668835501362efa086c97f140219044ea892105ca27fc1998a030476054450488c110de317c08687ff0ede2074338867b0462267c11581a1194e096c4fe85950a36156c4ce855f0db21afc2f68525067104360048ba109de31dc06688bb066632e4220826913ce32ec3ed8d5917d60ac46c688471412280461e8c2b09d228146a1862d0e8a352c42f89ff140608ec0a8886f18be25fc32089d51242207c65c8e2f1916367c6c98da31bfe1aac2688d431c1e3564586812f0392128c42c8e1f021a2d94001871086730a9c1b0433384d20b9c50042f7893e23b2179c67512ae25dc4a542e78b3e1c6c3b386f50f0219d44ff897f0c8227543b78d4707c203e43628a05101e0d0c340897309da05fc4768777141105fe0bf8c08839321144e284e3039231a20e8c13b04fd043663b868f0b921f3c08641c998ee27bc61f81c903a10b8663b88bb18fe30f44ff8c2b09d205c2162ca010f161f3c4f4882d0e76152a158c5e3107e1d1454e423f9bfe383c5cb8b8b09ca21c42cb84d709261a9c3448e03047e0bcc5c3401b98d2215c00d81e718e2311c22a8bcd17962dfc3098b3684d328bc505418593fe11cc13440c398ee2edc4ff8c8b187a2e8461584e9056227f445d8c7f192a280424d80c313c6273c0c241c98e6e26842c241a38a6a261c2ad8b391886068a004c0091415030e63b8c2b13fe30f45d084e9018622ec63f8c9509362b440e442b19856030a149cc77174222ec63f8c9509de03344f38bdd095e078c2f3412f9b3e364c6d18e0f1bfe300440a8b8b10e2165c1d484930d4e389c3448e1f1c42380c218893b0b0a1372004ca01025e1ddc00441619bfe383c347816084d307640ed868715f20d5a097c009025e28044378916825f281c0978a2e84b3380c170423f8d522e5c5c5887110ca165c70f8e2109ae10c449d84930b0a29c2097ca030012281c43788c1025e08fc262848b0b3a0714500423f940e08fc4128008847f27fc501823b0302002443789fd18be267a097c009140e209450089ff0012) (ReplayFast.packedGroup 6 0x2450287451ab220f46c785c51412370463f8c3d016e27fc61581b505ee13a4717897f007232e433a81a2825732dc4ff8c2b059213a40958a0311c621e44428be8825700e42258e2e8073281417b8e0f093e0a0c239815107f637fc2ee8d9f10821aa46ac8d4318ee32ec5408387134a20a45cb8e21171624e4217803918e2380c159861a816f01bc43c85931572203c2d5841a80df04ec517806f0036281405b89ff0cea0bdc4bf81a2816f28243bb8a0080df006c502813b140601bc05b81850666280205bc13b12fe006c0688135140601bc0048a05056e02dc6ff8d43174213bc63b80cd1176279c65c8cbb18fe27fc5db8c3d18562adc0b88745032e20bc6ac883d1502178c5218d4b0c5a217c2688e2f13fa280409589d50c822164490812f0392363205bc9ff04762814239815114120a0c24f8bb107f61b3c05e8749043a329a037c01b140a2e8463b88bb197231fc4ff8bb7187a30ac55b81710276280c09a8e2f13fa02dc437806f1402207c62f823e80df37046ff801b1a862e8463b88bb18fe27fc5db8c3d18562adc65c81711a9604d46ac84ef019a279c65d8a810c5a217c5cb8e0f171604ec0048a050e8a065c417883d0bc6290c26889fd1c5e04ac42c806f1c0600e205bcdc11bfe006c6a18ba109de31dc06688bb13ce32ec0048a050e8a065c4178d59107a2a042f18a431a9618b442f84d1125227fc5048d8f0bba0bdc6c98e0f016e04ac42c413582b604ec09a415b838a006c502813b10f2280c0ad881f18be08fc50041cb88e627fa0e2c01b02b6281450482f713fd068e50086f514021e04663415b8276056a0cbc0cd0b6d056e12c8a00827704ec0fa8a00827704ec068859f0446086c1098009001e29744fe801b140a0f6c5988a0107d22e2437a8781158e0f844ff81b50fe2282439d88c10c2a1f2a09dc15b0036281409d8a01039627fa0adca030036281400482b913fa034409d8cd5098a230425d84c11402056c2228c5f158a1e8c51984a303fa1fc44ff415b891616740e2413b803628145018a090369006e00d8a0a81f7167c66240f1849a069a05bcdff0f8a20645cb8b871716380c01cc8710d121e5a00dc01b03ea280200dca0b003619ec0e9897f0ed9009624f833701e1006e500801b0072056c06880090346074c00d89ff140203ec11d802511a20f4414e89ff02a20e841ce87ff0b2621bc23282e70a661a0c3d188eb034225844ab84a31366146c51d85d9013e07c40f781dd016e1a144b68a4117ee04ec1ae402593fe002406881a303a6006c07d815b07a20a7426184bd0476282424f87f91412127c4ff815107420e343ff853305e20c441ae89ff02a214cc329849f0d06207467d89eb03422ffc0e681cf004a32f420c845e82b718c400d40fb8d161bb40b6819700a9006e00d8a0a81e31fe40bd401b8036074c51740c39a9626946b08b97194a2a440ad401b9402030c00480d1003608540e989ff03460e841ce82e710de1e8c2518c5f13fa0f6c4ff823b01e219ec4bf876c81e327fc0a88b650a66187c329835d08060fec078841919c9030e50481a3042a27f400483db00360cbc2b089ff093e1fe419b817b01a2130c25e8a49053a074c11d815107420e34173853305e22ffc65382a706ba199c0e781cd083232f200dc1d3145e074c6e08a01176e27f4645829301862e842778c77019a22ec4f385b709b6160410a8d9f185627fc71781a30af637fc0048d5917d60ac407d8bcf10de167c2ce8cb9184a3534516831f10be1aac2688b970ff6165c1d484930d4e389c3ae8e0318be01bc11f8d41003503ee0048a01176e27f4645829301862e842778c77019a22ec4f385b709b616046ac8beb0562074c3ff8dc1042a068c6cf89ff1c5e15ec6ff8a091b1e0bdc2ee88471a8226945cb815b1b4603e465c80fa842b28040e9827f042903ee6ac80c3191630ac4ff8bb7001231dc5d08c2501f6006c6ca427f90d61dbc33588690cf2154210ac1a303a627fc5008a09042a1fdc4c388790c961a544a887d108ea0a14474421593fa27fc0d18a09042a002419b849f0ff205ec1eb80d103a608ec0a883a110f214cc068839d071a282424f89ff04760bc45c6835d18be0b9c30f421583a627fc0d187ff10f219fc1aa82e705c627fc50488e9050e280443b869483a7068c06884c514ba0fb450588c703a6164c4ff815108c608ec3ff80eb045e1c945a58b571412127c5fc80b915ce026c45f41d38346034452e83ed098a27fc23187ff141600240e88a0910de168c075823b02a227f450087a3094633e45b28085042a02945c441d193fe118c52e8027054d068e5058a01084203443b7867b0ce21024504867915b6317c4ff823b159a07443768aed04b6130c25e8c3d174230ac274815109de31dc06688bb13ce32e465d844112fe38bc4688d8d1bfe002432089d50ab634d460484e70346102c206892114f60abc14f8d590fb6367c3f881f116ca254440e85c5058a027c67d80eb0c3e322c1708c89065218f41bf871106460d7442381d3108226945a6827f09a21c4c6a08a2d18d204ba0e8c4210ede19c42048a090cf22b6c62f8c3d174230ac27489ff047605442778c77019a22ec4f38acd197232ec220867b12fe38bc6c68dff001231fc5db81710b0228046458c250b8a19044ea8c091a9a248414f89230816))) (q (ReplayFast.packedGroup 6 0x1a140ee859310de23040538b6503e203fc04f838b0fb2065433041a58322054411d847302e62d8450480d1025e21fc44088a716d906460b982b700c603941334021804201bc5008a03141627546798d03035904d60bb8a09093e280c50589d5112e33cc02789ab16ae2d0a010ca0b00de164c010813b140104be23981510506127c0974021803627fc0a8823b01de11cc0b98b6114120a0c24f83fb0042282424f8a0b1402275409a40219412127c00f80210c3a21b43744139965a1e4a086c06313b503be505813914021ddc0778a0500de04e40c28a010ab6275400d89ff140608ec0b984c50d0a077437c8a7b140a1c5c4ea89ff02a223442c9886f014e1e44086898503e228ec04f87d908ea25fc4a84139940a04e4566819101de1314504843d13fe112c00d8453097e092c0378139065e28045048151093e0ff41408591112e18ac0d3838f01360e241038b98833f2824197849f171a0bc41ae419180de04e42c889ff141203bc5028a07118e18cc53987ff025619fc6788449032206b45004191918e16440a8849f0036088c11d81730252329c3f88b651806146c44f809f14ae147c0dc8a4f0e7e1d044b5413981de281409c8a03098a01bc19c8a08827301bc50288c70ffe08bc5398a0913fe280c00d80ef140e280419c8a050ffe231c0b9823b02a2127c241844b087a114432b83fd050e0a040d0830f0a36276c3d2836300c624f425a83ce81df282c0d281b3034a03bc03781dd0a8d03be00d8a0700de067c0d281dd032228241e8849f13fe0544502800f02e61fe40ec8c5f119628044f089d510fe220422480ef09b233dc0788acd1402127c5038aeb00c616e4320813906ca1c820c8ca0900de067c00d89ff034a07742a38591140a231c319849f03ba003c11d81730ff2076410b88cb1402317c2ea89d50f2222042b78a7311ba1ffc07781910e2e176c1a289050e4217b431f859b0dd9067e0d28a0313fe317c5ab801b03b22824502806f038a0ce424f8a030ff2281c4f083d102e608ec0a884630cae335c5758027033e066403183a504ae16e41d38139040e347a0e2ca09034a280c00d81d913fe127c3fc8c5f02e60774502806f0ade29cc43f8881067206465038a050ffe231c50089d509062bac3be802706c6018c5f988cb0d7616e425a863f186224741a4893d081e265c0c841b383ba28044ea8684834b282c0d28a0503662b320dccb650c3e011463187d8836727fc03781a503661ddc50041b38036281c2c88a0903720f4416681b3112e28020dcc01b140a231c50485910ade18cc3ff867f089206e424f817708c60544503800f0476335c094823516ca06c409c82df113d06e60d68a008367127c0bb846302a2281c5b2865b12de067c0d3835d02720a3c51a41ad8dea1b4a0d2ca0b035a006c0378a0313fe05cc11d81a5140208c45028a07030a27542ad80e301ca26b434286f914f61c5c502818507a22754468859502a2006c43780a70f220e8c086898503e228ec04f85d90fb2143428d84751a6a06a43d983b5036206cc15641ad941627fc501823b1412006c03781a5140a0ce401341858b262f3a0b8c59317a5056e504849f01360de4197834c80df01bc505410189de31dc06689e7078a083c0c1404788e605440238893114605e432e40e198ee2edc0808c7f191632545008ba109de03344f389fd17ba12bc0f180e081db31dc5db810118fe32544fe8ba101da12a448f8005188e1eec070413f84761d8a076c10118fe2e8464a84a9123e1cdc076406f80de280207fc35d15f6281c279835d01fe28d2037c9fd140e0f6c00d806f03ea281c0078b31134d04ae46387ff09b218cc33f844880fb27f404280a5037101be00d8a0713fa27fc095815108e6280c0b9823b16c200cc12a89d500ca01bc00d8a0713fa27fc095815108e6280c0b9823b16c201942ca80df014e04ec504828307f60f6c09f802100fa2d5c374413f803627f44ff812b0b2a280c06f815108e605cc11d8b610276029c4ea813480df1d8c05383db03b607644ed8b19057609e4659806f07f504ee52d8b4a826b282414183fb0e2219041a3412b940a006c4ff8a0302e608ec4fe825513aa281c0958763045a07743ff8c5f0d0a220443f8a0916da112c0e8412b940a231c50189fd0b2a037c3ff8bcf0c6616645048b6d004d029e251849f17c21e8a037c4310c820bea01cc9fd04aa035c053401b941604ac00d8a0513fe0bdc0378039104a2822095c01b00de00e450081f5140a27fc239878b0a6a263432086bf167219ec65389d5131a1bc427386d8807300e40fa8a0081a3282414183ad059206b43ba4039826a04ac437803901a2131400d8a05103e317c11f8a00826b04ac437803901a2131400d8a0500de317c4ff823b14020544437810d12fe23042c9826914b619044ea8791081a19ec4a88921130a07c423b832d013e31f2097c6e907f504ae00d8a0514120a0c01c83ad093e03441ce808306a6006c50283ad093e0a0c06884c300120adc0e58bb1111a1ea41ae830d0616053c1fd813f017a08dc3a4821d194d00e6037859300722d2c408880f10de106a05bc775059100e6068806f0b26370400d8d43174213bc63b8197019a22ec4f3882f001228143a28d59107a31fc61e8a091b1e1714095801b1a862e842778c77032e033445d89e7105e) (q (ReplayFast.packedGroup 6 0x32e4007859f049e17941118d0f0cae20d452983631632009a014c51d00c5009e29d8bbf0bdd00966ff8e0f1716282424f88c70fea1a2470981610056214c430867d010201dc04d81c280472edc4fe8ba109de31dc06689e7078a04040c1873718dd008600b89ff14121884517823b1806027c24f815116ca1fc450288c7002e27f400d825502e61fe43fa80eb194e233c013835d03821d8c11a82810b3e16ec26084bb07fa0fec68787d90eea050c0968a53022d00764fe8017140a006c4ff823b0042127c4ff823b02a2006c4fe806504aa281400b807d0c4205cc07588cf177e0074500402194123404437851d18be1d8a00ec7f50fc217bc5af8ac30a75005e5058017003a280c3bb8a00803b00744ff80170036281c01087310046009415b819100521a1c1e8833d06ae023c09b81fa80531a1c4ed40259402164c09d402390b627f200ec01d002e108c501401d9416006c503801d00ba00842438023053a0c040268069017d008e0118a05030a005a011c01b00421cc401189fd0036281c00e805d0042281400b8487053a0f6c17e8053193a25d200eca0b003600740b989fe803b280400e8777002d008e50389fd0cb22e7200ec01b140e00740108731002e28144688487004627fc0a8823b1402009414e83d101b20cf4014801d0042006c3988a0707a20a744ff8a010476054400b8a0511a2121c071899113c20fc4000833b08be0a1c0d98c9715da200c28681b119f61e92014c029098612f402b868b1409015e02b800110ea1ff43d989db06ae1e8c5118523094609445b281f10ff2027c03587e506de0e141c08cc106360ad41ae40578aa23142014c23b036608aa012c017004605c450240238036281c00e80210e6227f432c8b9c803b281400b801b00ae00740b989fe803b005c4378dc1140a23446a0801b140e0084243857b1ab237fc5d084ef18ee065c65c84df003a36345ec87ff193a0d544fe83db134e2e0c032825500f2008c3988024804738bc08c802310ae0a440f4806f05fa171409189ff185636bc0a8823b1446280464580e10f6603b434a8d9f0051015e43780fa804b281c4fe8065090e22c401c86f3129d007600b886f140a234400d8a070042121c5ec87ff193a27f41ed89a700ca09540778b8300f20774530811913fe1d440118151110e01bc51140178042005c50482f713fd005e505801b002e008400e8057140e28244ff802503ea2802012c337093e1cc4007802480af00845048a07003a0cdc00b849f0036280c398899113fe009601287f900ad0076502801b140e005c02e801d0032008424388c70186167c31989ff049e1ffc0a8889f05ea19fc14e844905fa013409580a7035a2802095c017140e2814061824f05ea006c010848700ba0a7417e805312f207d450040c3940a006c503801700ba00842438a0301860a742b782fd009a01a405f40c393fa281c50287ff07b619fc00b801b1406008439888c700ba121c14e803905fa1af402981170b2a18cc02a40bf93fe0544053c23b02e606a2031c13f1405005e00b802114120bdc4ff40179416005c0fa8a00802f00845048a07002e0cdc00d8731093e27fc3fc80d906ad00a642380c2802f02fc50280171412127c0108a07053a00a404d89ff0ade1ffc0a8823b164a07bc03d870c8053281c010801b140a0a743988591093e121c4ff856f02a21fe4053835700c61e7c0958029025102fe50580bf1406008400d87311412281c19b849f13fe1fe41ab80d9940e121c03182cf08bd035e1a18a00817f005c5018a051412127c0108593118e02fc00f809b0ffe2c244ff8cf115ce054411d88be817f281c010801b002e2814318829d118e164c50187311412127c24387ff161215bc67889ff02a208ec0b987f9014e0d5c031844705fa00a409481a908e206ec44f877106263062053c27b0ca9005e00b80210036216c4fe4017802e282c053801b0042281c4fe87310cb22e72053c1f51401005e00b8a051416006c50389fd141200842cf88c707b618cc28889ff0ffe2c9433f8a0116ae11242b08ac903ea28143ff8a0713fa0194243800f02e6035c0ab82111105005e00d80211412282c4fe8a0304aa1cc45038065090e0f6c05380bf002e036469183a101ea046401289fe817f006c50180bf02e627fa05fc01b0042282450189fd1416281c1ed848700ca1cc405f82551632194c24f89ff02a2055c14080f5087e0fea08cc25500ca121c0ab89fe81df281c4fe806514061cc405f89fd140608cc11d89fe81af281c4fe806504aa2c6424f848713fe05cc08c40bf93fa035c06d8933017d029e4fe8a0304aa1cc405380170a5a03640c589db01dd029e4fe8a0304aa1cc405383ef146208b40c589db01dd029e50289fd140e0f6c0538a0304aa1cc4032849f017e08b458c818f017211d447940ef933227fa05fc9fd140e28141ed849f14620efc176829704f62d5c63983ff080a27fa053c9fd140609543988a0700ca127c1f683db014e288458c843d0171029e50380d714621df4113406f940e2c64558835c8043029c50180210eee2802010c021003603bc05f80a700de282c501859113fe0544504828302b6227c50080ff9406225c37a878311662dc2053ca0101de282c4ff8021140e0adc00d8151047611cc0b98b6107a202fc0d280a710de04ba053c06f13aa) (ReplayFast.packedGroup 6 0x8400b89fd01ba03440118b17101221fc4408a9880432804011859f0682008c00b89d51a02282437a8bc90036167c00e89ff008e0a0c24f847302a227f40fd81290042146c03687430051010604a802c80532824287834d0d46174a011c9fd0046007400d8a0304aa27fc11d81730052037457689db140207744fb81d904f2314406e815108e6282424f84f5075a1384041889f18e900a600d801713fa27fc501823b02e6095401488c110de122c3a581eb140100a600d801d002e28240108a2e804f1c442168429199100960a481d90f85008e00d8017003a008c4ff88250fee16f442580270b220092013c7f71096280c11d8a09093e16f4233804e804b11cc0a8889314120a0c24f84670d9e22e40fd80ff1401008e00e80170036008c01289ff004e00a43bb8a0080531fdc23981511412127c1d6862f1096224c40d819f15de06ec04f80f10a3d009e00d89ff003a00944fe80dd004628043bb80d0804b008c00e80171a02282401282f713fd009600e8017004634045048283093e1fd433f88c70b3e2fb431989fd00362a6423089ff02a2212c16483fb112600945048283093e025424e834d05d22a9a012c775064e0d8c020835918da0a8430e842f19ea133a011c01b13fa007400b89ff1406008c4378c5f0051008e5018173047611cc0a88a0905062be463d804f0fc6344c4ed80288043127c16487f91a5a0fd43ba8a31143100765058021140a005c01185ad002e2814011801d0fee246a00ec0230036281400b80210b7a00744ff8a090b220fb40bb846304961a840a88a090772127c50087830dea225c1c781a7013607bc03d820901120094197838907a61fa2012c76b1401008e00b8021104a007400d8a030e62281400b80210b7a282424f89ff0ff2008c2b4832f07420e3414c8b8d06ae01141b1847511fe19c42fc40238036281400b802113fe2824501801d118e16f43fb8a0102e608ec0a8849f0e62275431088e90252011413d867d07062d9404d89910a0207740f788cb12d50086505802114021ddc0114021940207d400d8017003a27f4011802113fe00940138a09065e0f542b08a050fee011423a857c808b05cc11d88cf01d62cec4744035893e03ac30c40278042008c00b8a050fee2c9433f887f153100960118a0510ba005a010ca0b002e008c01280210d8e07d450040218036007401289fd1402008c00b8d0113fe05dc34d82d305aa00840fa40259416282424f801d00360fb401189fd140a005c4ff815102ee118c5fc8983004e092c1ea8025083a282424f82471a5207b425c807f033e287c1f5402788c61a840bb8151044a16ec3fa88c70b3e0bd45008bed0ac21bd444f80f10afd009624084bf094e0972011ca0b004628bc00b4023940a008c5018017140200d400d89fd140a008c3a38c9d1441008e5058a09093e007400d8a030e6227f45028017004a008c504849f003627f45018255003a1cc4502801707da063426084bb0fea1a5c228843d05322d645188357006e017c5a8850f0172047458c8127013604941c8834d083e0a1c4f58578804b25f44ff8b7302a205cc11d87f911d203ac467828104f60d745188357013602140f7807b0bd1008e504801b13fa280c12a801d0e62005c4ff81730c4208b410c88e8803b282c00e8a2f002d00765058023002e20945058017004600742c88025140a009c02286fd0c21011650285490849009e00b89ff003605dc2a4897d0ad2003c50088cb0dea2c5c2fa8026803b282c00d8023004a280c0c68a05002e15a4504801d12fa27fc696823b140206644ea825b008a07744ed89e518be0d8c01340459406127c3fc823b1a5a054419f8b650b2a03943008895114211bc3a740278a762fc413840259402282c00e801b004a2d5c1978a0914162c5c01340259416008c5028017004a1fdc02285490e521092022c01d140a00945058045003627fc00b87f712fa251c0bc8b731406009c11d80eb119e0e340cf40459416009400b8a050fee008c00e801b008a15243948424808b1e744ff40259416008c00e8a05002e006c3a385910f061bd42a48777162e23e44ff8a0902a225344b78a0f0a1e12244be83d514160f3c32086e08047282c4fe801d003628040118777004d008e0118017140a1fdc07c8024804f280c06f89ff00c6077462840258036008c00b8a050fee25f44fe801d140627fc0a8879d047605cc4a88cfb037e06ec1c6819e8047008c4fe801b003a1d1c3bb8a00804700745008023098a07d2011c017003628244fe801d07aa28044ff81f513aa34b40bb862102a2127c4fe874701be09546658a4501d60d8c02f8b19004e33ca010c0df0765007650280170b7a282c00e80211402005c5018a050fea231c2cf8633164a22040ee8a6280430074501801713fe006c50287f5164a2204463859f0c66280450184490c42212c0a88a991a02282424f859f09aa19740788be516ca0114467889f012a2efc14085ef07fa339c4de401d93fa281400b801b13fe0074680886f18be00a200ec01b13fe05cc11d8151003a355c4fe8255140a231c00b87f51b821b8c6a08dff174213bc63b81971412363c24f867f0a9e18846cf85dd004207745008c8b13aa008c417883d0b8a2104354897d18be2f2443f8c2b025203ac46780e10a1e0f7c4d28b97004a380c1af836901da)))) (q (q (ReplayFast.packedGroup 6 0x2484615850b06e62f245e384df041621fc357897b07ca32ec3f588d50b8a21043548037140a282c3f5800303ba28044ea8a0917922edc5628c09003a0a24009807300e200e41b7883b06f6096c3c6877b15ca185c0cd802b109e20dc1c9403780be00ec2418443187a20ec53284e904b61e34638805716461b5401581751a9620cc17c864b1346014c5f7835f172e036c01b8e03010900ee5058a0113aa00741b9887f07ca000c0ee8bc7179219044bf8921158a281405c87890302118c03183db07e6017c01d821f041a112c532806b07b6018401b8c7300d20d72035cbef0c96346c24a403b941628143ff8a0113aa00741b9887f07ca1fac00181dd0a162a2c05c82890f120f6c463803b118a20ec050877504b61e345188ae506c6018450d87730c2e016408985d10e0a17f2034c14d071d017e2318a05118e0b44226877d17de299404b8c9b0a1a192c24a8545050e019c218871d18e629dc190835c806b282400e8a0100c60fb450587890302118c4ea805d07b6000c0ee8bc90ac200d202ec9fd140a02e400e40539b3e17744d2402794160074013859f0ebe28043d3866f0ce614ec58b40279412009c50183f3141628044ea84c507a2281446382cd003a000c0ee87ff12fe27fc05c8b9509ce06042858af113fa0b7444088a9114a037c1f288f50ef200ec02f825b0a860934029801d140a0a2402e8a3f0c2e0d843f6850d0c4d014e572811d06fa019c4ac80588077262c01c803a804f280c69089fe803b282c00e80210b1e281200eca050042000c501895d0fe6317c4bf85af19d1000e0018027003a1b945004027940a163c001c9ff1402009c50280210006280c034806b0c82282c4ea8053068e05ac4818b0c80d7200450480fc8007009c0108a050006281c501823b00d20604262899f141627f44ae806e8007009c0348a03098a08ec0c0899f00ca0e7c2ca8aed140a01ac51e807f140a009c010895d00d6280c034823b03022bb4262899f00ca16541cc83a313fa25fc2d78a3d0ffe0e7c12d846b0006280203fca0113fa28143ff8a0b004225744bf85af0a76301447586cb04b6190458689d5000630241a389b70a4a1682001c9fd140a282c29d8c0511d61b2c46380210c822c3435d8a370d7e128c4db89b10f62000c24c406b940601a4262806501c603944d64069940a009c01087ff1a19019650184c5067d009e129802680bb157430985d6800f231c50585930c661ffc144868b11ba2c2433f86ed0dde23ac1f2850b09f21de451d8a1702a61fb43b4877f0fb2146c3808007163d009e01389fe80b31ed45054027940a009c023ca0b1402275450387f50dd60a243258a8b136a0dcc43f88810a760f94313877918a61c0c5638aa10f1a1dec0cd8539075e09d4155403b941628044ea837310fe34244fe86eb07ea1dd45188363008e269c34e80a909f21c0c2fe4027812a118c5018181141628043758a05118e1ffc035897f13aa19043ef8a8b06e6282443f888107e60f9405c89fd176e009c4fe83db141627541b9888110fe0f943ef8a0907e62b143758a8b09462f24320897f08c6280c0c08a05118e019401c807f18e600ec1f9846314161bac1f68bf90282347451880be80773024490803b0c9620dc34e8bef0ac613e406d805900d2054c388844b0a8900ee24180650ab20bf433282d1089a051c4938c9b17de055414387331311009e0618c091242270c12d80cd1b8200ac32588370d3a158c1be84f90b2a16c457281530e9a12ec260844b018a151401d8026805737fc7078a090bba367c65c8ba109de30ac10586af066232ec6a08d8f187a13a402b86d5106626945cb8b8b141628044ea893119161ce400584df11aa171442084d11a9619044bf8a03140a05fc02e87dd06be0f8c701848f1c2600ac0a8823b01d61c1c3858a2304ca1a3a066ca03098a2eca061ca0914020f6c50586eb1792118c501818107da158401a40bf80b22baa05cca0b140227541b9888110fe0f943758a8b0f161a2c563869d0e0613e2035ca0b14021bac4df84eb00d616742f8409594022814047ca0b103e27543b786710a760dca042cdff1c1e2e2c34481611c260674289802b1782045458c85950fd901fe50184c5045101f6505886f13821e6a02ecd591ac2017203ac67107b901be4c385af08d901ae5008a05118e282c3ff828912ba1a344c0806b139a2744286868b0cf20c643f689fd05ae10cc3bc87270c2e0f6c03386b90d6a25a408d406b94161bac4df84eb0be101a62c98a110b61018e50589bf1a11017e4bf89c280bb32940f38ba11042329442b8c7080af2e8445d8573191e2f345e58b7f0c2627e2029c7ff0fe619fc1f2404f8fe619e45d6404d87ca1fca023c6b315d2269a022c1b101e900a64be825e80072814010800313261efc4ca809f050e2332011c9fd11c6263a010c0171415006e33089350051005e00b8021104a2804504849f0046008400e801b08ce01145048283093e164c4ff81fb008e1b3a022ca030b2227fc0a888b901fd008e0118021104a005a014c6db0cc1008e0108593003a005c00d8a09093e008c03a87bd00da306c55f8a0313fe11d40bc8b5703f6054444986a2804728040118a090042164c00e801b13fe06d409a40238042005c412801d14120b244ff4021804600843bb8a008043280400d89ff003a) (q (ReplayFast.packedGroup 6 0x23c50086eb13aa2f1c3ef8bc906ea27fc121804b0c8225fc1ed80c907e6060400b80330082331c12d854308960e3c0a6814702422b9201cc3db13aa2f242b089ff178e1ffc40e864112fe03241f6818117f218640eb812100b60eec02086c4806f28145008a0b09d6013a01ac04b13fa282c00bca010dd625fc4ea80170c1e2a2c1b980410e0621fc5ed86228067280408f81ab162900ae50089fd0c52035c525402788fe0a74519402593fa03244ba401b813a13dc24b8350802f28043c58ac6801708ec0c089550d610016505800300e6002c50382b9000a005c50083db158a156200bc00b140e006c00b8005141601cc0158a01162e220443f894512fe068a00dc01b140227fc501823b000a000c0058a070066282c01080170d2e01cc15c8ac5004e130425d8445089628cc15181fd13b600941ab402792fe282c039800b140e001400b8003140600cc34b864113aa001c02f803703ba317c00089210a0622041f288fd1202314c4644025828a07e200dca0113fe005c0018063050601cc2308a0b0dd627540058a07000a0f6c15c801b179224342b084010cd9006e001807300c6118450586eb0c82275400b800b140e00141ed82b912fe2b144908373178e028417280a4802f28045048017178a008200bca0b14122754375807c800f280c11d8181133d00164fe8a0b000e280400d80730016281c003848300060ae4557801713fe11a450089fd0b26282c44b865b0a1e27545e280350dea1e0c6888bc9167e1874351802501360014184828f04fa160c327806712be17ec45780270cc6181c209863912822d5201aca0100c627f42c989ff1416000c0058a07000e225c00b807302ee120c23482b914062be466b8151093e0fcc4ed85370ff229ac0d788a0803700844a180350b11005e5058a091402005c5048bc51401005e01089c11a11001e02b801713fa28043c5864114162754039800313fe11a40058a0703ea25fc11d8181000e1a3400d86d102a20fcc57c8cd713b60dfc0fc803918062d5439d809f0c0a15ac14d858a800f27fc0398a01141607d40c08057002e000c23489fd00420bdc075800680af005c0018a010c82282c4ea89ff00e6002c50381f512fe131452880e501c600dc49080b7002e000c03989ff08d224bc0a8849f05061dd420340179412005c500401b8d1625742d786ec800f1e4450589d506e621fc68489bb0f121bac0058a0713fe01f45048bc900c62f1c001828300e6060423085930c821e2c4bf8931158a001c020892102fe006c05287dd00ee020c290870d10fa0bd403887ed115e090424640418ce219e402c400b8016280c5058a01162e220443f86f514c50096039800313fe11a447b8a09075a34444a6865b00ad002e005807300820fcc03486970326000c4c6828308c2282c4ff8af907961dd401282c90996190c497841712422754500406980d2010424f8003050601cc23089ff15f206040a88cd701d6025c005807300820fcc001846115f2276c4fe859311ce282c500810700c600e2034c9fd104a282a020ca09141628044ea886f0082008437589c10ec901064008a00806b282424f800300e611840c689ff11ee07ec57c823b05920fd402089aa803b282c3528ad8801701cc03a800914160084053800313fe28044ea8641003a1a5c01a800b0bd624bc14187750995002e34b807300060afc005401d9402190450589d500ea029c0048021131a27f45bc85350b26239c3c58571072e041c14589250f9a01a404a807313fe007400182bf13fa2de4054878b141605a41b183570e7a021204ac3591416154433882a880eb01cc03a818113fd01d6001807308c227fc57c80a700ea1a5c3ba82c900c6280203ac9fd13fe0544001807308c203ac66b8af9014e127c1418095012e27f44ff898d0a6a0e5c001807308c208ec0a881a10a3601d204bc2c907f60fd43ba80bd00830af40204075941626fc03a8723012d029e50480a701722802053c0a7004102e65048a0b13823422053c80114010296141871104fa32c41fd40a1814a1c3204bca0b0dde17c204aca0b138221bc456875110162014377408593fa164c4048abf18362c0c349887f07cd01ce03980211402021440f890b1619021640f897f1a922dbc35d4073940234243848a0b13aa1bac3c9888110fe25fc1f2807280a7014c4fe407f93fa18141e040738dce0c72038c6070a4a1fb413186c880df096c46b406b836e282a02fc05f140501a613889fc80c3029c4ff405f806605ec617405d83fa07cc0a581f680af226430e4037974e00da029c52b060500ee15b8a03098a11a403283f7151100e607e89fe802f282c4378bc50f46270400b403785722c9a01ac0db143100ae0158a010dea2eec00182b908fe0afc3c086f507b60a7434b859f032627fc2348033129a2e9c4ed83570cea2a240a28c3b097613040fc864303fa28cc18389870bed00ae3728a00804f198c48984b68017002c00ec3f902b207640be400b946228641ab4003940a00740238a010016007400181dd1416275403e400b803a2804005808f1409002e001800b03ba33ba005c9ff006a282c00e80270f1206042318a0100c637fc32089d519162e842778739001601741ed8a0907e617746cf8a05118e37046c7800303ba35043ff86e5051202e44bf8a8b12622b142cc8cb9176e) (ReplayFast.packedGroup 6 0x1454395836080230044502401d80360024505802b10da2294453886f10fe22045018181107207640ed888b098a03545048a4d07a60ec406583ab104602745058a1304b6227453480b7069e08e400e8377174e117448c402b8036280c0048181141628044ea84c501aa27d43c9401b8036282a012ca0b0037006c50089d519e5006e004801b141621bc017401b9416002400d803704d622a4436802b10de21fc50489450762032c21c87811401006e01b826b114e22a4452801b001227f43c2803b141621bc43f8025141225144118a07130e042a01dc03704d6002450589fd0f0a229c45488a510fe1bf42b383c90a5617342fd40378a7a282a017ca09189a282a015ca0b0a7a00ac50586f5140100ae00d8a010f020b34503898d0056282c0b7816702da28044ea869c805700ac5058ac7078e275413784cd128a0982015c2cd140e0b045028a0b10ba0b3450382c1140a308c01789451402002450586f50f020e6c16a802b10de01c461b402b805e28040048a0b0dea275401589fd01520e6c1ca87650946298c1f682d305aa276c025803707da0b4c16a89db0096260c208817c806f260c0be841506cd00be5008a0b10fe0242015c2cd003600ac50388e710260edc28384cd140100ae2b88a008037006c50540298c1a03da00ec9fd0762236400e802e8037006c50040258f0a16cc547401b8012009450483b1003609240bb815108c6029c47881a6804b21bc048401d81a600f4124809d19bd006e436809114010026002800915962802004c009000a282c43c802100061d1c50089fd11c6006c01c80090e8e27f42c98005140215d450184c50476282c43c89d30042000c1608483178a2af43c78a0900ca00ec35884a304960e6412d8257062e00a402e82fe8037281c3eb82ef0a12007450483ad065e0dec33487b90d2900260028a0b10f2008401c80030012006c0028acb1401006e501897f19de317c23d803b0c6e00145018a0b13a600842628181047627f4015859311c6000403f819900de00da009ca0b066a023a008ca0103b60764504809d031a08f41e184fb0696276c32880c7092200fc4fe806714a6164c07b860d0bfd002e43c8a070022076403481db001621bc5048005047a02740ee80830082006c25181ef00b20814009401b802228044ea81dd0f31004e24183f3030e096c563401190de28240208005047a21ca005c04110de2824002809d047a02ac020886f141200144ff80750a1e01a402b818d10fe027411e8a0716ae002c4378a0913fe01d42878057140e120c0c6809d16ae07640ed81e100221df41a782950a4e02fc1de820303fe01ec04b870c801707c424b800b0026062405081ff00f628040608ac506dd002e5048005047a010404e81f1092e013c5f189ff00ea143c0c68a0700be0d7400d8251037a091c073820100162804030843b004a10dc4ea803d04420d5c32880bb012632ac05486f50e3d006e503800513fe01d41ae828f141208f4020809d03e2125c0278be30a1e015c241818d01820dc45008a4f0d2201141658273062a026c00d808f012a13043584045800a2804503818d141227fc02b823d008202740f88497018201d41ae804f17c60d8c04780050ca206344ff8cab0b6a281c241843d08a201143d640ab893e07ba050ca09000a013c11e8041013a07c424b8be313fe01d42878057031a0d7414780b901820dbc1b88a010162023c05080ab015a12b425584c104ae11e205cc9ff031a0944123843d0015017e00289ff00ae06340ff807b140203041b7829501720d8c02f40c193fe0f3404bc3d9176a025a05fca09013a281c287835d069a149c0868108817b2964504406990de00145ab80690ffe21445024069800a08f44378a0916ae1a0c24f8cff006633ec4ff8069117228e205dc25b0f0632aa05cc9d50aa21e6205bc9fd140e14d40c087ef119607745008a2b13aa0a3205ac017016a1e3c2518854816702cc505404f813a005c4ff823b1a5a127c02787f9126d02d650581dd0d0a02ce4ea8a00815f21e450540a794da2822052c0050006204c15c8b5d16bd028611e85f280bf194415e805e813f238c29285750c0500ae00289d313fa164c471807f006e149401540238046333a04dc16502c6006a04bc45d0f590256060813d02be2852048ca0b13aa33ca019c23d0065023e50589d505b102360428a03002e08f44ea814f10e607743428bc90f26214443f888100aa2812042c7810dea275433a808d0072005c042408d8dea1e0433a808d011e02746778004811f127c4ea86f50d3e08140a781ee811b093425940858eaa1c1c3cc4083815e0104059849f03dd0106020803880b302d402c407d93b62cbc1ab4077802e08f404e8697009e2832023ca030f02011a03ac043037e0182034c01700d101c600b8a09116e01a6587827b13b5018e00b81d91185017e4ed808c80b727fc0a58181093e335c02cc0bb03dd015e25d81d4809f0764608404b85aa0b4c4ed888b067a02445a4404791a6280a010c0390041010600b8a25140500e61298004806f15540024035802e1e24505403388ea1eaa00bc017141621bc4e087a31401005e3f380171412280450586eb0a2d005e1298a05008e28143ff8a01006a00dc50580171402282c3758037006a281402587df13aa2f245e383750072023a00bc9ff103a))) (q (q (ReplayFast.packedGroup 5 0x4e58781dd01661e4a007c00d001e2b34501400f80e6282400b8b0f1402029c0ee8bc8801b01cc007800d006a0924504809d140a0f0c024815105062224175849f03de2b3c0448b68801b0034504400f9412003c0e38072801f19ec40980e8801b02345004009801a002445380911401002600689ff001203e2006c9ff0017003c502800300c2282404a8013001a280401281510016011a009c00f140a1ffc592400f801e14bc500400f802200340078a00802333bc002400f809219d403a801102e611cc67b400d8032007c5028675004a2804053852f00221e04043800d0d0a2822006ca07001e14bc0538073049201241e1809d05ee023424f80f704da004c031808f179209dc02f829d005a303c01882c3003a0d6c0068014803f2b3400cc0650ffe2c940328061141200ac05780050132006400f850f10da1ffc1c18675004a281c50080a70a5e00443c0849f00c6021c5848a39005a11fc14e82f5050e024c05480a3054a1df4027830512ba19343d04065940a019401780af10da21440024065962e2802015c02b19de14bc500402b800a00ac0308a0900d2010c0028065140101a6231802b00c2282400280950056018433a806900da00140128a070b52282433a8a010022060434b88910efa01da036c97f013501a6002867513fa2b8c36f4065810a0d7424f8091050201a2015ca05000a00ac3f3405993fe09240a28b44804b009405b8005140a00ac3f340259402308c4ff88090a5e19d403a804700da282402c8065005e00943ac88db11ca0bcc2ed406d809e01b205bccef0a5e2802045c021173613fc5c9878e802b033c00a808a803b012400e409f8f16027a03ec01700f9016e00b805a8157029c05540b1847a258a027c04f00410236039808d141502b600b87f8814b02940394017802e00e201ac0350071002e0058a0a810b021450540118022282a055c1391415029e4ea8a0a814321bc505409b8346282a04bc36b141502566268a0a81271c3450540879076282a041c879141501fe33f8a0a80f70bbc50540758e36282a037cd07141501a66108a0a80cb24545054061979e282a02fca47141501665558a0a80972b6c50540458aa2282a020c87f141500fe1638a0a807b2204505403b8df2282a01bc6fb141500be4378a0a80571ddc500401d857605ec5a7401b80e619ec043401194061bd43c084d28013002400d8a03030203542628a01141627d44ea801111521e4a008c01b140600240c0883903b2076c4458a0b1402275426280d513ea284c12d801d18be2a2c43688a5114e21bc43f8881094628241d88a4d1046032c05b801105ea281c500832513ca) (ReplayFast.packedGroup 4 0x13fc3c78011000e01ac320803714520d1c1f288fd1191001e003859f0011001e0398005012e281c0018021084e282405784ff0f1e128c00881dd002a27f40528039140627fc003823b098212ec02e8018802b28042c98015000a000c01f8072802b001447180af002a022c3eb8a090a120dec002807b0fae022c05784ff00061e4c3c78097008a128c14286cc802b00145658a03002a007c11d89fe802b001427f80730c82281c00d848511c6164c011829f003a00540294023800a13fc00d8244803f0014565802309fe01cc00d874d048a001427f80730c82281c00d848511c6164c14f801d003e014a011c00503ba20aa00fc103020a1e7a00ec0050faa02bc264401b804200142c9801b1256238c47d86ff0a56019c3c5892d004601cc00e87d513f62a4a00ec005015e132200dc607013d00660138a06802b0444087400f940200040398777140608f400a8a050036003c05580e8802b00043bb8a0300e6029c4bf86850eda00ec01b867b0cf229ec4a889ff009611d405a80f314fd003e0508000801702741e180f6800327fc500800b0002280c04888a90011002e0008a030b3e002a006c08103dd00065048073093e00540078071013a02b4124807d000200343ff807f00a9005600a800d00e6054401987ff0d050056501859f0011)) (q (ReplayFast.packedGroup 3 0x4400b801313fd00060018011002e00bc504809d000221b411e89ff0302001424f805b15c62a14004815100de010c006835c800b004450089fd0f160014017803d00822824000804d009d001600189fd005e282400089ff00ae060404e80af000e21b411e8a050786001402c80490162345c599832b001600a4099813100a2164c581802d017a143c503849703ca01e43f1836d0572116c0ae85b48023001c5014009800608f404e869704f601f2003c59f00110016001802f17f621b401787528007000c501859f0011000e00a89fd000e01cc00181df000a020c01084ff14122e6c3c74007940225fc0108005015e) (ReplayFast.packedGroup 0 0x78005000600040088a01014e27fc57180f30169001600180011412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088408000000000090002000000000040020008000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088408000000000090002000000000040020008000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088408000000000090002000000000040020008000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 87, 101, 114, 157, 172, 175, 219, 226, 231, 235, 250] 0x400088408000000000090002000000000040020008000000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
