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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa6501825504650f9e1198a0287cb1ecc40f43e3918e167c2e942bb85760ad40d943df87fa10140558421036d0e561628394878f074c37786290c450ef631e86bc875f074c31486650c450eae1bc8375036d0e2632c8388874f00244c589cf13e50e8e50589b513960e864d58a0a8737214c42681bc873323644708a16872b0afc0d943898c7a188a1b5c6c7155e1b0208fc11f024206da1afc845140d0d6e19c833703650d06184830f036d0cfe74a8ea48497092c682432d8496340a195c24b1a010c561258cfe85f3092c67e420d841a306217bc20d182d0bce1068c1485d7083460942e9841a304210bc21718150b9e10b8c0885bb085c60342db842e301216cc2171805086e10d8bec85af086c5f542c784362fa2159c21b17cd0ac610d8be4855f002c5ee42ad84862e1a155c24317090aa61218b82854f090c5c042a5825e2d92112c22516a90a8e1128b52844f089c5a34247844e2d1210ccb37048e086459442a1848e2c92149c9fb0fb50a364fd853a80a327d40284285915a2b54458427593a61f5c48c427387b6044a137c6c7152e1b12136c5ad0ead09ae19e81b284cf18dc3624265940e11fc131c29d05f5098608b89fc84bb345c68c824d8fb20a7c503424b99f2000467d41199402096c320871a806327f40898031023106760ce86a6848b2814176804905e908e64be892284472d745af809f8ac6027c50442218aee280210dcbe103a62f8a10bcbff0c863002109cbef14a62fc2108cc1b183a1982106cc0d03c2303a070c5a101c2280a080cbcd1796292c5d040fb976a03ec5db400b80162f1c5da8bb70262002c10e8243178e04045bb8b871732002c121812f178e04045e48bad175e2e845ca8b8504962dd2098cb8b148e2e32080cbb7176a2db45208b6e801709340808243171208745bd823916d608945ad81310422084c10b821b041a002c7518ea115d5002e0058af8841b0834583421b84422c4210bc21b163d084e10b8b2e8423084459f413184462d32080c243043a04bc1128227173a2e7c5c58b8d170e2ddc5bc8b6d16de2d9c5aa8b47020208641098b2716522c8c58b81311629040659b8b3116660404122424d848608740978bb117662e841248b99170e2de4125cb6516ba28ec5af424997422e2c5218b8c848f091c58981c11629091e1098b16848b17a44fe424396fa07545bf421d825e08e45b4412f8486091410e821904262ce459d8b33164e2ca45918b17025e2c52122c2271691090e1128b56847308e41138223169508e61128b58844f2d040018b42844b2d3c0e68b508447084410e8b3c8423085c1088b2c842f086c10b8b1c8437088410d8b0e844308841118ea11d3e2ba2111c00b15ed08861068b04843b084410c8b2a8423085c1088b1a842f086c10b8b0c8437086c10e8e9f1d3a2b9a10ec00b15e9086e1068b02843308441098b188423085c1088b0a842f085c10c8e9d1d362b9210cc00b15e5085e1068b00842708445848213042e3a6474b8ae0842f002c5774213841a2bf2108c21104263a6c74c8ae28427002c578421195fe08364fc8afa801727d4576400980122a2c00541fb80122a2400541eb80122a1c00541e980122a1400541e5801229fc00540078012298c0054005800a289c00341e1800a289400341d5800a288c0034003800a288400340018002287c00141d38002287400141cd8002286c00141c18002286400141bd93f627dc50941b793f227d450841b593ee27ec50741b393ea27e450641b193ce002a0d7c9e5001506b64f1800a8353266c00541a7932a002a0d2c7f1000d068e3f7800683431fb4003419f8fd6001a0cdc7e9000d06663f38006831f1f9400341898fc6001a0c2c7a90005060e3d2800282fb1e8c001417b8f3e000a0bcc655000d05de329800682eb194400341718c9e001a0b6c64d000d05ae325800682d3191c00341678c8a001a0b2c61f0005058e2c4800682c3161c003415f8b0a001a0aec583000d056e2c0800682ab15fc003414b8afa001a0a3c57b000d05162bc8006827f1544001413d8a9a001a09dc543000d04e62a08006826b1414001413189fe000a097c4fd000504b600384fb0009049600384f90009044600384f50009043600384f30009041e00384f10009041600184ef0001040e00184ed000103fe00184eb000103f600184e9000103de00184e7000103b600184e5000103ae2688008818b133c00440c18962002205fc48d001102f61f3800881770f9400440b9855e001205bc2ad000902d61528004816709bc00040b182da0012057c16b000902b60b480048157059c002409382ca0012046c163000902260b08004810f057c002408582b60012041c0c10009020605f800480ff02f4002407b8176001203cc0b9000901de05b800480eb02d4002407381660012038c0b1000901be057800480db0224000406b81060002034c0810001013e03f8000809701e4002404980ea0012021c071000900f60378004806301ac002402f80d20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf740b28a0707a2231c2c984ac84571f240de416594021e2c502823307aa13ac463856b12ca132a075c039140a25940148043004e009401a803b09c228044fe811d0f1e03ac01c8a0503820f6c1ea83e1140e231c3fa84ab1042213c1cd8165140609b40a58569028e05142e8876b0eee1dd4115849703ba1c8431d81b510fe268a136ca030382009c0148035007600e45028037140e231c3fa8821109e12ac500800d09fa09b43b587770eea125c11581dd0e3e1ce450b899308e109b650384d5140a280427b848f04da18ec0da817b130e115224bc9cd092d13f62ab843e89ef057c0ae85d082cb231c0b2425f8456280a0c1c9fd09ee047412f8a030ec21bd40c14471940a1fd44f9847089f7182436f879c89f32474565892088e311c441044f58b2613d227bc9fd04aa047227ac3dd07a2231c25644ef9c9e07a47284233918e08ca276c14502b6180a274cdaf06f636c2272ce1f1c4224e449d81bc89c71e2c3c782608443088450044e18056042c024802509c200e45028965007228143fa8987082d1386503830308220bfc4c8824d141611a6500864113aa2462110c64108d102a6054822113f912fe6c58d9a896b197c4c387f7129512a66f481e51bd512764c3895287c739bc254411793fa095408b43658fa6247a0b3c17502ce247a119c7f50919060e501859f0ea505962cf87f5115d04fe503848305fd042e01b8039009200ec015802500060704271823307ba05945058a0509c2088408583dd07c6281424e813f0ec21e142c8865b030613143a8413f940e280c2628593116221fc1b2813f036a139418084e9090a12d43c58a00896b18f432c83e3140a13b42fe86c509be056c304860b0da206f425a896f097d138621684ef096d12fe0b884be896b13dc270891e83d707ac73c44a983d639da1a8c35114110f7647983dd140d059601c8a0512ca059222ec5930ba90f1e32c863d078d05c64e789cb142d05962718029004e05943c287970459059601b81650cbe138c110810b046600e4502803b09da1a8425a87ff1299059611984e3006e00d401c8049007600a40158025004e000c0e08a0b02ca05c43c284fa82e3088408584ed095211740b8848e82cb088408583e309ea281c0b28365060213a4242859309f2247c27081bd02b613ca27dc797045913ce27985fc89f3190450044a9895213b413644e1940a06840d1881c84db1aac35886a083071d8432d878509c209b443f84b082cb08841f18a0509ee06f40ad815d0aae13e4116879709da11740b281b502f6060c40f416582ca123a116ca03045a298411444f98ec216442ea44f7940a06240c7881c89eb13ac3c58a0087c716fc2e483e309e72a4c2ff44f193aa18e448c44ed8b7a171c2fe44cb940a0e6c3fb882082db1a840b6869e87c716fc2e485fc8467138c01c8a0509e200d401d8039140a138c2768a0b0052009c0e084cb14160f8c11944f1885a12dc277c3d1140d1276259849d140513b6271810b044200e45028035007600a401383e3118e280c2338777045a1e5c2758a0707a212da275c8f30a6a12a2274ca0708fe0c02257c4af1401139e2c6855482eb05dc0ba869c89cb281c241830089c728fc4fe44e18b3e22c21a8c34f14d20d4226fc6cb0c4a1a9a26ec6cd0d89136e36686d1142d136670f84251c41128673184a11cc9135e4248a97108d1356502881f159e20720f5ce7303d639d2268c6bf0d061af2267c641123113363c584ae895312a44fe44cb8382009401a803b007228141f18a030092000c015800f098a12cc50388c70b2623b423388af116217643fd88810c0a06d41b2830108fe120c242863d0f2e196436286cb0d1606f41c489a1097f24640cd892082cf059c0b4869c896f231c2c988ed095912d64fe86af0d5a12a2119ca0304421314463859311da119c45788b10eee1fec4408233140206d40ee878b0c76275438c442d92ca197c21644b3898a231c3fa848c893b27f429a849c89631bfc37e81b4895f27543208718895b1ffc45744ab940a21444b58820895317dc55185f8893b27f43c285910bed06b6500848f0e3206b424bc9d1142d124e37d86f9036906c65028821036220bc41886850d161b02229c4c514061d84214c65b0851105e32f8952882b00e450288c71402010c01d8025004e1fd424681170f1e0954229841710421054342868b04dd114e2478039140a1fd401a88c7006e00ec2e8815f12ca2814410845308b9123e500872315821c6a246c59311ce22ba245c6bd15661afa23bca01140e099418182ff049a26444ea891888e3213c4288a1688d328044ea898d0e321bec37c81b50fa62462233c5d31546174222ec69f15661a7222dc40114d2100a22aca0710822b3c41f43e38ec20f8a229c171073510de1168a02845308a450141b1941618d45028821109e21441cd84370ed61dd42dc8a17139a1ce44d681b10b1510fe44086fb0b32155221dc87911be22d221bc69f0d521a72216c9870fee252a20bc6870d1e09ba20ac415082d10a637a87548837280437a89d50e3110564178414882f28040e0800f115e22d42cc887f036a1be432c8622882b28040e0800f082a1af441888af116a166443f81b50df2188a20ac65915661afc41888af116a1664209c87f03691046503830314da0bfa203ca0713220bfa181c303140d)) (q (ReplayFast.packedGroup 6 0x98451f811c825f0ddc1b98a1481f735b41908d6e81f322bc56c88aa8017084c2b0820d042e08945fe821b05560a94005812f043a090c5ee8bcb17be2e2c12480f9171a2f342da8b5e81f32d945bc80fb171a2e2c5e68bcb16da2dbc07c85df13f903ee5c38b75170a2e6c5d680fb17850a961528b95055e04045d442ab855e04041558bad178a002c5ef45618422309a109cc3b1872158461482128ac308945fc82e705ee0b5e1088c24844b0b5c2b082a9178a08941558bae8ac32f6c1548bbf176a2edc5ec8bcd149a2f2a154c22517562ea4124822784322e42112c219054a2e5a10cc2a90ac2158c11282270aba08622b1c22316c515862a08b728abb15744fe8b330a6e2cc22aecb3100ce2cca2abcceb000e33b22a9cd25000a349a2a8cd33102634d22a7c54f13fa377c1f08ddc8a9f37741ee8dde8a9b38ec0858e3c88ef11dc505454b9d0a07ec74342ad9d1a002474742ab854a2e6c1568541043a2dda152c2ab0a96088c152454b8a822dd22a4c09b118228222a3c3ed07bd082e650820b1945151650584930a8701244d1454196da02a45b7453f97962f3430a86130379106e50086410f02106a29dc095011514e66668241199d148628585d28a3f282c4d589ad10fe124a28dc1d5036d140650288c7140a145c3fd881e89ef0a5416582708943282c43784a081cf009c07344f580020af413c8270876f24e44914185876e0eb40c285d689db163c285850689c721dc2ad855489c316342c781b486531b040b4813d037905a635e81690d810c8e1948323036d137e3c5863b0d79135e50589a315b626aa135c33b04d513465038341036e016c20844cb9416274c4d144b5940e0f6c259c06105f512b64fe85fb080e12ae30381bc88eb281417a8245080a0ff405c8474894326f44d64475815606da234c807101a06d2229c421084606da068c0cf01a206ca216ca0706020c1451983dd13f9105642f88650379104e504888d158e223a203c9fd0bf6051c2fb439b86820bba17fc88b14110a7e70f892f1c4109b644d889d037906c61a08302830707cc51b81f6821711d44b38a0481d7236c4728a1680cf019c29c8a068093220420940399406198c37e874e805700ac50540358ff606d2015c039140a012401580250216060c01a8037004a042c0758039140a012401584b3140e111417f4183885a281c17f89650cbe26244a7417d940219044ea8918807721fc3fd88ac806f280c3b08182806b00e45028965004e0094021810b006e03ac08d8a0109c6101c08b80a90072281401d80190382003414f8453118e11a43fa8821006a05f4472882f1062134431a863b073613f40da887f050a16f40d8417d806a03ac4fe8027004a010c085811b1402138c14f84530072281423487f5118e101c054803b038222d413688af02fa16f40da863b0829125e2cc8881115911de7318e650942270c50441ad8e6a1cbc50b40358382009401580490072042c0138043023602a450084e3053e11a424b803b006a28144638a070fea20844178416806b00d401b80eb004e0094021810b0236280427180a90072012401d80030056070422981ad092e11da0d6ca05118e281c3fa88b504da06b42564469804a042c5008049005611da14fc025021600e45028049005612d4503830308220bfc14f898908d111de3208476892f0884214c47f0a01101e50187610851042e01c8a0512ca042a1cbc6c515261b0a119ca030f061bd43a941ad940218ec32c8a07140a137c0a2839b037a20940c484d68307280c32d85910f0a1d42085c10b007228140c1810b01d600e450283970465060e27a8a0682cb127c1a5410b93fa042c1ed8a068217070401d8039006e03ac50284b502161b2c0b28183140a131446388e90fea22d413684ac8307280c3b08406821700e450281c1004e009401d8043006a03ac0858183096a27f408e8a010f1e114c46388e90fea12ac41088b504da213c1cd817d036a124c32c863b04de1b340a28775035a125c54e8720880f196c350414589ee123c0a281470ba1060e0c18a0081d703ac50541858abe2822075c02501d600ac02484070822261c012802b009203ac2038411004e010c270811b0a6a28043c581850d9618d432f86c8830b009c012804309c203ac08d802b0092101c2088535007228144b28a010f1600d4463803b030a132c2de88e70fea13b428d44cb806a009c012802b0076012401c80eb0086138408d8407082228144b288c7099618142c985d88a370e6c410440781d6012401580250a362634203451b8382009c012804309c203ac08d8471140219044ea878b0092000c015800f12322484126819b060608843e9856b036a124c0de86250711144e17f8a068a0b315463545038c12182c0b84501853a0c1a27fc5e30bd61762275c7b3111d061650288c70309046e08d89fc81d703ac50544d591222822256c17d0369061650287f50b2620842ea8605073505f6502817d030a207a075c4e1006e00e450280430076009401381c1140203ac27f83dd12ca05942568a0512ca1e2c1ee853504660f441ea84eb118e15c426a81b502f6261c22a44ad940e0f444638593095913fe50086350d9627f40c1811d07b61e3c503865f04dd11c6500878b0ae21bec257426d8b32220445941658d96196431286a281d700e4502803b01d6) (ReplayFast.packedGroup 6 0x8446184033801e00340e08061057600ca003c76b000e13ea0e8c6d903a2075a0e6c1cd0ad213f2277c9e10fc1131e4f589c880a7131c02942198432191a123c2191776091c2a08bd285630864158853b177911de27784768c6713bc319462d8c5a18ca347ce1b1c591a2e70e8e2a8d13386c71546879bfa3832342cdfd1c151a0e6e6832c8d0336b46df467b9b5636fa33bcdad1b7919ce6d58dbc8cdf362c6ce466b9ad235f232bcd6b1af919566b58d7e8ca70bcc6a9424b9992092a328cccb0495193e64f8cb48c9b31cc643464b98ea3222005c00b18c519260058c608c8f2eec15842198c8e08645c94647971e2e9a156ce7d05590bde73d82ac85cf39f474042d79cf63a02066c0cd18950a860668c48801703340058c4c844b0a8461940cd8c8e0b5c17b82e7019a08945fd4647854230da322c2a118690ab673f82ac83d739c40f544779cc211da319ce5f08ed16b672e85ac8c5f396c2d644ef9c7213ba316ce3709dd148671a85208a9f38cc29043e19c620f82196cddb06590cae6ec832a8953375c254854f1bc512a62548dee8afb356c2a9c25d1a890bce68a82f285d7344c17542dd9a220b722a8cd0d05b5097617c85510aa6342c12e8d1a8aa7154c69445518aa234da125ccdb04950ace66c82b2854f335c153455799a60a8a17cc62905f2155c668857d19c1155e2ab8cee8c5332ec313cca50c47323c2aecc790a9b31a42a5cc5305d330fc16cc21118590ac65e882468423150410882e905b22fcc5e782b08423084460f4541977214ee5c78ba284472c8c111433f9642088a156c33f055a152c74542ad855a3a4a19fc33f0a76152c744453b855a3a42277c4ef1c9a153472144ef89de395a290c5211c961534720452189de39521f0c3e11c92153471f43e189de394a196c32d0a9e379a196c4a91be50cae195854f1bc90cae2548df0862b0c542a78de0862b12a46f642f385e60c5412e8d22862b154c69842f38aa234fa175c2eb05e6097469042f38aa634ba175c5511a790b7616e82eb04ba347a175c5531a590b762a88d3a85b70b6c16e825d1a390b762a98d2a85b7154469c424b84960b6c2be8ce885b7155c67b42b3865a0acc2be8ce68567155c67a42a786560a9c2be8ce4854f155c67942a3862a0a8c2be8ce28547155c67842a185420bcc0668bf705b90a861088c22848f091c17582db05662fd2123c2111841088e153854104460a8c12382a10ab90f761ee83e113f913b61558469036a14b42764241847a090429043b78f9a0eda27bc001100a1f4c3d5408b839a024404544e7800213da271c1cd09c505660e084ec8283074c0c38159028110fe0e684e68537073421f423985320a5414d8239140d0e260e9838886db0db4537836e8993035c0e680a70666076c29d44658baa2a6c2ed422f915a2aa445a41fb9406097c52d822e82df0ecc0fd8465097213220a6c1e10846055c0dd814d02dd18863a88a0281870754061461f8e42280230ec71b1401186e003879c86970d2c504461980021eaa0f4c1e91339185e41f8a068c2707ec26446118ea6280a307c74f1405162e0ea858a8c03223c50443a791ca0e9a138c00104e117fe4138a048bfb209450245fb9092281a2fcc841140d17de4218a068be7074c0a04349869228221a6c34d14110d3e1a78a0886a70d4c50443eb83ca0faa2f8c1cd01150bb61768a048bdb070401945eb83c205ba248c1e9092101f6001807c8bd3074c3114269800e09a217ec2fd140d0bd617a8a0485df0bbc50245e7903a28122f1c81f140917860fd89ee8bbf208c5024305860a281a2e8c2fb140d173e4d38a0a8b9b26ac5054009801227ca2e5c9a3141517263aa8a028b8f26b450545c5934a282a08ac11513f9044e08989fc8b8708bc50142318462280a2d4c5fd13f915560e685548a3b18044fe44d38bee27f2163c75114050aa63a68a02844f0024269404d809a281428e40cd858e03345ea810117962f345eb860d13fa2edc5dd8ba5044e2e2c0708b8c82632e2c2d88b8c819b16a41548bb7176a04c41548bb50b5203341138ba7171e0a9c2a082230546091c2ae82a1164228b4591413197422e940988226819b2e2c0668b8c8b7f333c3b28ccc8b7b280c3a78ab90ea500e65018761007116ee16582d10365037650589d50dea135a06cc0dd01b206ca2dccc4f0da631422dac32f07560d521b5c3f50365099e365826682d30dac0b486cf037916ce4bf894f15a6251a2aec55d16690aa61548bbe88ef11dc73445ad88ee399a2d4c2a91781088e1118b608a8315045b845a5904228122d0c1f514aa07e22c6ce451302391a2c4c14f016207da2c3cd6d062235ba2c2cca10e5a328a2c1cdaf113236c22c0cca10e66328a2bfc8c7007622b440081b483af1b740eb81bd000a06da2beccdf04b633722bdcd6d10aa35ba2bcc71914010bc61788a048aef000419884f68aeb16b43a64485890a263c503456d940a0bd451582f08acf0a0c1a5456594120eac2b1ca09065e0eb41a94561937626d450b4507940e0adc1eb84d0899b261c2348946877b0a0c24f83fc8603200c157c50f103d0aae332866d0369096e3c48a0304b628043c989fc854b190435e424992fe0ef2121c301140d087633e867f0369086e0e08506842f19e433881b484271334500420d90e221b40da411d93fa))) (q (q (ReplayFast.packedGroup 6 0xd323ddc923155e2472242c5130606121412689188f7322c4142842c8f6f000c1c081b68737281415c839a89d7282445f84ea883702a420d47b5829207c23d8c0030379135650487b7137a13523d6ca05050611d20a1c1430be6021c0f947ab8b3e1ea646388ac8d6f1fec35b431d863a28523d3c7ff0e591e964b2895284ef280c12d87690c2109d64c6827484c3191c45f834a822728241a78353012a09dc0d9407184c201c408947a39aae281c6ba8d770af6350c2ab47a193aa172a3cfc32f01aa0f4439f44ab8c0a12aa3ceca0505061184176479b9416275428f4799918e22ba049c1f1012607d213eca0504fa0bd23cbc33105321aba3cac46107791dbe13f83fa8eb3282c4ea89a28ca7282432983488d07282404e876f093e194e53d834a8c8b07840de458d8eb21a0a18acdf50eb20c521f0c58d07c112a63ac84a8867f0cfc32245518e06154216ec70305b90bae38182ea844b1c0c3294223867e0892030c223067e0182066c33f01990a8e19f870304460a8a12ec223067e1c0c12e4211867e088c10842d9867e088c16c42db84460cfc38182db1b0913ee111833f09f50ba6111833f05d232f20ebc33f0446075a158c33f04460ac2080c33f04460402326c00b0c99192e005864a8c5b163431644778b1a11da319c58d0c6514862c685208a9f16342a746879bea1a1a342cdf50d090cae3ac832a865b1d646e7832c8b3737d46fc45979bea37ea144c5970b3606d2143c287051228223c9c5a7110222aa3c7c187031606ca33cca0905060eb4197834a8c2f163c33c86168f13064c0ca81b2895b27f4088852509591e1e1ee88e711c6281c14e83668eff1e1433a87568ee721d443b81b48ee332841048ca287070df41c18a1485870af416181b28edf282404e849f06911da637a8a008ecf280c11e81fa8ecb28044ea86410c3d1d365e6860d179508665048d8f09d20862119ca030dea280c1198783156a1d323b1c223067e075c2dc85048ebf23042ce88ac8ebb0c2c1868a148eb70d041488304868f0a1c1a3809f05fd1d5645f88ac8ea735645038d791af61c162c38d610dc335046a546499aea35dc2c38d410aad0a860f5862f07c61d520d4c9650dc1069e0d381a91241070e1ee88e70ba1002e19f8649054230f40e1875300150a86150800a8387070c614433f97de054c5f842238446146419f47038e061c1450447599ba60f146e847559d060ab23a9c225019915562d385710aa91d460c0874f88fe115a3a5c5ab0a56143a02cc059005617b23a3c9d5135d1d0e3d687c90c31066e0cd89208e7f0ec41d243af836a18fc1d7473b9532175239bc6090c16285a39aca0712fa27543e68923034617ea293c9fd037a149c25645a993fa18142b585a880af00ac02b85ec8e67120422b443f8ae210fa396c965082d1cae501818d04aa08b2365c27b0d95067e2d2819f0bc51b2e14b8270878b1b2c46b83c514091b2e4698a088d8f01042f6419b8336246231ac6cb0c6a1b1a137c6cb0c6a09ba394c9d51cd91bce37985fe862f0c5c0db47278d9606f2392c6cd0d811c8e7138e2909b2383c70947218f5e186231bcca10e6e328a24cc5b918b1091e23784990c2508666c98da31b69040610c8101048d0d466ba8d4b1ac10266504809906f20d420e1cc4f038631421c3cdaf070e36c20bbc637124205dc362471f85ae0bda09cc2a50c8204e238ecc7718fd1c6e0a581bc8c4b0aac312471999421cec651426d9b5e09b46d8471782a2100a388c7b30c311c36129825908391c2e16782c903651c1e0ec81db03651c1668382891a111c0e68382871a11107620f841c8c4b18942f447018c8225fc152813982721b12379ca910bf91bc629a89fc8db3280439386d88ddf17a40da46ed93fa095408946e99b4e36e2372ca0304aa063411446e392b2258c50b46e18556252236fc97f0549107620e8a148dbb1ca40de46db84ae2852350c9650cbe25fc4a545158cb219740da417992ca169456185de827b14542d2813d0d4105ae0bc816b0c3d1b563b086d4830b0ed430281848db318e430f46d78152029c26946d58cb61d5a364ca0905020dd41a946bf83260654135461185522ad430846038ad6181430146178a1a086a2fbc3d501960e92194c9790da21b020c7c6170bee063c194450f8a1e086a35dc3f107de06ca35cc55f0c0a175a35bc7b50c311ad633487568d6707140e483aa86d70fcc1b546b182a211cc14183bd15020fea357c27704e11ab614c82708d571e0c50046a984f609c20ddc1bb037e06da352c09d06951a8e06f83d507491a7e50589bd0b891a7601f81910bd91a5e16982d503651a5640888aa8c8f191c46183c51411191e4648a04850f0a1c3e08a048c5336e46dd84e91b4636346c946279c023852311ce011c210c566fb8dd5062915f66d98dc28ad336446d0455d9ae2361212ec25d1ab9155e6a38d5c8aa7351c6b145518aae15422a6cca71979152e6538cc284230844648454198f6324229dcc7b192d01860308c4689fb30bc62344fb80c2310217ccc2f18810b6e151857d1ae50a8e12e85531abd097612e82a305b60be4687425d84ba3522151c4fb054618a466a44fb85d2189c65f42e985b2188c65442d98422157464942118422153463e42118422152c636421183ae0ba462b41d780c20b6462140618562) (ReplayFast.packedGroup 6 0x1a1c6388c830c9e092c614849918de31fc64d87e9198a0acc17587630a7636043948647116e238c47588e71b3e281c6ac80b709421ada05bcdff05ca0eb40c28311061e161c6a18a091b1a19ac2cd89b9136612fc6b28d791b12365c6d38681016e1f243d7873c816f383c0988c650e9a2e8461487631c5e113c225825f0eee32e40ba85110fbe06f42728cab03c2330405b82a71b72352c16e8d610d1235d46c38d931b4636d419587c51c2e389c31981eb0e3e0f8c31785211c46384c70182f30ad215742ab85510a9a322c2a041758baa12ac39b863902ea25d40d34501829e0fea0f4c3dd07a216a450387350fa625f42788526834f069c0f441678b26281428085170e861f6c0bd84ab02ce250c0b6488787da38ba441c0690dea280c0ee8ac11c5e112c226844f01be21a4351872b045a1ddc11e864704b621f443d46b78d6e28240bd83ad0a0121ee32f8e2f0c8225fc09c82670d8a254c348814507da20c23ebc59d102201a437a8a0303ba280c12080df0fae27f2432c78b054920de3818836848307045018e2f08961134227825f0fae27f4351836b0c8e1f2c04f82408fcf157c30285d883f307dc51e81f88f0f21bc43141cb9406037c39541c7838e072c1d544a790f2238c4554159855605621fccca1040a328a035c3dd0fcd01a643e886513fa1f5c43e887b0b5e1be402488ad0c8e21944fe881b1156124c00086f5140607743758ac10df638bc22684430fb215fc5048a0500d619044bf8919049a070c1fa849f005a01a40d9411387ba238c1d5836c80d301a42b3406b9412281c1ee83f90fce0a7428f802d085a128c0d98113007a0c2c186806b00d20ddc1d587870126129c421487d901e2044249487b8dea280c717844f03ba112c12f886513fa164c56086fb0df21f5c3ec8049141222b42bf881b140e21ec4af897f082d21ee50286471c5e113421c83ed093e0a0c2b382f50c8225fc04d81ed0682248421883fa90cb1bd45018ac10df238bc225844d0886113c43d881103821bd450181dd158238bc225844f07da0fcc1fa836b105608b412f872b04b61ddc11e865f0c8225fc2ce850b0e02066c0bb87d9037a2824381849f10c921ee2498049101e1fbc1ee865f10e208b4395825b07da19044bf86df1232019c41a824d0ba121c671780d701b60daa436c97f082d21a6501825f148a08c2432c0950acd218e4de86848c9f193c6458c9890c322fc43788b690bf20444a447038baa056c2e946859416171456085c6828305240a0459793fa2ed40988100865b0cb42cb42dd865a1a12153c2a705b91a1e0668c5e8b2f165c34344a98b2e3822179c4a91b66371a175c2eb0e060bcc6aa483f85d635422cdc2eb1a9d12a6254859a8657372c19545b181c620fa0cec51903391656070859513f916be07085b113f9121607085af13f91046208848485f713e45038921123a264412682fa8f2f03f407688110fe11cb64bf872c8e97282c0ee87a08d5316ec0d9836b0d510d963e983651562248a365c3d107ba0f6c42e89fc8d4b0b2419b86ca8cbb282424f86a484ef095413b44ad8cba1d2a086c10d09591c463fe87108d3b0b1434e43018602281230bc4a3138d0fde4018616875f04141d742bf857e0fdc3cb47d78a561f5a3d8c4310f610f061f9833104f6139a123c3c1048d1d261f7833b053213d2308c611140515ce0ee86610e9208a224cc49909fb0cfc27e429b8ab615cc14d485d9182164c458485b803e00641d548539022203c0da485193a6171a427c9fd0236291408a481793fa095440b484d92ca067a05fc0bf1429212e03185d09093167c423c7810dea1b52422cdc90655062e0c580630bd9210e11f82371429210650289650a2e178a41fc0e5036520ee28b851905d920de0cf81bc8c2f14ac30b4831833606f2417c6cf0d8520b607185f0875f03fc07b86e7075d20ae06b80db036516362c686849053230450441f580de01cc0fa48279b6a20962cd8dc50951208e3b082c6825304a430689fc80ff01dc03f81f49043175c54685d88e4f1b3c39347578f061d5a40fc6471182231c5048349050628122dfc025023514e62df8539140520765e68bcb02521d344fe481b9012239c45542c7858e2afc307432790121fba09dc13b03790c6e6b78d6d06360c9c40cca070af628122becd6d14f235ba18fc31b063e285218ac57d06291726501865b0f02172201ac8010069205e032811489a727f447384d2902b239c46088b68d6f1adc4de8a05075a2822154ca0305522a942e447f98ce225fc4a747f3901e22aa3f8c97f042e251a05bcdaf070e02dc0db407983e201e40fb47a981d622ba2d1c8e713f906fe2d187a8835706fc0d547ef916a2a9c455473d901e18622c0cca11946160439e8a168fc7065400682c5007e1f8a3f6c03f05d91fae24f82810a8d1fa66588c8b19291f9e50382b904c91f96503824314d6144a279c4f313f91aa614a83310d511d5643787548fc706cc06885ec8fc314c432e850b04351f7e31b871903791f6e46385170ba91f6643788c111591f5e32e81588fa3035c3e547cf940a0bc453282ee87372814230839a8acf191c46388c1140a159c50447cb814e17c23d8c42f036e24e43d843bf877e28523e2c5971c0d1f0e17a82f10a32191c2e947c194ca0d3a3dfc55f03791ef650483531472)) (q (ReplayFast.packedGroup 6 0x1c5a3d7ca010c8225fc0cd41ff868207fc3ae42b1856204043a68bb6895b200425647878b620f44388474584b61d1411647418eee1d04434456f923e2b344904413940215bc44b811902ba104a021c04300960bc2017c03d005e0bc2341ca0905061a0a0bac3a902e919161c0889b0c89168e0db828107bd0db61bc80a506d90c8e6b683231add06fe2d788c7037e22dc06f85a28eab0a9c6558cc08e8716bc323838f05090cc619881b28e3b1c742e5473d8432209239ac7d30e3d1cbe320892489c3261c1c8407b869601ec1a942a789c20a9a2a8c4e10aa10ace27082b28ca31384328424b89c2092a151c4e105450976270825c85b7138416d4729893e05441fd8a8107f91c7e4ea82408e3b2af42e347158b262052322c645036d1236323880909190cd619a887314111c4e1b8807506cd1ab613581b30d2e1ab2388c3ad065e0e92377c04903a61aa2376c9fd00ca1bb236ec15104761c1c04a81f08db3053c21184028da332bc3f485850e391b3e4fe806502391b361c3826d0006114a35cc49f03e11ade4378a088d6b14a441746ab9ada21646b7440f881e383a14fce231c4a0a7c6ff86228933387c710893b093103ee6b68d6f01f60c5a34ac5290d9e1b0232cc6cd0da20e62315c0ab080914ae295886481ef03dc07f86590c5618ec3774539902214e2343c7ff117e08ba2f2ca07060a28cc12145ab9ada10546b743c9940e121c03285d0877f0f241df459780f216240db45838c7e17a22bfc7ff0ea910ee404843a8a7316ac253453792fe10d44a74533941608ac2e5452f89461732293c7e7151a1ae228fc7871415138666787771999033634380cd09aa3112066c0cd18b913566278c5114be30f2250cd831b020cd44398a088933387c3d88e2087670a041fd439384b61aac116439192a22adc4a34235898a063411a403193fa0f540184311940a0eb41418244841b276400441e9940608ec0d3c70704bd06163d9820d0c31043e50089d50dd61b6436e861e81cf16bc02488aa81671e0c2c886b4804f069c407802680c336d46db85831b3e15a2016c987082d009e01386f5140607745608e2f0896113c2d7822d04be096c3bb823d0b262a9c0f489fc804f069c37a8a031c5e112c2268443089e009c073824d0fa6281c08781a701ce1f4c3e4824d004e01840598e2f08961134221844f07ea00b2087c9fd07b61744032864100da096c438822c805b281c37a802d045a096c0bd85d1030a043c031806700d9061611581b304d60ccc414822e82f708ac1ee8a7d0fdd01b64bf848a805b08ac37a8a0300da06142d881b3005a206c2e8416780c6070a074c17b141213544de81990f7e0bfa073cac101ce38ba033c71502cd009e71783ed004e2b041204027849a014c01380611c5e113422183930ba2009c030822b106a22dc197831080a714dc03389fc804f0e440d380fd00c208ac37a8a0303ba2b04717844b089a10e4221844f0a3e22ac45684a307ba2304013825f0eee08f402989fd00ce0ecc143873d106a03a21d9cac10dea069c5018e2f089e077422586fb00c20e4407e851f094608ac45688c1004e097c11e8443087211343bb805313fa019c37c857f0c8e22ac1228a0907ba38bc56081a701fa018428f84a304561134221865301360ecc2518e2f089a10e40bd824104ca151c4c38907082d0ece39e8835049a1742074c24d0ba1039e1f6824080a722b432388ab0a6e17940e1824d0c320a1c41d865300a3027c2ed4027845622ac717844d0872110c036802710e2280a013c9fd004e14dc14381c3049a1cf2013ca09115a191c329809d037e20ec1768245004e0144073805301d10e46030822b0dea280c0ee8ac11c5e112c2268443089e08ec12f8869030a27f429b83911c5e113c22586f51406077411d806104be02cc1fa85b08723206c13285d1049a0906320897f1231059e4fe86390e26059a0d3ce2f00c2124c0e081a700da0daa115c33510de28220d3c24109261bd4717850b0df60aac0d38ac1089a110c115821b0c8225fc3f0853304ca174412689188623230450442419022124a115ce2f0896113c116825b026a163c36f872b13f907a6395887a834f01840c286fb0556124c03086f50df238bc225844f045a096c0d383dd1c5e1cac4fe84e114fa1a5443783351411069e36f852b0a6227f41ed8a06830b0f741c8887d0b5e22ac07c83351411056607e815880d314bc29685d080c338bc37a8a0300d2018407180e506d505d61d98a1482cf12ac28e40618dea280c0ee806902ea1bd45018e2f089e0774225825f04761ddc116825b00d202dc03086f9089a10e422180fd110627f440780490b26221c0f483a50f36191c45b88e7085a093439e828702ce0eb45048711110a1f0a0bac49310fa167412041679c5e28144b28166816f280c11e80d504bd018637a8a0300d201840728e2f01c60daa030c6f5140638bc22781dd0896097c3bb822d04b61f5c44189fd092601a456086f9089a21f40248593110e147c0f483a50c8e018445b895912c6259446e88eb140a0eb40c28a0913661b8c39b84651042144434888850c361864397822a80c338bc227844b0fae124c44189fd0dea280c0ee825f0eee1bac11d887d0df201244438167158201a428f8e590b2614e465c8c7718ca19342cb833f02622ed45d0874d00c2) (q (ReplayFast.packedGroup 6 0x21bc0338a0b00aa215c07887610afe281c2418449088a110c22384350e9e1f644a28a030eee25fc43480ef13fa149c44d8a0080cf1d2c5004055941621bc07880550ec2280c3a58a0080ab051c32f806701e21d845018775151a1ddc5058443089211144bf823110d2097c05b825b13fa038c072852700aa14d443d832909161c9c321813b0d5a16c4135800109ce09243e684ed0ab6138c41084ff0a06068a02ac0e5088610d450385c50aba052402a414781e2120c50384450ec2072c38a89fc80cf03c43b08a030eee282c2218449088a25fc0ee87410462097c05b89fd04b6038c072852700ce21dc43a89a10556051c0af847f0d5a05bc503406781e21d8450181dd088a11243a089fd02ea282c07887611406077422284490e821ddc12f80e513fa02dc29380670cbe110c21a844712fe1d3c44d8a0082eb1c54503416f83a613b20afc7af02d1051e2418a0714021be4276405580aa16c209dc1490be5019e4fe8443086a111c224844512fe1ccc2418a0714022b0437c86fb08d213b407e87d30e4227f450384930fa624641af84f10276019a08cc8530fb103c608c8a0b01e2215c0a381dd0b7a112422280df1402211c11688090fc2096c0e5865f12fe067450580f10232215c0a381dd0b7a112422280df1402211c116865f04a603144378a61018711e40ee8443086a111c4bf87a50d3e171450284010946157420f816f03c6077c50a8245014a049c1be80c2828f04640788a0b10ae051c40487e1088a16f406f865f089225fc50088470bba08b412d819d023211142248a0b01e2215c0a388091402211c43480b70892111450585bd01be211c11680c5047e08dc223886f0cbe110c21a897f0f4a105c0ba895f12c627344e88401110e1c3420f83fd03ca057c05e419d84421c7c32087650f9a1b140a5872682bf054c26d819c828f1114224815f01e2282c08c8857028e1f845008ac10dea084c43480b702eb08fc11b847d08f2282c223886f0cbe110c21a897f0f4a105c4af8401083e171c0ba82450aba119405281290706079c0f680c282bf046450581470fc2197c4bf8a03007218843b98779082e25644b187b7139626cc2e34147900e20342498a008233282c08c81dd1402275426b4119828e281c5058119141621f4500411982321f620a3ca0b1402275426b411988921114223843501e2282c3e380df028e157c5008ac10dea08b42eb815f0231051e2418449088a110c22384350e9e25fc32f87c701be1d141338a0b14022b043208139106104660a381188f8f282c5018847140103c6505886f01e11dfe26d86c28e6b1f1c39042138e6a124a078c0f10e2a27f2078ca0b10de25fc505865f13fa00dc5038483089211142218447086a1d3c10988990afe08bc408880f0efe03bc293889b140103be11e825f01e203ba3bfc4b10efd084e0ee8213140215ac44d489993fa281c44c897f1416197c2418449088a110c22384350e9e02dc293889b1401181e288860708c9226e4ea878b0c82066c0b448999416211c50048978f921c8242bc86f05091e963fb87a481671bd405940ef81de0bb2381c50b0e051b9637c85e98c7617a20b6c51712ca05b20b4c267037a14940b445f98f9a215c2fc45dd9406037c37245d7940617742eb883b047a03c412f4829987a20a21a8cd59140e28146a1858706a120a627d8828912b14841504893870e06dc448cdaf070236c2414c5050b7119266ac8a071a9a358432447b781d622da136cdaf1b620e1c3db826c887f156c21f48159942205465147e790a6238c45b4175940a05d43f347e9941621bc21a84430fd21a1450047e982a2157238ac8090e29175e232851905b720a416d85d680ab09ac273402b805601522fdc933126e285a1afca0706be2a542fd476390ae06f237bca0502ea285417a80bb074918be2748d8c80872f2c40e8043036d08e6126891f156208e214fce0f1c260a7a05fc62f07c502f617682f1017a02fa2aec4a3137a0ff2070c6f701c21d8a250c4a10ab919be250866e897f128425f425d81c21bdc12e421181c21bdc10842d981c21bdc16c44fb81c213ea174c0e10dee0ba20ebc0e103ad040607081008a0b1bdc282464d8dee1932005c6f7001631cc64441eb8fd207aa1f1c7e907c5223e2508d86911b1bdc638488b8dee31ba444c4a11b1120b6051808f1059221e25185c4848b281423e845302ea0912442c63f1231015602a85ec8083010401942db878a0bb2151c6f709420384151855d10b20b6a150c7e90c660a82441c201142921ee29a89870d81152e2a582a690e7042c4a443d982921ae2113c3d9044d21c62b887ec8363253c4a38ad3101206c450248599aae15f46ac47e9940239ac4ef8e6c8c971bdc638864a8d67326c3f441c78d66071c09748298bae2a3c2ed4815841208140db46f798ca319c0eec1dd14061bdc5004401880a2954200480b812e16823e7c047061e1f3a402c7c51c2d1fb6402880b03691f9e28c82ec8fb70f0c3f647d787560d323e1c54d0aa10e6e50281b7008a0e6a3dfc2b90eba285423d83048f770a0c17a41a58b3a202c3f04199833206943dd41a38f76068c2fc468387861a0a3d8ca0709060ae42e842b190a6251a0d0c0e113fa2ed43a681d682630ac4070cb8b171a04c407089fc831306240d087ba8e2f166c6b2446388c6) (ReplayFast.packedGroup 6 0x117e00c801b003a141a148c31705220bf2211c0dd14010c760a7842307fd093e3c286d4818b117c25c824f01890c4e0a7831d07f50806276831304010c5e190831687fb18ac1fe431d815e02240dc43198ec215f2105c33b0a9907fe184830f03fd08066508ca30416205410083190639175e12886da83ff16d40ff413d827a28122e9c60d1041172650589bd0d090a263b082888a270634262845685130a24307413780ba144a099c133026e06da157ca0510020aba2e3c0ab03dd16fe4ac89528b7b13647114307940a174418387f510aa16de3798a048b6b081c10181b68923109c24845ad82ae06e22ccc853116d16160a781b689d70574275458180ba0c3c3f243a587a20e920e4c1c5039206da2bec59f0c1d15ee65582b28aef07f42f545759af2138a2aec7c30b0a13ba108c4ef042215722b9c57b1a8515762c287c28337037c12a857282ff066c0bf455790de282a2a8ca010c8204e40b5c57902d6187a2a6c2c902ed12be50089d50c8212bc3b2813902d7052c0b541d18e321dc40e8454b93aa135a1b8ca071ab2161c1b8400991c2276c3c68008811f023c0d9416b9242066c0b581bc855b1bc426940c5893603120f5c1eb0559101e29a8406865736d4195453d80c20caa29bc6370a7d146e41f8d6485ef19040cd42d785ae0bda282c9fd10e2134a281c10105f113fe6bc84a089e338147098e290a9e11dc0f582ad04260f8426c8e2280fb016c03e43e39c460f8a277cc7719160ba20ffc1ff03fa1d72276cca11946082c44141d183a2313a175c015001a1b720c2c7fb020a0612059c761016503de08286f901ed05061f881d90281003e008800f0fc50b9e32882ea8497092c17542258ca208920f5c1eb05cd0b5e0f582d689c7222433744e191123662250c8891b2d0336066888c8567331c159448198b6222a23ec9df140111e63df8a0685330adc3c34239853208e20dfc7f5037d10862108a0a879f0f3c501446990de1c52232c7cf1409111e3ed8a0482b303b40ac406b91ce01aa063c021003a1faa01fc0c7007d0fbe0ee87408527042c29b421987de1a920bfc24d052501860308218808305fc02040a18bf63882047c0a1011d0ba617485508493092470f443b9956152a21bc5fd15a6179a21ac5990b3a06d2145ca07068206dc1458302864f237c193413b91c604ea039c07303dd10ce282853a884326e42e3441f9182164c3f344198a9e0f8a209c9dd0faa0902095cbcd02562f2a1f1c47707c207ac2d682e707c60ab21e5c3cb1429010606d8040881f22e446d88b4881b387c71084e5086210bc28d41278a7e049a204c42f08090f3e3c18574877314642e943839a8628145038d590b0e030a1bfcd6d1ade1aac3b1437d911e15f43d143719ac20a321afc37f070a28521a8c32f025e0dc21a2ccc505650d0e04d85b486533164445431b861209f2153c41908121002150c863141507460e88c50851b35d444742718b5e15fa137ca0b13aa124c26b425d9b26368a124c15f1c41091637a82a8846303643e54229849a2462111c5050a8107b66d78db1070e07b2110c639127613e2109c5ad07c507b644e864483cf192444741e5827205ba0f1ca07051e0c241814005902a00143ef41df99820a9a047c08f0be1068e50589d510fa135a051c08f014617c20cec80909c105de14a827082eb0d44447416f82ee20c20afc42f086206da030cd951b4601843178db4828f017c063869c807f00fc019411d80a604720a1c0c30ad104ee45f87ff116d049e12e82a3094203c62c38d40818b0ee430940c38aae128205ec7ff12a5015650580550b3e1fa406284810cbe11fc503847d00aa16542218435089211144bf8a03045a096c05e81dd14c22804078886f04a620242e289b31372157426b89530186054c4e889590fde236c07584db0ed61b14353870f0b6e186a078c0550b2627f205ec449088a01542ca822d04b61fa46148223019a192c44680c5090230f462285b918b2222c642864f1972092c501865f08fe355c5038443086a111c4bf825f046e08fc11e8ba102620be42828c810d66331415982eb140209bc078886f1916325446080bd0cbe11fc503897f12be043a05ecdff080213642118421081e1034366870d0276079418d866b0e2a20245db87a512a6350c021895912c6166c1088d65195a35e46608889054e19bc6a58d611aea223c6cc8677028611f420f80bd079e11e437b824504d6029409385be8287370421d87ef0b1a367c47286891b4e16046dc854d108a15443e285571c2e12847138d951b4636d44128e031c26388c2908e590541043e404895281e301542c989fc818b0154062859f140503a650186f50b91031606280550b2a1114074859300a903a64fe859f0e55031643780c50e962802062c0550b3e111c2228449086a110c02a859313fa25fc2ca886f1182197c078822904be096c0628253047e08f41338a010e3e1b7c320813913aa014c09a8921033606f408781450a2e20ec28c8a0505e202f42f680e90426051a074c1bd03aa014c4fe8a07051a0d0429e843309de1004074857709920d0c1a28143036503a60de824d1402275420980e90525051e110814b0ec903c62ca8777154a10dc12f8a0104b60774320813913aa099c257876503361c6a02ac8c100a903be4e585c680ab282c07887611406))))) (q (q (q (ReplayFast.packedGroup 6 0x4c427e433f82620cfa080c10109f903663538a08811f03640474719898a1afc1d246718ce22822170c2df05c119d639d8a0a8bb70ae42ed42458cea091219ac59306690b2e43c82ca8c4b0b3439740b7816e280a301c60314050f961f28a0486370c6c502461f856a187a2c1c59f00e9041608286248a3b1be42c1433d8e3a282a015c0db058a06540154231867a08c221fc877087d042612d80a9021214722f0c96311961782125c64f0e32092a2fbc65f0a5b25943ff894882b320340ac433b867617da0acc52d02b11d2e13f856c85d3214c4a942d985b20ba22aec8c70b3e1bda122c78104890b861a082e107f90ba62ae82e8886f10dc50241838162060a1dccdff1c061c8c2a78477077207aa2efc4250809098650285df0b4a0a1c130474194061644119437d86e20df414646b9813a1ae2047c26b011d18c61158a0a878728241e18630895f25fc25745a7890e098a2b8c9fd0b4e15c4156473f940619a439f443f8df610fa1f0c8d907c10596504809502c908c600a801304611cfe501859f104502de26280b68e77275c399c4930b951cbe262879e8d6b1cec2ec46958d2a2ab435a4701940a234438040f19ab2281c32a866b01e2166a268c38711221342390c27f036d098e50383d104c5022e383808a8c0705cc1f441cb940613140e543358f16180a165c33510de0dbc1bc8a08852b281c14a82cb0ba1180e29a88e70c051c3e61e85b90e1d1c6e3b6876118ee32e438cc5fd06891c564738792892f231c24b467d93aa1bac1d78542896312c41274671875619f40db46579052150205ec6710179195632a865710b2359217cc13105f11c3e6228328888f281416284468ab3281c01080230ab11176255845c821f25f40874701940a145c426413d940a1ffc502896502791b7615c86dc8de7232c37b4005825600122fdc0a90bf504f650288c70a2e05b409e88368d0325fc490455987a2192a1e5c5590795148e2748a08887325fc39743e1917a22c2109cd59107e359432a8753097e12846d386810b1a1a246dc88450f8a385c713854f08ee0b5c10983e11c46384c70188251b6a1bcc6d143c9940e0a5c1e441f5887221ca09bca070682121c09b852280ff07d403f88168de7352c37946f7915e2b7445646f386e2364a0dfc049037d192e50382b70c95183650483ab0c191bc64bf8946890b1214505884714010f9646883e48dcf04f40de46dd88c21d3a2edc4610906115a28cc2f5078a146216dc5db05b5146617885190ada1752364c2830ac506ae504832f0d910156230805508ad011e02381aa8437204410d46db849a0a7438f440985021022341c6831411187e13c81768297187c0a585788b8b128c24f8a0910de171236ac25b04aa1c02368c80f12a11b3637a87568d6721fc44080490556217a356c65f12fe253a355c65f12fe253a2a8ca0113ba1542353c0930fad00c64fe80a70061144e16085128d4b281c1ed829d0791115612684548a471d6c0db449d90121272284c5090a46086a2fcca09065e17e234fc32f0e7d18e650282c1062117fe50286390bfd177650282c10bb9176e2ed85188d3b015c0d94185849a0612346c6d914ce0c720b1c97f08fe0e420aac16302aa187233fc719140118be1ea8710805b1fdc016441f90ce107a312c0ff0c490a261448a028277219c09d45f98c5e2822127c591049d16062c08a0689e317e4503429f89e20a7a2aac9ad14150f2e4408554830b03f40c2435187960d4233ec09b0c1919be4288a0a8ca31a34361403d860a00f42e8459782a208ec03385968afb282c4ea854489eb054423983bc871f282c2498758863315f450542c78b5e28041638a01114e0e3c408880f0ca20c644fe8809140e1ffc502839f09ea16c40e98a0b0aaa214a163ca030cd20b1a0fbc14f03ed0c6606f8a030cd20c642588a0a89eb0a5427a4651901e2044505865112fe22841c78a0b114e19bc06a80df13fa16bc41086090c16038c07289cf13961b8c1b5865f129d19be2e5887d1401194650184b11406196c18c464b86821922163ca030ec20b1a324ca07060628d418245e18eea17821c7c38f034628021c7c7ff140a027c1cf838f0c8b282414181648c87388c72c88948767057c1d981b68c632824141865c848b0914501420984121682312c6310c4918e654785de8c6f014c2e8462f81360de41a7462b940e121c032860f079106e60d9878f00c606e230dca0508c21eea29bc97d10120e42154c25b04aa280c3b482a88423084429b87c28aab1bec2aa43a194161bac4ea83a08b7b25fc3d343df836e09fc1ef402d92ca00b21dcc213053e189c2de83e086eb21bc504828106e909f6437885c81f32814184828f01f2239c21640f981f222bc504864704f90d2e33e867f00910bb61a582ed013e0ee220cc07b08e90a7e7078e051c260a7c71484188c271fd4430460f94e20bf22f4c6e70bd1183650487c1069917f663f8a0119361b4203ac7ff0f3101be037884f010201dc1a6406f80de01d41a6426580a614d413245fb93fa1e2c2c9853509a517ce503829d07a20f24053870a8bdb27f41eb80df0dd90ba664682e88143028470f446387da114c23145e794161bd43d045dd940a0eb43ce457d8dea172a2a6c335065e08ba265ca0b10f2132a1bac22b06ea1ef2276c1dd0ecd12e625e84c31429) (ReplayFast.packedGroup 6 0xeb416084c5093e11841f6828300aa1eb40ca819310b6026c1ad83548817389c3214405844619fc3e140bd940e02f41c443bd905608b21c4c9871012257c20b43698cfa0ce625486e6817b282c05e42c58cb61bf437f84cc817b281c0ce80bc837f0c5431140bd940e06940df846114120a0c05e8a011582124c15e8329084a1f4c21c42bd821a124a0dfca07140a00b2086c7d3131a0cca073cd4b1bfe367c270862909d2368c2c68845104e06fa05eca0b017a043424240bd940e02f44c3865f1012251a05ec10d140602f415e8a07034a261c32f880912a6039c32f8809130e254c5048283093e035c06d836b0f2a054c0a48389072a0cc402487430e65039e4fe853511ce039c1c4863d0ca10af650380df13fa14d450483ad01ca038c141849f08c20b041b583bd130e05242d8835b057a239c22a8418817b04345028a07017a280a0dfcdff058902f60d2898712ca02f40df42c59c0619f4391854f017e11dc0f5410d941604340ce8a06821b04343c18a01140e06942308a0908960ef40a989d50712150a086ca07021a0672153ca0906720592086ca01109228043c18a0714061e1c08682a7140e1e0c5008787021a0c9a153c2a7066a27f4500864113aa281c4c68a03141213241b483f30f1208b412d82c486d3282450381a508c20a0c24f83bd080a197c0a983890092280432089d5095e20243bd878d0fde13e424e88db126e1b8a19ac641131a14d43c5848a858b05ac294848a854f11845048a0707da0afc1de8149054e0b141ca83310e0e025426485fb0be10a9e50389870cbe0a9c4fe85350f16164c19a88e709be14140c742a794120afc14184610652031c1f6849f0d1a13243c4874b1012115c01582a70816151c33883ab014a05ec1b4432790f20c9a086ca0308c22824141849f140e0b0418883ad05ea261c2cc87110aca27f41ee81e10a6a1e2c2c98335021a13c23c3c02d140d0a7e347829e8f0b31dc3e1800505b11e0e5038a050fee1cb20e8cc8b192a28043aa81d10e751c3e19f870e8efb384c321467b842e16ca091c12313f9190e33d8642892b125425c45ad9b3e13a42d643f187e2121c35d870b10951dce15587a48ed313141c846b38cca1aca345cd4b09c218a436e45ad8ce616b2244c62d0d150ab63c582ac87c72014713854f0cee209c2c68e030952384c1f142278912089a106c79111d60832113c257044d0fa606483e88ec71df43c88a168eb71f0c64585408eaf1dec371473392be259408584188b5b163439941bb837616b40db46e78c5a1b9a345c68b03d50ee633d8315077119a61ca8418877319a41dc47338dd21cca23bc4770d1e19ec26c8e0e8ea7209c2a78e030e4519a670186688e671a24422862d100a1b9e0f58e270d151b762c688450d931a24402862d1c4e0b5c345c54f017d0bce6da82f28c47188c71244a989521a2a33ec4a91c3119ee3e2868a8cd31f1470c464f9b4e19ea319cda71b75002e005864e8c5b396431645ff9cb218ca05fce59017d166619786e68ae71ccc50545598cfa282a27ec6c9141111b647385fe81ff03fc501433787da1b72168c559140d0af619b82bc80b30b4402c41cf88da073a122c2451405038627e80e0894312842b944fd826213f21ccc3990b31111e5028283088d13c627881bc84e7167c334813c814f029c139451388c2144a314cd9f0c511a9e1e882b70e2118a631484811b4d13866cf867b0ce6369c2748d8d02511206353848109c118565e6861517951cbe5e68bcb025618540f645739aae281c28d85728ab30a3c2ac47059012103a34ec70b0d390df66a68d6106f90c8e011802101f504b6092812d0645183e00c801b01f515ce27f85730251018603088248bff281c1ee860f0385169e2d38a0682e3282c305860902e116fe14382830bfd15763ff855c8acf19a42df42bd857a1aba028c0510acd128628d84a08253352c26a411593fa0294094811489ab166c26a470187ba0f543f746e785820eb4351462b93aa221402440f5940e0a741ed862a81e703cc07a85a08d9f114c19444a189fe1c1425040e9832a282c36780e914011b3e0ca8a030ec1168e36c85a28d7b281c23f872e8717204c323838b1159197638086e68b8f014c35e45c393fa095436745ab8cba2822267c5d704590cce4ea84ce86630ccc19844918162171a106c97b0419073e0e7849086ff280c1f38a5d0b8501866cf8060864716ac1bf8a050b0e281a07dc0fb06462062271c5750902138a3a5c1b30d7605241de472985021ca226ac4ff0942120642c8d6085e3090c53a82fc85132814184874a83332814184827f05e106260cc81890c0101660ca80588207281c18583cd060903fe07f81030dfe0a22194c3ed080104c609883290902135417c474f92ca1ab2399c9d50e651cee219864d03bd19761d8865c8ac327f45da874d09f505c62b081710b991a9650385bb0d491af603286bc855f0a1c157472f853a0f6c259ca070b7612cc0d9471d85f2088a139c06504e5193664582228a07281428b88c70b490ffe2018a6707fd0406080832909021354281424b8c9a092a250cd7b094113866bd84e089c735ec27146a79af2138232ac83f0ca9166e41f8d668a77166c32a42b3995a0aca0efccad03bd03360668c828017033400540e181c214ea2a0c0e10a8113f60708c808263)) (q (ReplayFast.packedGroup 6 0xa741e8814b0d7e0c1401e81db01c60e9416f80a30d9d00c607d80bd1412010c500824510de0b344fe88c1066e06540c9846102961d2435f80ff03b608c404786a30946126c1d48347006103fe1f6868d07ae06540c98461059a052c3a481db011e0d041ef805b085100e6501865b0b3e00e407f8118824b209c2b48e03062a189c33e840a81f7010c07d8a09140210fc09582d7030225fc092816881f7051450285bc818731dc5d080c301f604b40f083f9024d00160ef800503610516504812b14020a6c42486411182090402189fd13a60b5c0a2826d008604ac05e82b91402282414d82d713fa0f6c13a426d92fe0ccc3ea826d118216540d186f684db08b412d8551027209b40b742d78a2a250c3ea8332828b27f412080df140221243208a09118204ac4e982d704b60b640a28a09025628044fe8043017a0ae41eb8274828b25fc12f83330aa204e40b787770faa051216cc25b03ba25fc2a842d7817a010c09589fd14020f5c12080df1092282415c822d04eb190413a84130e3e1124137824d0b3a142c31b821a84db0fbc0a2c4930a160512120c12b13a628244358a030cb61d84460859f0c4203fc01c87790aaa03bc4dc897f10a6159c1cc41bf8572016c187841083031e2c32089d512fe197c0f2414b81d21afc3c4836b0c3d04ae500864113aa28245d0833f18ee033438785fd00860c8c0a58cb9068a092c6cf85b91b1a37fc63f8c3d0cbe25fc2de82f7124228146a181690a7627f45db84bf030230a417c873b1a9604a4270812b0b7a282402180bd0646052c4bf8a010cbe275417b816913fa28141be8c3d176e16e40c08c291972322c08883831bfe350c5d0833f18ee033438785fd068a3634125853b097e31fc17c873b09c204a46cf8d5906520b746a5837101be1b6c43786cb00ce190446081a30d0a135c23b89530946009c170822d0e8a0fbc36a86c502de1a440a2412b9b8209042c68d5906e20ca44228e0f1bfe20143478d9f1b1a364c6d18a09174204ac16c83830ad201847018e130e4617fc32182d71c3e02fc218893b0a4209b40df42e18572112407481930d7e0c14351861f011e0b820a5c65b1402275432086f50f02052c4bf81e48647280c4248a00830308ec0c089d501ba21a40ee84d681df26cc077412b8c2a04ac22b4197847e1d72021ca0b1402010c19c40fb98ee030c191860f01f620540cb433992fe132c43e8390854725fc0d1894684fb21f426541e993ae0a6c20f86f909ad00a6014874a836330f425441998cee209c2c681d0832f207415140439416010c63b8ba10e1e31fc61e81b10b72197c21281b10086067450085f7187a31dc5d0870f18fe16e44248cb90e760ce417c8c29048a02f432f827d140a01042398cb9056e1d2422f80df191607a464a81970eaa066440a427d800a2edc2c9843f04fa17d408c897f09bd10965048a01109232e439d82f91852101450289650ffe25fc4a54339974215820d8c043017a31dc5d0870f18fe30f44bf85b90b7a1ab41c88a050216204c0d88a09093e0a0c50088490c82275443e8cb9124214cc39d82f91852054423283fb042710c421786708363068c50040438086282a0b4c8c10b261e2c2938168808706746ac8d9f1bfe02f45d0833f18ee033438785fd1402212465c824b068a03c428d82c5008606c45048d8f09d2128433986e905ba084c0d88a09017a16f432f8a05058e25fc4a342139b8216f42748d5909421ba442284d91c5e37fc0ba8d931b46209c701867d0671058e1c3834111261b2c14e84d100b6204c0b182fc8363280432f897f0346251a021c0bd17420cfc63b80cd0e1e28044248cb9049606742fe834501e2356428d82c50cbe16e46cf8e2f1bfe30f4707897f0c8227542d986ad0db6251c4908a051a8605d4085881310fa352c27086290b8a0b7426684e9058e0a0c2998dc1108a2014021865f12fe251c407879704dd010e6c78d930426368c70f8827086210bc14f867100860c5400c8465005e15a461481b107060f6c21244cd92fe197c4a3880f0f2e09bc5044425976a0b62163c2c70d4d0d9e0278366880b127c358417f82fe1c7a196cc7709ca16e420242c58aea138c2c386e0844737fc7078845100a0cb4347862d05ae02fc2a787231c0610942918826822331dc5d082f904460442127c2c5049d02f605e8a0a800b31dc5d0870f18fe322c64a8c3d00090ace32682b2895330a42dc871c88ef367c6c98da31c1e37fc29e8569100a1a3c31681eb017e153c71387231c3e38847018431127609b417944579c1e37fc40281ed081a209c7138e0308ab37fc707840d0ef90d564c3865f0d290a864c68641091502f605e8355140221bc1504369940613140ca80e504590d565038355033907467018368800b00140e844258b1a2114402868f0dba18b470f8e2105ae10c449d80bf04da1d4a1aac355140109060d282bd0c8227544c6886f10121c143a3865f0fde09044d989b911ca20d43bf4355940e0d5405e837d834a0af44ea84d6800b13ec3aa861500090ca65db89fd17421ba43198da31b2610941be403193fa037c19486cf0e1a00c221cc461103a04ac39086ce884b1cbc16c43559402281c05e835508c206941f6835b90de2754137879b09ee1f4c25182870bbe10e21aac02d14090846086838e82230844088878480ab) (q (ReplayFast.packedGroup 6 0x9465c88491401009601485bd140a02f415c8e0f0b7237fc6e08a09001213a46a18ba1067e31dc00580cd0e1e17f411285871ab219ac6c784bf1b3e19cc2c680050e9a31fc61e83450e2e13fc3748845100a1a3c222844b09ea30a417c873b02ea364c6d188271c061c8c70985ff03d602fc2908623062a15a41c18a0109de1b6c5da84b50049002600288790b26129c4078539005d0016004819d000a212450040058b7a28144fe80090cbe280c00280bd056e00c414e806105462802030c45f14120a0c24f83ad099215942fc81ab063a03fc35d8293096900c60888a00800b280408c8dc11972002432f85b9014638bc15184d9017a16f450285871a862e8419f8c770016033438785fd044a356433583450e2e15d46cf8bb713fa30f46ff8a091b1e101427484ff1916001461486730dd205d4018858d108a01842b483b882332804088c00912fe0e4440786ab12c61e5c32f80a313aa1904490817f0fba131c151879b035e185a07fc45f08a6140428340e782161aaa051c00906722802005c0cd0015023e5028461057209fc18482f48067281424f828306221eb41fe8342801300242cf8a01108d00266ff8029140613146e089fd0066039c2de8a05017a0ae423083ed0012155c500868509461b641ed89b31372023c2688d9f0b0e2e8419f8c77019a1c3c2fe800b1a86089465c83450a76356438b85750ce6163421c8bb71916001432b8d431a96281423083ed0db211fc14e84d91b3e13146e084bb09820ae46ff8175096a17943148025061a08044228d8d0f86364c6d180a281cf00a42258a030b7a281405e82b912fe27f401983db1b3e00a40048557098a23045d0833f18ee033438785fd0016350c1128cb9068a14ec6e08bb71bfe280400289d50c82352c2cd84e309c2163407381750c52211422286db037e12d42e8802500a636346c98da30cbe20bc22b40e7850a167410840338052280c0048557098a28044eb842109ae1a1443e89b30fde2364470865901fd00963ca814902950026014844b0b7a28145018a090b722e8419f8c77019a1c3c2fe800b1a86089465c83450a76363c25f8283093e00a42628dc114ba118405e82b9176e27f42c38dff18fe30f427a879507fa1004614814905f21cec6a581290012367c27083db09920f04274814b0b1a2804645882b0dd200ac0198025022221141d58553051a364c6d18827088a380c33e872301ce114c214809b05c60d22073c3db08aa0d5436d84b2801328242de8a050f2a05240148a03098a27f405e84c90782002419386bc8013280c5008029098a0022061c68f0e46122202aca0909d2127c19588050d1e18b40f580bf0a9e389c24c838d0bf1010e39386c08073352c3748d61108a0a3412e819880632edc06189fc805f0e3c5004029817a010c018849f0072039c1f680550b7a2814014833708c21a340c98195018e282c502846105060ae423f849f1402046419886a90ce20594017830f091a1f9202ac0bd008600c401c80e713fa16f45028337032606540a54029940a0a0c02a8029024b0eb415340e781ce282a07dca010f161904245852502d5039e2de80e6800b31dc5d0870f18fe322c64a80051401039e50080e701f60022073c043024a02f45028ba118ee03ec50080390062212465c812d0572370409583c107ea280419a878b067e033438785fd0016350c11283450a76281415c858718fe322c64a864113aa0f6c264814b105606fc3c48041006600944bf81b103c6122c0ef88150a4a1f0c0b58383004e039a095c78b0b2619044ea844312fe197c36d86df03ca014c0e185a8824b2804096878b0b2611c40188043140a118414180bd057219044ea849f0f2a197c4bf83fd02a614ac09c82670a3a05f40b781b50f9207542b5812b0f5a123c54686470249002643c864112fe104c2b780090cde15cc0d781448297132435441458b3a20441f080ff0de6136a096c9fd140200e40188043140a212405e82b90c8227541e083db09921e244bf8333049a04b41fa836b105600cc012822d04b6122c41c84430ba1039e6a5859b09c6154c1468d9501cd04b6320878912fe24842308283093e1e5432f83fd0812052441581b3045a016412d81b703aa0792095ca05037a12ac0ea83410a31049e0ea81cd0f5a06d4323859d0e05049625581bd02ba176207dc0bd008600c401c80fb07e60fd414c85bd140903ee05e8043006200e41e080fb0b6205243ca85bd140903ee05e86a70b7a2812075c15f093e116c20485848053086450285dd066e118401440399416091450040319416280450480390062010c07d80bd01d604662c9843f118221bc15c865f045e0464365894104ca137a061c111018500e601c80eb8b7a281201cca010062212465c8a0910de02f407d803900860fb415c84610ea21a1461484a3136626e4346808f01d6275c26b887d0fde238446c865901ff197c4bf8641082e1d5c36240eb9b1a31dc5d0870f18fe16e461e82f90e762edc4fe843909de079c6c98d59067e03342fe83451a9a13541258655097e28246e084d91bfe02f46cf864f0b1a0ca44228da30b7a028a047c65f1012261c24e87ef12b2023a051ca0910de37046c6816307060492047c0eb107a1dec3924031806216f45024031817a010c50080fb14120914018803d88d2118419b82cd08fe) (ReplayFast.packedGroup 6 0x28241418a070906063435481c100c601243f2851d061a0c2c18481530ce21e541fd8313089610ac12385d6811338bc2d68e1f04263882001cdff1c1e370450380b50b0e35646148a0b0036164c00281070b7a350c5d0833f18ee033409885fd02221c5c03b8d8f09fe282400582250cd612fc0448003003216044bf8483072238bc2d6800909ca0f741ed86050ad613ca044ca07016a161c6ac8c291416006c2c98233020e16f46a18ba1067e31dc06681310bfa044438b80771b1e13fc00582250cd612fc50480a11b8227547078dff021604b4505801b0b2601dc50480b5011212ec0944089800a06345038483016a282c00d859300ee282414180a101120f14329861b012a1524186830b0f5a0d041b5814f00c60fec189842b0bad0226505801b0b2601dc5048a070782001424180b5050602844ea81150112281c2418a0900460c2414780f90c1a1f943dc8811012a018c37740898ce2053c1fe83fb07ea162405780b1011210ac213877703e60bb404a83bb023104b671785ad1c3e3884124842f0862026c1bc8671103e0452095ca0710260ae44bf8390825308fc12341198bae06e208ac54d10fa14ca085c46102161ab2088c593141627541a2871b19721b3418c86670cc621fc2be41079416006c2c984a704fa282a061cd431ab2030c0ba810198ee1cec2dc40ff92ca1acc29640e783ba28044ea84d681b71bd41e740c39bfe383c50484e91b3e1ba46c78d931b460cac402867305ba0f8c39e849904920a7c083860f062a0cb40a140c184de10fc40181a8817f164c2bf40b5940a16f2051c593017902062c9813a80ff28143fe83e480df2814468851708ce156c2af82ab140a2594037407b9412127c04d8379065e0d32037c16d0cb9006e505801b140101060db876f140e0d040db80b50c91006e4fe8a0707b6001400d8245140e121420d86ec8037001450389fd0036028c0a88473140605cc11d8047008209544ea806500f6001450389fd0036028c0a88473140605cc11d804700ca165406f80a100ee282414183fb07b601fc010806f0456165a03fc00513fa006c05185951406037c0a8847302e608ec023807701422754035407b8c0602841ed81db03b21c1c03882bb04f20a2c03d83fa80ef068c3ec406b94120a0c1fd815f0c821a0200dc8490035018650382b70c92192c0ff81f6803727f450383db000a028c4fe80770036204c4bf8390803700144fe80a314060954503806500c201c403b8e2f174237fc7078c290b0e356419f8c77019a2edc0808cb9049619ac2fe834518fe275419c8d9f00d6322c0f0801b07f2325412487550a360b142de8d4302ea352c270862905ba1a2431681eb017e153c71388050a7a0e0c3e1854112fe0bdc29f4077940e01943d8824d0e3d01865d08dff000a30a405180a1140e161c6ac833f18ee03345db81011972092c33585fd068a27f450180650b2a037c06b80db00ee083c10f807f0102281c15c813f06d601841a04081817a350c38b85750102204c4bf8390810327f406f8dc10672030203bc9fd1406037c6e080db01ae16545d08dff000a30a405180a1140e161c6ac833f18ee03345db81011972092c33585fd068a275403280a71c5e02f46a187170aea01dc0c3878f057609e404084cb10fa25fc1c8408192fe0e440d1887d001214cc0374077800a028c4fe8a03140e035c06d80a700ee204c4bf839080ef281c05185871ab22e8419f8c77019a2edc61481011972092c33585fd068a37fc0028e0f0b2a27f450180df01ae036c05380bd1a861c5c2ba8e2f1b82028412a89d500ca0ce46cf80c100320e1c40e8771022a029433980e1102e1d5403b80811a9605d440f868b0c52103411185111b4617546c983ef09ae363a060ce2f001225fc1c84009940e161c4ea8e0f034621f44088a091b1e172c02484ff0c7e16b4004830f049102f6463803b0ffe125c0d440a7831a0dac2ed40a38b7a2812050c4a3093e1adc342407b8862190417d406b940e0d0436d830280c3053c2c483fe806327f412a80d7014d00264bf82290c91001650580050012280419a400980120914500402f94120a0c1d684f5054e0daa014c59707f5002601780090052131432f82a3140100be2de8a0514120a0c00483ad093e00a41ce864500f60d4c04f80050b2616f450283ad093e0a0c01484c5097a130c05e82b701ce0c4418d82f5036e0c3418581ff029e0fec06080af108628542c4821500ce09a444f85d2801300142c980090fb22044407886f005d009627286070ed61dd40504009800a00dc00480050b2616f405e8ba1004a00c465c8849140100c66ff8dc1141213a46a1833f18ee002c066870f0bfa089450285871ab219ac6c784bf1b3e13642dc8c3d080a30a417c8c7f08660acc38b84ff0dd2211432f873b02ea364c6d1803107da1e544bf8153140221944ea852b0dca014c024854500d61fca018ce2f0331009600280250f2e25fc1c8880f006212c465c4031804a25fc1c888130d5a042c7178e0f0b7237fc6e08a09001213a42de8d4317420cfc63b800b019a1c3c2fe8225017a28142c38d590cd6363c25f8d9f0ce6163424f800518fe30f41a2871709fe1ba442288050b5a030c70f8e211c0624ec2188939104e368c6c981750e760be4614815108ca1a6434d83b30756117404d881e804b)))) (q (q (ReplayFast.packedGroup 6 0xf4414e8a050a2e259403f88d1090e165407185b10a4e1c2c1f88177060a0a1c1808437082a078418b8713140211f424984d6805302045024027800a281c0048003028227f42f985ec8013001c4378a05000a000c34385f70282281c4fe8065090e1b2c01882950d79001e5058003000a281c243800700ba009c187803b14120a0c014845f075a27f415380090f1e00da004c009028216c434e40298082000c0028141140e009c243800700ba0c3c5048283008e164c14e858108da0bf440982bb115e05ec01440478006009c00280f513f9010639f8a008077281c14b82b50485009e5058003004e00140038009140a145c0a089651412281c10c805d090e0a74197802f0b4e0bc40d98813064216942df8029878a0592013ca05000a281c003805d0006121c013858307ba0a7417e83210051009e5028005140e001c02e8003090e009c14e84b705fa0c84014ca050ffe2594281402793fa281c50287ff07b6125c00380051406000c0a088c700ba121c14e803105fa1a9402581170b2a00ec33d40079416001c01380b31401009e0018a09004e0a0c5038005140605040148219075a0a9c01781b28073280c09484ce8053009c0018a07140600140a08a090506001c24f84870b2600a400f802101360a741bc86710ca6207c31883310716059c4584029800a281c0138dc11b1e161c6ac8ba1067e31dc06680031412101461481311972092c33584bf0bfa0d1414180070e9a13646ff801b1c5e00e46a18029000e164c29c84a710f2203c33a8a008053367c27480f5176a022401440398506006c05140279416009c00380b3140100a62508038804f282c0138005000600bc5028a0312ca145c3ff88c71082067c1438a09065e281c0018007043200140a0849f03660254014834d0eee0eac0f0845c805f281c2438063059e098a013c00714062814504849f0006164c463802f003e026c3ff8075004e15340898151047601ca017c003000e280c504849f004e118c0518a04804f001c502859300ea28244638005140e1ffc2a684970076000c14e8141093e121c42082ab050e04f43bb8029005e018c3548026805f070c2dd85f6805328240ed809501b1009e2c980bc803711843674007800e000c00280f513f9001e0038a0b001200140018a0713fa05042f985ec801309145004007803628145058005140e27f450480030b3e231c1ed803b0aba001c3ff87ab092e2804115821d06da0aa41228a050ffe281c4fe8065090e12140b98009037607d4394401b800a000c5048a05003617da004ca0713fa019412a849f090e28144b288c70ffe21042818287063a002200dc9fd140609540a08a0700ca127c1f683db00361cac038843d0b45006e50380d7105616ec1e44009940e01c414881b6800f1d8413940038006006c5058a030b2228041194003940202d45058003000e281c15b800502a208ec2398173008e0f441688027005221bc00440298036275426b81dd0b2621bc46080a100f207c4020809f03c220840c484aa804f00940a8823b08e605cc0238a09005e002443f8881114e1fc2012c173056e018c07286c6800f001c00d8a011406282c4ea83190696036a003ca0b0036164c00380771401002623981510506127c0144007800a000c0a8823b016a11cc0b9804714120a0c24f83fb000e282424f8a0b1402275403540079412127c00f80210ce218c42cb400394020154505800300361d044ea8593041a21bc46081a3116e03bc210852711ba00243b48975142e1cdc3b1876b0c0e1754285826f112e06f40d680068013006c002800314161d0402a89d509ae02cc65c8ba10e9a00240448bb50396066c1514009940e02d42c38d5917420cfc63b80cd185204c400d8a0b000a000c3a080b31972092c33585fd068a16f46a187170aea275402a84d7004e00240ba8d4b09c237fc004862905ba006c0028003141608342c980551182149c0d1886f116e23740128d9f016602d4614874d1c1e2e84364853d0706029c1688cb9140e0adc63b8483039616045da88150eb5029e4bf8390804f38bc01384830a25015600180b5140e006c5058741016632e415b89d517421d34504805501122ed406f862f12fe1da445380ae80ab006c0028a070006282c3a08009016a28241d6820d0b26127c33c809f0506158c1bd8d9f09d2161c6ac8ba1067e31dc0668c29026202cc65c824b0cd6363c25f8673054e17f41a28e0f1bfe128437482dd0b7a05d46c98da3014e131471780550c0a15ac2c588210e721cc445e88cb1142285c4ba8768814f281c1e882b70e220b1c07280a712fe0e42057c87d0b950026505801b03d202d400d8a0b000a0024001408998ee30a40988c7f03ae0402004ca090506127c50382b707a201ec2b1837706e60d841b186490c960c340a780090166280c25e84c303fe21e4421806703f10026186873f10f204a4113806703fe210c0fc4003941627545d0833f18ee033461481310bfa31fc50380b50b0e006c7078d59000a37fc0058dc10b2608cc08385bd1a86089433580b300ee044465c8d8f0e2e12fc27f812b0006077453081d903b6019c2998c8b011200642c0897f09060e4471780c300120f6c0d04089941621fc44082ab140e04ac2c38d59067e31dc0668c29026217f40058d43044a19ac6c784bf141202846ff810b0112) (ReplayFast.packedGroup 6 0x96c3c0837e809702ac0c14049876a0b040224047859a1c62022c4c50d7e1a8a018c031141621bc4e08685140100c6341803080771ffc350403982420114187807c806f014c29a8123109d00c650285bc801727f44738406801311fc14e85e4800f1dec26e40039402001c0018038800f2804004800b000e0a0c017846114161bac32089d50076281c01883db0572197c2ac86db067a14bc2ce850b006e086c02984110ba20d0422183fc8013280450480090a3e000a004ca0b141227543758008806327f4023800300622802023ca010073282c07b89d512be197c4bf886d05d221f444085ca80631db450583cb0dd627542c980390ab208341d7866d074614bc299850b0062182c30481710dc625d4174403b8712000c01d8a00808323044378284807b25f43b9403b94160f1c0d2804914161bac3ac40399376178201bc0a5059500ce3c683a6805f00bc0018a0100661e5c485879a80671e5c4bf86d10ff215f2017ca0107421c2450589d50dd6172c440887f12fe085c017403180a21ad2017c5e9056100b6330818d01b6280a014c08f0735009e0778a0a804b0ab44fe400b940a16f2004ca0b10de27042e74007941626fc1d0400594021e2c25740039416000c00484691412001c0128005000616f4004800b050601ec014824f14120a0c24f856306ee0dcc03d8749004e280c0a085b10f1e0b0c0d9805708a615940ab814f07f611ac2378039098612e40e3857680530a0c23086390035009600580071412002400185bd02b20a0c24f848d0b26194c40d809b012a01240e9819d08c20fb41ca84748017000c00484690016000c29b400b8052001c00485bd000a28041608a0905060eb42308639093e27540058741004a164437a85e70ec214cc44f82ec804b1314013836b08c22824141849f06d2095c1288565004a053c016400b80162822016c42707f500a6014800908d2000a014c0030a6e280400180090b2600b4003846114120a0c24f815912fa1234404844d10361e6c31586530e2a21fc024899f0f9a027c1558029020a12ac16d8693021d00b6004800308d200242c985bd000e000c504849f050614dc23087950292123440d865304560254334400b858211841d68032801300242cf8847140100264fe80050012072c00185368013002c001880910de1d7c00480070a6e1184225802d06b62802016c00300162024437875f04222802004c00b000a27f40018009039614da004c8090a6e00243ec400b800a000c00385bd0a6e27f45018255039606340058a0308960fcc1fa83bc80172804404800b13aa25f450489fd09921184141849f0f2a10040a9814904420edc1ca8029005a03b407e81c10cda167428481b306620ba40de86af0832258c4ac812704720f143b589370f5100b60248795029227f4264846104aa1c042b9800106ca20ac0d9802b00be01c407540298cca1472013ca0905060492012ca09093e04a409784fc801728244fe84c9093e050412a83ed08c20afc34680c70e9620ac015805f07be19c40bd8070801316543954007940a00b4001ca0b000e000c50180dd1401000e004800b000e00145038003090e050411d8173004e00a415b8025005e0a743a483d104d6280408186490b6206cc186882d026e0534059820303fa12e412f402f8e921c1a014ca010b2601da013c0f513f9002e00480050006002c07a89fd0e822802005ca07001200c415b8ba1067e31dc0668c29026217f42c38007000a000c2438d591bfe002c0a0803b1b3e0a743a482d101ea00a41e8802f04d616040818815176a1d3432487070366280464580e1006e0c3405985410af6146c65c82e701e215d43e181e71a9a1204314864f05ba00f426184bd03fe20b4325845302ae053c2f58027038a125201eca07028200a40598749005e1c1c14e82b707a219242d884870b0209ac26c8dff05320e940fd8d8d05ca164c01e87771b260e0c71786071b4615a429e81ed0081009e50383d1053a0504017826b0e921c1c0d9882d0c96053c15b864903fe018401381f3094a0d9a020c2f303a100ee003803b03d2280201dc003000a05040148030806f30a45d0874d01c21d5421d8cb90a8202cc646403180060014004800701ea27f42c980771401009e11b8196801300240038423140500265058005140e002402e80070006121c013829d0b4e0bc44098321140a145c0bc4027804e281405f8006804f00140018141005227f40028a07001201740018a05000e121c14e83db05fa012c13885c28013282c5008005000605040048029004e281428b800712ca01fc0c680c0804f280401380dd000d00a650389fd0be617b2013c005140e00240018141000e28144688487004e00a40a8823b140200c414e83d1005e09ac01b8009000600140a08a0707a20a745008007140a234407185b107e20004105828704de200c28689650bc500de01b84c3097a00ec1fb8a04807700ec00088750ffa1ecc38381b30d0a16dc1f384a304a201e40f882eb013e013c300836f070a0e041af831f039e06da01dc4930a9500de11d80e704bd00c6003802701022812014c027000a00245028007000600c40138029000d00c60188037098a1d3a01bc02f140e0f4414e8a050a2e259403f8487140210fc155826f0b1e200c287806f00d21ddc16481a680630504017826b140e)) (q (ReplayFast.packedGroup 6 0x1d403c815509d50016001800713fa007400780d5059a00240c9818d008e0ed450284ad009201741e286bf0cc2189450483d1140208f43c58021000a0774026803d00ae0dfc01a8001030a1ecc0d983070b6e005402980a90dae042431a84d3085a10540ad81610c01001600e8007001e06344fe8661000a007400782cd031a19841e8800713fa28043c582650dbd003e02e8003003a008403380b6801b001c4fe8a0100ca03ea004c003001a004402e806b003a00840334007800600740188009141202740038021047a003c25180670125003e50080210d0900260018007003a03240108031047a280402e851f029e019c34284a3009600bc0048441089e100a004c25f0b7a112c1ff8a04800f00bc0018017003a0174003818d00ee01ba003c00300120074064823d0032006c0388017001e261c0108705101200845008641006621b400380270dc5006e22880031402005c00e802d0012032411e8019009e00a423085bd003609fc2b680b90a3e100200dc0031402005c00e802d0012032411e8019009e00a4007804100360a1c141802b00060084500803d009a1fb420788c10b8210d43f782ff11ca015402884db0c3220d4419865f0d8100ae500802100ca172a014c06507da00fc26b401b801228040108065034a006c001802d08c2007400b80090b7a15b403984010192017411e801906fe096412984bb1402013c030841d01760c940db80a5006e0a8200dc0570b95006603b80168013005c03b8003140e00b415c85bd00f6006c00e805d019208f41bf82590976010c0048019036e016c5008a0700ca0f6c32084108033000c5008a070572007402e80c9047a0dfc12c8253009e00c404b85a1040e0efc23d87e500a619040364009800600b42308a07057216f400e805d019208f41bf8259003612ec021825300f600c401482ef003203cc2da8083000600b450382b90b7a01ec50083db001201f423c824d00b1006e00185bd005a0074064823d00e228040278a07057201ec08f8641003606dc01c897f0075006e0018a010c82281c1ed801d0192006c4bf802a8087000c018823d00c5003e001802d05820ed400e84c5001e010c19d87068087000c00e805d008a02da01fc05f0a620a82016c02d140900ae0548641054a171c2f7811a8037000c00e8031012e08f4500806500fe082430e400f800600740e080170192008411e8a0100ca02040428147007e003c0158a0700a6021c00d81b703aa172c32f8809130e077402b804f0e6a010a043c0211402017c3ac40858b7a2812040c51f140101ce01085c9140100b64b287ff10d9005e01685bc8027000c009801703b201aa016c0030d062812010c021005a01ca010ca050ffe1cb200ec05d1405006e010801d04fe006a01fc00301d200fa020c041141500ce0198a0a80ff07742bc407d879a04cc1f5403980721b4a004c009140d01ee5028461051100be500865f005e01a43784063868207fc405402f80c600ba01dc3970d8a1b0c12d811c805f00bc01d8683140901d632081e480bb017450040738c620f0c0014015819e0054045406980ca01a2037c075140501ae5018789016d00c6018800280d302bc505406593aa282a031c86f141500160028a0a80c30434505405f857a282a02ec8491415016638f8a0a80af124c50540559366282a028c9b91415013637c8a0a807b1bec505402d90de282a011c9fd0a6a1e2c2b8848b0c761fb200fca0114162754011801f0c620e741cf806e8047282c4ea804913fa032c0e583d504ee1bd4011823d098a08d40ec80550d3e135c504402393fa072c02480511415007e4738a0b005a012411980d5098a0e4c02b801f001a022c29a86d6803f282c0328049003e0b0416a8697140a05243098060803f015c26280d500ca08f40628a0b0092007c1e1886f00e5007e5028613141216ac1d8809d093e1a7c1408099069e008c1e9837706ba0d641ab804d036e053c049806b0922007c1a8803d00cd015e26280d51416017c437807280a31bd43c086108093014450080490dea282a024c0490b2627f2024ca011406282c02881dd016e015c5008a030b5e01440ee823d06fe096c2628767016e03a433088a3026a0a841528a070d7e01ec024878906d6139c49e82ae80af124c0008789012208c2028ca0100a2275450540519152172a026c0d300a100f6440887f10de282402680650456018422c803d088d0136503805703b201f40ed804d10de2824001823d013a0774034806500c6128c0f7805d040a0162031c057140227540ee85cc80b3120c1e081b904b61d9202bc86f14120194001823d0d7101360328a07000608f44378a09013a01f4241887f04560f0435c83c3093e015c1ba80d103ba076c3838a05140216ec0e0805900c6062c3ff896513aa15140db87e5009a04140ea841504c101f6001886f04560f0c50280fe80c308f4504805f00c101ee048823080f32804320878b0ad6187203bca0b03ba135c4ea8a0080eb08f41f4407394162754037c5cb00de13b2038c6610cb6097a037ca0b13aa0c62035c087010a07ba034c08500ca021c24f81ee80cb00c4001405d811a0172030c7070d71008e38387b50365007e011801f039215da02fca0904f616aa02ec0ad03dd015e0ec83d880ab0b5416987070d2e09ac04887d080a30b540c88056809f) (q (ReplayFast.packedGroup 2 0x400389fd00421ffc463822e800300bc0018005140e002400e800713fa28043c5805d0092007c009826b0ae2009400580a9002a06cc0008515130e001c4fe8a070a6a239c5008023031d0016001801d000e27f406a8a010f1600840328625001e19840c68047076a2814256800512fe11fc006864100ae) (ReplayFast.packedGroup 0 0x6230400389fd0042000411780691401000e0018683140a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000a0002000000000040020008000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000a0002000000000040020008000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000a0002000000000040020008000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 87, 101, 114, 157, 173, 175, 219, 226, 231, 235, 250] 0x4000884080000000000a0002000000000040020008000000060000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
