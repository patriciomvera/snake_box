import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f44087d)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe05b924c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x145e84286)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4d82302)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12d653278)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfadee25c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x165ec4298)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb4561234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11de34270)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xeb5cf252)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219431845) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x123896)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13a66d4d8)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x105e04262)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x181efc2a8)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 7 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 1 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 24 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c678c7)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1368bc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1288a0)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x10815f) (leaf 0x14c69128a)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xffdf83ee)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1736df2a0)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbd5732e4)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xca15422843) (leaf 0x125643484)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12c828)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15deb4294)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1428d4)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1338b6)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x2b7)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec4e89b)) (leaf 0x1021f43d875)) (.fork (.fork (leaf 0x820e41a829) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe2dbe37a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x148e8a288)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc8589310)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e8cc)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x16c6d129c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb8569236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xa611421803) (leaf 0x121e3c272)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xeedd63aa)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x149862)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x124898)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1418d2)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10960b414)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x188f0a2ac)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 62 [61, 64, 58] (by decide))⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc738e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1378be)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xe7dc8250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x122894)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x102dfe3fa)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x17aeee2a4)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc157b2f4)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12d8aa)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x161ebc296)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xdd5b3364)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x142e7e284)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10e615266)) (leaf 0x1ae33c63847)) (.fork (leaf 0x104177) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e895)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x111e1c436)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12781e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x144858)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc6d8623e)) (leaf 0x115197)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1696cb29a)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb6565234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11fe38270)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1566a5290)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xd5da4246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13b66f4dc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x107607262)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x185703604)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x117e2826c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe6dc6250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xce595242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1776e72a2)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf4de2258)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15eeb6294)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdc5b1360)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x141e7c284)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10d613266)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2bf)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc037e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x149e8c288)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xca58d240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x133e6027c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x16fed829e)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xba56d236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf0dda256)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd95ab248)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e675282)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x10a60d418)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x18c7112ae)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 25 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb255d2b8)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14785e)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd1d9c336)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x140850)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc357f23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13c8c8)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf8dea25a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c868)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xdf5b724c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x144e82286)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10fe18268)) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43a859) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2b44e88d)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11161b434)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe0dba24c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x146685286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11f88e)) (leaf 0x110197)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13d84a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d8ea)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11ee36270)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12a8a4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea19431845) (leaf 0x148860)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13ae6e4da)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x106605262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x184f022aa)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee39c6b8c7)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe65c5250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcd593242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x130830)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11d80a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xca13424845) (leaf 0x126645274)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf3de0258)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15e6b5294)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdbdb035e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14167b284)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10ce12266)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x2bb)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394568a5)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe35bf37c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x120890)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14f86e)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xb956b236)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122e3e272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12b8a6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x159eac292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd85a9248)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13de74282)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x109e0c416)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1578fe)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb155b2b4)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x129822)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x15069928c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd159b244)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13866927e)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1538f6)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e88c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1626bd296)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x12689c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x143856)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x134838)) (leaf 0x1a232463889)) (.fork (leaf 0x1021e43b869) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c5b897)) (leaf 0x1f61ec3583b)) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11361f26a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe25bd24e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc758730c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x130e5a27a)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14e86c)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11b806)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x10210418821) (leaf 0x1398c2)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee5d5254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1576a7290)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xd65a5348)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13be704de)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x108e0a264)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1568fc)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 61 [53, 29, 125] (by decide))⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 47 6 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728e3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x118e2a26c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe75c7250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xcf597242)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13766727e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1528f4)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc05792f0)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf5de4258)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xdcdb2362)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x14267d284)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10de14266)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc33837) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5b8b3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x115623444)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c1380)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1458da)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xcb58f240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13466127c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x150870)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124e42274)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf1ddc256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14a864)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12581a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f677282)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x10ae0e41a)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x2b3)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 14 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xb355f2bc)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x138840)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x152e9e28e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd2d9e33a)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1318b2)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1548f8)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12c651278)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12e82c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3298)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xdfdb824c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x145683286)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110619430)) (leaf 0x1d236464889)) (.fork (leaf 0x1021e434839) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc4087f)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe05b9370)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145e84506)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11f80e)) (leaf 0x10d197)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12de54278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x165ec4586)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xb4d62234)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e635270)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12a824)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1546a128e)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13ae6e280)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x105e04406)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1558fa)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678c7)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x116e2626c)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe5dc4250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x14c691520)) (leaf 0x1ee3d4798b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1005f93f0)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbdd742e6)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x125e44274)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12c8a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdbdb024a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x140e7a284)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10c611266)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x2b9)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec4f89b)) (leaf 0x1021fc3d877)) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe35bf24e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x148e8a512)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x120810)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x132e5e27c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12f8ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x16ced229c)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xb8d6a236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12263d272)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12b826)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1498e2)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xd7da8248)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d673282)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x109e0c264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15787e)) (leaf 0xf616c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 63 [64, 61, 59] (by decide))⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb0d5a2b2)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11a62d26e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe7dc838e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14fe9828c)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x153876)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11e80c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x161ebc576)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10e615428)) (leaf 0x19231c62889)) (.fork (leaf 0x1021e43b875) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 15 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f897)) (leaf 0x1f61ec3585b)) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13583a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12789e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc758723e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13065927a)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfc5f13e0)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1696cb594)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6d66234)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x139842)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xeddd4254)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x156ea6290)) (leaf 0x3e83f07c0f51c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xd5da4346)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be70280)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1328b4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x15687c)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 61 [53, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 47 5 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc6b8d3)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11862926c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe6dc638a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xced96242)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x136e664ca)) (leaf 0x1121dd))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x152874)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbfd782ee)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf55e3258)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdcdb224a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x141e7c4f6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10d613424)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x63e)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 38 4 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc5a8b3)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe45c124e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x149e8c516)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xcad8e240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x133e604be)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xff5f725e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1706d929e)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbbd702de)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf15db256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15b6af292)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd9dac248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13ee76282)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x10ae0e264)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x18ff1862e)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 25 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0xb2d5e2ba)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11c63126e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe9dcc252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1478de)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xd259d338)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1408d0)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x131832)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x154878)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x12be50278)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf95eb25a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c8e8)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xdf5b736c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x144e82502)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110619268)) (leaf 0x1b234464889)) (.fork (leaf 0x1021e434859) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f88f)) (leaf 0x1f61ec3985b)) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x111e1c268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe0dba372)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x146685508)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc658523e)) (leaf 0x114197)) (.fork (.fork (leaf 0xda14426845) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xfbdf025c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x168eca29a)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5d64234)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f637270)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xecdd2254)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1488e0)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13b66f280)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x106e06262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1857032aa)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 61 [57, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8d3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe65c5388)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcdd94242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1308b0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x176ee62a2)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xca15424845) (leaf 0x126e46274)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf45e1258)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdc5b124a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10ce12422)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x2bd)) (leaf 0xf61ac1d82b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b8a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe3dc024e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14968b514)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13365f4bc)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14f8ee)) (leaf 0x7506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb9d6c236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf05d9256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xd8daa248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13de744e6)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10a60d264)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x18bf102ae)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb1d5c2b6)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b62f26e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1298a2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x150e9a28c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc2d7e23c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13c848)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1626bd578)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xdedb624c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x144681286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1348b8)) (leaf 0x1b232463889)) (.fork (leaf 0x1021e43b859) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14227c4e89b)) (leaf 0x104a07)) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe2dbe24e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x148689510)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc7d8830e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13165b27a)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14e8ec)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb7d68236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12163b272)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee5d53a8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x157ea8290)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x124818)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141852)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13783e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe75c738c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x122814)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x102dfe260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a6ed2a4)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce12423843) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12d82a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1616bb296)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xdd5b324a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14267d4f8)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10de14426)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63cc5d8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13683c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x128820)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14be9028a)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xcbd9031e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xffdf825e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1508f0)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbcd722e2)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xca13422843) (leaf 0x125643274)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14a8e4)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12589a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x133836)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x2b5)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x11a804)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1388c0)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xeadce252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15369f28e)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x123816)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a66d280)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x105603262)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1816fb2a8)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc4581300)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xd212422809) (leaf 0x12ce52278)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12e8ac)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3584)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdfdb836e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x145683504)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x110e1a268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb61768bc0882b0bb45df44138ed21d442dd877287ff1d541ff441187ea1972207c78d077a0f321ffc5ef0cb90ff633f87a485db2eec1768bbc87f715a42b3828287eb18f41fa43f98b2a207c2cd43f78aca158c141420f841e0a0a1fac63b0505069e0d3878c87e71d3c3a987a487e31994415865e84e709cc14c43ef8c820a0a1f5c55f0f310fa617683fe87cf14543ca4093812611fc3c74225844a1e421a5c34b0f310f8e3c6814f07720d0a1efc65d04ce198a1ecc78f0eb215ca1ebc78f028608021eac5ed0cb90f360d0878c879300243b387150ea21dca1e3c6131046185a1e2c6d50dae0a0a1dfc2c1057a19741d8c7550f310e9e35686b30f490e9626487868747042c086828487431e3c10087e103f90e6e15f82bb05010e3e15082a705090e365ed8bea86930d2452b438b869229521c4c34914a50e1e1a48a50870b0d2452742f185e225b21c1c2f112d50e06178896886ff0bc44b3437d85e22592191c32312bd0dee191895c86f30c8c4ad4377864625621b7c32312ad0c9e193894086d70c9c49f4365864e24f21b1c32712750d86193893886bf002c498435d868223621adc34111ad0d661a088d486af0d044694355865222da198c331114d0d4e19888a486670ccc44c43458666225a192c889068a0c9443d4351868a21da1a7c7850901014e3c18052869b175c3ca434b8eaa17bc378410182021e221a4ca4b000229321a1c19d0f19040e3c480fd0076040a19ac28d00ae0a52197c78b0a7a201429d432d915e22c4044c46d01121e4a193c935058a24da191c95312aa05463c681510a3a1e3a183c9430fb62512180c96f12e205f60be878c85e3258417389628183128c060879081e7248448f88f30faa23d2075c90901d6242a005c00b12362424485816500160cfc1a0891b01e6232446c88eb00160d04194891b01e62474480890311e623d447388d70692231a0b2c8dd0fa2237a079c90b121222fc3e588c080170d2c079834111b60cfc4668335117a0cc4456816506020c1c191832705e2002c5f48be71079002e005884a85e30bc442c4327865a218a191c32710e10c1e191888086030c044484165865e227a079c341067e0ca4198833311de23c446e88df11b2232446588bf118222e4453889901e60c94183887910f621d4434816510cd03ce4448883110a03cc1a1434b86820cfc1948905120e23cc47a834711d623644658349916e22bc3e288b0868f23d447988dd0f9e237a1a2c34510ca0a7c4334345860e21a21a1c4d10f110d0646782c911a10cfe194833511750ca619f834106520c94183888b111a221443c887b10ea21a40b1886686830ccc44d433f866222a219ac33506660cbc44e4335866222aa199c89300062252198c8a10586228a197c3010652223a180c323060221fa191c327064621ba193c32d064e2182196c32d065e2f9c5f2883a865f002c424432d85e2215a194c301064a21f2180c323060221b2191c3270646217a193c32706522f945f188388653002c423432785e22152192c301060e21aa180c32306022172191c323064a2f8c5f08836864b002c422432385e2214a183c30110b60c1c1918bdf17ba20ca191c00b10810c1e178884e86030c041838be117be20d2183c00b10850c0642882f18f062132005c77f107d0026004880300150bbe004880100150bb600487ff00150bae00487fd00150ba600487f90015001e00487ef0015001600287b5000d0b9e00287b3000d0b2600287b1000d000e00287af000d000600087ad00050b1600087ab00050b0e00087a900050a7e00087a700050a663c287810f410a163c1877f0f3d0a0e3c087850f390a063bf87830f3509fe005877d001109f6005877b001109ee0058779001109e60058775001109de3b8800a84eb1b1c00542738bfa001a136c5fb000d09a62fc800684cf17dc00342658bea001a130c5f3000d097e2e6800284af172400142558b8e000a129c5c5001509462918006849b1414001423f8922001a111c48f000d087e2468006843b122c003420f88c6000a0fac459000d077e22b800683531154003419b887e000a0ccc43d0005062621d8002830f10e400141758866000a0b2c4310005058e217800282c3001c216800482bf001c215800482bb001c214800482b7001c213800482b3001c212800482af001c211800482ab000c210800082a7000c20e8000827b000c20d80008273000c20c8000826f000c20b8000826b1054004413188220022097c3f9001104761fb800882370f240044105878a002206ac32900110346193800881970c8c00440c985060012056c281000902a613e8004814b09ec00240a3849a0022050c1650009027e0b18004813b0584002409b82be001204cc15d0009025e0ad8004812b0564002408b82ae001203bc155000901c60a9800480df0294002406d81460012035c0a1000901a604f800480cf0274002406581360012031c0990009018604b800480bf0254002405d80d2001202dc06700090166032800480af018c002404580c2001201fc05f000900f602d800480770164002402380ae0012010c0210001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d00560028015000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd5e2698a4486a70e1c1a9832914690d4e2698a4286a30d441c080b112960de21a8c17712ed0d161a2837f06ee0d8c4a4434582ee25d2180c35706be0c041a9834506a21102224c449006e1e1a295c6cf0f2911965ca8717172d0c2e597830b16590b0e161809108c904a61628179029204a224ac0010c0217ac2e7447d840a04cc23e846c891b0a7c24a441f858a107a22bc2c308c91156246879888271bfc380845708a900260048412898b09042e0418f8f0e131440483a4831b1e2c0c687d9031d0fe61fc8790814f0b2405345298aea1e3a293c53f0f150b3616687928a4b00042e745238dc21e5206fc0df0f0d147e26287868a3b165c3c845158b261e421e4c6b707910d3e049834e8a2305443c2851e84b3000412c432b858a04a2165c2cb0f250b3e167879285a70b4c3c942e985d20caa168c2d10f2501ce161807281b303643c340db81b61e1a06ec0dd0f0d038607087868a1f0a7c01241a383461e320b3c2e702cd067e0cf878c8327064c3c5450b831a1e2a0c8c1910f150e661cc8796849f0b1428541fb83f61e3a0fec1fd0f1d07e60fc878e800f001c12741ff83fe1e3a284c6e30f29141e37287948a0b14f43c545018a6e1e2a27fc6e70f2913ee394879889f31cb43cc44f78e4a1e62272c5990f21138e397879889c31cac3cc44df8e4e1e6207fc0ff0f1103f607e878889bb13843c444db89ca1e2226cc4db0f111356271878887b313743c4436589be1e221acc5950f210cce2c8879081630d9405889291256248448f80f306b202c449480f3123e248449584f10f12242c48788f90666237406088de86b31e1c0898909121e23e4199816591ba02e446f40b187b20d64485890902ca0d6448484d507b202c419988fb11c20d5c1af830106a60d14220835110e61eec43a44d586b224241ec878711ea23e4058833282cb23cc47c8165066502c646e80b111bd132e58484311615062e0c5878a898f02f405d8280896f1e340bc81490685114e1cc879688831354443435986b2244a1aec35d17610f9e1ae8bae87b30d6448a4301860222ca1afc4c711850d56019805d051d0aa655c82a91575067616182bf03390d1e4fa857913ed0d0658486731615029614680a5051d0cfe1cd830505f90cb60028284865328c41208a2e864f280c50289f513ee27a43f689e0864715cc3c743078f0e036c3e680d884970a543dc829080a301442298788834b06943c640e38f0e038c3dc80de848b1e3c23d83d884830904122824b0f1909162de878884831e4412082450f1e16fc3c442f188f6136a09dc0c5087903ae16f86730f25039e14f8440818b04ec1f3878a80170c1c26c82f106460cc44a8832706aa0cb40058329067e0d04498891f126623741a380e711be2374490891f115e22c406284b70f0d039e45b88cb01d6237c46e8921123e22fc46080e709961e22075c8d9118e235c476890101d6245a196c32d11ce0d7c07988fc86ab0d7c079835512022464005893289b305dc4bd4307931e263426c897d060e25fa26cc331129a0dec1c1836b82ee25e2198c36b09b20d6448c833106aa240a26cc92f06b2244c484890b125a24843eb891e86b30cc447f88fd068e0cce19288e286630c9419688e8864b0d6426c84f706620ccc26a832489ef0c0445a44d9898e231226ac4d50f12220c229888489ab220c028888489a728f40038a3e89a329dc0028a78863b13443c48b39063a2cea268cb390d822cea1d9c3b30f2a2e343888b8e87671e2c5c683b3171d0d763ca8bad07ba2eaa177cbcb05de2f321adcbd300122f521aac32d11da0d74263833f11910cb61ad832d06020d52196c4c7118d0c06457832d0f0e021c458417792de05dc4b783010f2214c44b841778f1625c40bb8796899f29a42f88a6a899b020c03f87930d3a1e1a0fbc1f70f1d13263c681af00860f32263c8bf012623020d0c91f1242140c27e8298833b01f403940778f1a067403b81a089870a64164828489831e64317848c892b1254222844089670ae41578284896300cc15c828e88bf1e3c0a3845e89471e6439288290e590806100878e89330f743ca44938a721e2a0bec17d0a621e421eec74307ba1e6210ec78909be0874248c4eb0531123e0e381c90501123639f86c90e5d122e2d682330f1512061ce83a90f4511fe2f7866688fb1f1c0f444758f1605bc3c5813303560642236c205026607aa235c0df01ca16a401a878a88d30e8c142803101c9119e1f0820903cd11960e4807288c708140e3812b03d50cf6057878880a301443c6433b867a0cec14043ab873e0eac3d1421d8f12137c10e84da88c30e3c14742738cce09cc32e445f840a07fa22ec2070509116e04280da88b308a411b859288af13fc28087a488ab1c1438086ff0e060a6427c84fb0f4910fe5bc870716f510f60f287c303d110ee2a3854b0f4910e603b828487df190c1f744378f2214b42b38592886b1e442db855f0b2d10ce2d4859288631a0c33e8298885f1f7c0d1442d87ea1c92215c9ab138110a64fa820b13ed109e35c8694884b201c27244238eaa18ec2f6866710161982210c6f510461be220fc5110a1510763aa83c50de90bae5ce82eb173d09ce10f8272882317bc3aa8410820f041c3c4441b8e52207c3974093812611f43c4441995ba2bc220bcb4505d22d1a20acbb70829)) (q (ReplayFast.packedGroup 6 0x1512175c46505d50e2e232838a8b0313bc2c0457f89de15fa1c3c30b070d0e261858b2b071119562778b568ca713bc5ac449d893a127c141414d829a0caa328c18b008a0642112c7910fa60892327c4291405193607087b701bd052e1dc814b068513ee39f84fa8a4f02a414244938f16149c40a84928c93067c3f281a6855f2ae41578aba8c8f1e642af875909ed19162af878e89372484278891e82cb237446f816509361e1a2c8c7910abe1e4421a85b710321642283c6c902fa141a320c30106b6264c18f463385460a943d146318c061ac434a462b8f0e03743e180e08c4f112c22180e68c471e5c1d6816f0731188603f820703d5187e3c380350622116a30bc14f034912ae3c8835909ca12a41fd4383934a06cc2a3878a80170d6c1c186171322184c255800a8c2f0d440054613836625f2277cb510a562d4a1adc943018a2512180c4ef060211241ad44ef8f160d6c01c830086270c4c3c344ab866202c2253c9210226247a134c4a709560a0a130c26904c2199a132c26d04ca199a0d4c4dd03521362276c4ed09de1e92306c7890532113c10e40418f1213a423784dc804f009c020850e8c1317bc37e427184e20962189c3130d461e4a27dc6c909f515de23d857680eb023403a460789ea037a2ffc7590bfb11ec32e4345934a07044d3432593ea15ec4fb40f3864a03cc1a245fb824a001a2fcca99155917de4d28543134d00fe06f803f01b506ce4d281b3134d11de23b82828beb2d845b745f39396274a2bec9f50afa27da2f8c08f014d17ae021819e824f199c10f865c8247248448f8123024e0a122f1cb01162901d603a80728b4b29641358a5a8a0b01342d241f58a0207d428245df81d60a122eec9d313d1176626d880b06c9175e3c484e908e213721a6c0b3016a0a02135c34d04d61e4a2eac717077a183a2e7c5d5092917361d68035051907f60fd87df03f9172e19988190a39172623784e909cd171e297852d050500a6014845a82d30a0424781688b8b090404984d88b83052c1954169825a05a419545bf8a5a107a2dec04500b203822dcc281091e04a20bec7030e0a0a620bdc17b02de1e2c0be84328b671e342d683e2811302243c3442f8f1606bc019818c879b1e3421783cc87bb0f6c1ee84de8b5f02d42cf445b8f0e08c422d45ad847209243d145a18b6a16841fc45ab84ba09622d2c029016a05b4287417182d605c41994457835606bc142407980f2115a1eec3dd0f29168e11982270869167e015817f0a1d166e36886d30505166636885e90a49165e34f83130f250e065aa8b31070116565868b1e8a8b121457f454195ca2bfa29fcae515f114f655f8ad48a772a5455444d1952a2aba1c2c38509a114e64fd8a0e8a6f27ec50a453586de2792299c9cf13c914c64e789ea863f0c7c4e0417782ee2672290c9831339134e0bb8996899f260c4cb44c3891215145874489890a150457d4485890a14fc573448586c614f456b436386a614ec56043538652134c5554329890a0d4c1b1832914c112162678a9686a712141a98539144d12162208537142111061be853513f90df61b7853313cd0dbe1b7853113a10dbe18f844113850c7e18f837d13590c7e0bb836f133105de1ae81771309009614f804b00490ae635f831e855f0ae430e8625055e130a1e1c6c509110ece38c8520871b1d842ee437b8ede12121b0c76d0d4d01561e18054864b0c941bd4345864a243c1a283b3124d0d761928361071a2442175c2eb06b9164e5ba8b828b1b2ddc5c0458596ea2e022c0cb5b16d515fe5ad8b688af32ca41c44575960a2c6a2b9cb051631159656e8af28abb2adc5654559956e2b321a4ca1b0691155650e83488aa727cc503455193e2281a2a7c9f3141115364e489da8017002c4dc4383801626da1bdc90f06c10c961bd832511c90dee47088fa85df2f0c177436b97862f1a058c0b113410d46058899e801702c400589a286630d444c340b18a9a0dac1c1837b01620cc44a7454d86a2262a20bc35113110bbe5e282ee85db2ee4176435d97520d721f3cba707cd0bae5c482ea87172e1c1c54389966e0e221c3cb35070d0c765998417063a2cfa20bc4171695151657b854195c614fe569853d957a14ee55384d3899e2a4a1bfca6706fd0de6532837886ef298c1bb44d194be0d8a267c32909a6134452e84cf14d913462688a7a89a72a145434349945a0d221afca2b06bd0d5e5148356870b28941a943298a720e142698a23065228ca269c4d3148114e6506853793f214d64f18533939a14c64df844193520df64ca836f82ee26021b0c925068905de1d9817706fa0dbc4a3892306c105de0bb8972876724341c6c8e111ed0c0643a830086b721cc18042ef871a0d6c1778bd086b70d6c5ec438d871a0ecc1778bce87670d6c5eb42eb85d62e6c1d98b9285d70bac5d1438b87162e641d98b9087170bac5d0438987120c745a14389882e2d3a1c3c387063a2d021c3c41716990e061c0831d16790e0620b8b4886ff0dfc1c084cf14e90e062688a8286ff2a14547437986f20dfc2678a7286ff13445404379950a2a321bbc37706f2133c538437989a229fa1bbca8515150d8e1b18377099e29ba1bbc4d114f90d8e5428a8886930d241b1832914750d8e2698a4886bf0e2c1af832914710d7e2698a4686af0e241ab8329146d) (ReplayFast.packedGroup 6 0x1e2424b86bd0bae18321b1c3090b990d4e2b082c101720d4c29e864f06c5117e21489de83d31e2c0998193013a07a20a3c78f028e1e3c102845f0b8a07ea39bca01139614ca385c70b0e6b1cfc04287928a6f14dc1ab41eb813a07aa327c6bb154918b65d9875f17690b0656782c1159e18b456842c18f260b0456842218482088428e421b8436085c1424561937607344de41cf8f1e27844f6864e839b073c3c88561039a1e3a019c033051d1cc634d8b708e5f180430182828d3f0c4434f447d88fa1cb2224c539070900e622480390f151cb622e8285010607aa310c2310c41103640f840d0f211cae09981948e5310243c846b3863202bc17e4635850618d429245798c7e18dc31486b305f90d7622e820082cb02e41ae85788173237446f816501721e22384c9d513d21c22393c38715611c9604287868e470e3c109863286bb0d74079849b121519a623d86688e432ae42598aba8e3f0d5c4ff8a1289df2ae42778aba8e3b02741424225838a0892034c2cd00d20b4a18ec6ef063a0d6c2d2830109862c8a1abc6ef06ad0e16377838486bf1bbc1af45558dde15521a4c6ef06910d4e377835286c71bbc1b144ed8e6613b238dc49909c51c6618887928e1b02f4024850e8be71e643b5863709ed0c9e5018327068e17ca385c4990e82078a2a4c9a50a92269a312cab90c4a2aea384c42913fd1bce378882d0de51c0e12084d88e03001414c46ff80fe03922f8c07f0be11a363b5868c8413082410187a28df308cc27246f78f1e08140a3867281c71e1c08580e28203146c12740cd8f3218fc27b404b8f120c64025850f019a0402377ca210466287a058c0b11326266a27ac4990e7e0b3a279c4f309ea0a620a6c1c706720532376c0850462078c375c7eb03c109be23d81a884b309bc12c46e78f0e0c4401a83068d971e340b783428cab12942548282836306c40d687a280cf0a1422e808300bf019c037805f014d167624b859c87ab18ec1ea465386822c421fec67707f9160636c87948aff27d410b89f685a31e4c16887c705a5154e2db83328a9f154c2a789f513ee27b44f087ed13bd101e1fc8359080e1e621c4c3890b010dde1c4857e86af0d5c1bb435186a226ca058c0b11369160632985808c8b194c5b3437f863a2c34591437986f216941bf8aa28b630de454f438786f22a7218ec31d0ca908de5938386846708cc3c582370b621e1a257c0b9095e1e22283c5070f29090e1218644829705e40a544fb89f61e622e7c6cb0b9d166631d85988b4316843c844ef8c3a12cc31284ee8b830ce42e046498c921e322e5c5cb0f21176e13587810bb50e0e1c189a68a43105c29046e58eaa138a371c75909c11b8619b833905011b7e39f879884e30cdc13846dd964a0e1a060c6290f3102e605c80c10f0d0c2e185857e8d8f0acc15b87a280c71b1c1a0879280bf017c03181e681c71e1c03f80e28db72c44367c65516420c7221dc9a50876269a0e1c9a50386269a0fec1fd0f1d01be034806f03cd019e033806b03cd17c600e801b002a11742f846c796120b945854117803a006c490891f0246045c3c3849b0f111b162db878889171e4424586c186b2207428a42b795720adc55d42b395760acc55c428985122ae235dcab90fee2aea2cac59507011ade311878c83271e2c0c987bd03211ace18187928d5f1e44199881109c913f608984fd0f0d193632687868d5b02b414246a78f1e277c1a386a393d227fa2bcc78711ea15e231cc02f035e06522f8c3a30be11176102845c81b31e1c01a823101b100a63c383050f0e02d401446358c6a18e4141469f80560a32193ca05064e277c4f444558eaa115234ec44501cd15f6192857d05310a4614887f1051d0d56052835505091a6e3298b648d2f1e2c0b9818a8d270ef41a140ff81fa1f3407f45c182f21702328c6b10cb910e60c8865108711a462ab855f0d2110ce3c885c708650c8e2db832289ff13fc3ca46918d0e1e3a22cc5a9025a1e2a044c5c708b1021e043808883171e2c1d6818a8d1f046c3d146658cca1e3227fc523102a13fa346c55f0eae1cc20c5c03503151a2601884608d0f04ac102843c8d0b00c4315467f8e821cc2339c78f03fe1f240fd41a38f1a068c3df81a48ce304b411881e28cdf09ac2e982cc8cdb08dc0f1466b856a0c44018828e820b011401181a281ab035408287a28c8b1e4412082470c8a172a23fc6b108fd19960218663848e0d0a12fc793059e0b4c03e825d0501083e04182ce8333066412f820e8cb72a945628a910a7513a63ab84f6892313a4248450b8316025c285409983c602640f3465984c60a52195c10f02221e8a0a0c12b02820caa2bcc0f306ba129c48444ef85ce0a62198c35b13261e343c5897f03660cc44cd89ae86170c2c2bc438189de0c2c1c0431d86160c7220bc35b082d0e162d2838486530d6c2d2830106522aba1bbc5a506ed11061ad8301088228521bcc5a506f10d461ad83508caf0d6c198417786020d6c0bb40b186b602c2242c3010b4a0d6c2428af886a70d6c2d2830106a514d61ad83010a690df61ad830106f9122618085a506b612221b1c30106b616941b18ad489a70c041ad84d28a9b0c041ad8441141d0c7e1ad8301063d0d761ad830106b903ce1ad830101e50dbe1ad830106de27aa2a2c00b0a9911961ad85a50602))) (q (q (ReplayFast.packedGroup 6 0x1ac41ff47c996261b3a14bc263052d19fe2ab867e856b0b8c240407180e2025c32442b188661e1a156c205040e0ac415682b505090dd61ba86728ac301341e644958ac20a120a2c78d08ae0a140a281a287df0f1414183ef09291f1e21782848f8b1e1c0d5845707460204326455583561552311c3bd0c4515560a181a4896f1e340b783bd0aa90dbe1dc8622864f1e341de804f096d073e4e981cf13de0c9a098c165082e266c3bb89d506de04c41ab47bb86720cdc1a6476d8f1e123c22e87ba870b0df43b640fd93c20e12048c789012203f2386c31b062e06c21a2c70d05010c4e3c4890b094e134a186c30d062506e64d289a70f1a0d140dc44e98f32157c27447c380e2025c0d146e78f321d542f94555835e011c1e64537857a033222fc787010a08c4373442b91ea1e1c3c4890b094e0de21abc165082e266c3bb84cf085615544e5837d06ae117c29b47bd818a19b2251c799078a128a16ac2dd05a904061e28100848b05441224219848208622cec5b70abe1672379c1cd038a10ca317c78704621bca286c62f0a190a9e20c857284230a8415382108f7702340fe47b9836206923dbc5f70a920a62108c215042112de12384b68f6b195c3bb8993133519b6119866c8c67125c47a42958c66120414a405f88ba017c14244a38eaa128a1ecc4d510260f623d7c5a90f5d16762d4859c8f671e1c24e84328dc71e642af86e287c7027c140804d07c51ec63cf840508aa1e523d7c49d0a2906e60dc82848dd7090411e87ac840308e410041b7836e06d60da87a28cdb1bac33644558f3218a422a409b813607823d6c5a9092e0fe23d0c24707c5027e0bf87a0812b025404f81a2843305441a142158432085414247ab8e1e1e92289cb85071514263ca85130e0a142202fc07f00bd189e31382828f53039411684808f4f053c0fb46a393a61a8c3a842f18b6e0bc23d0c179050116be02685ae89cb145440984e486bf27fc1af479f88161e5a0e9c53302ca074a2bbc78f0eba15da294c47b0a511e7656385648e9b23cc3c3878912121d3424d879b88920d1c1bc43f787ee0934122453586f214d41a384488f0b06ac0c9418b8f1608c40c542ef8006086a176c2ed05dd1dfe02885d48ef712640f2476d8a6e1dfc1ab4427895a109a39ecb11046d08963c8823d04490c9619281a08d1b16c45584561805e0632286c73f0d1905ce0b985608a17142c142424f8a1a093a05ec755017913ce49084f3123d1cee07984ce8e472b1c348470995ea14fa379c0350612036a35dc3db010a079a346c6c90d1918363ae85ef0de515564e589d30a621dea1bcc9cb06fa112422f838485630824158876c84231c8c1088632809702d4025404180821e221b5c55506f10d261a4837885db0bb41b545658c1a1592353c60d15dd1a463068aec86a30d4439e40b181621cf21afca1906bd175e4d8873a8aa7154c3c8446b846611aa2dfc1cd0d21088625782208297052c3c6455b8ab61b3428d85be80a70144029413182621a9a2bbc51b0645048e490891f0d76048a191c78f08f60c8a2a6c75d0a3615da161c07d05850e162a6838482db05b42eb413182621c223b6c76d08b9110657a8afc86af11041ab422782fa1bea112c791044e0892261c187050508763c48491098608723c1c42b0a610cc6198873a8e872b143a141318efe27fa097c131025e1e8a3c0c30305f904664908119123d1dbe490891f0ede048a2a9c6550aa51dfe1a389e08a7314e41c246bb800a13ca07ec24701f918963228b708a7311bc29c431d95722aec312831c83a725fc3c5878d132606cc0e9465b8e861aec32d46c58efa02bc362477d895e02dc199477b8d4e10a44ff4217842e059a3bcca1706bd051e37b81468d5b01743564777935e1cea3bac2a10cb11dce17c8b1c8ee32b0c3a1476f85ce13ca3b6c2ab0411074e267842a83a307440e982808ecf08e400347638fd607e20f2c1e50fb2079a3b0c42b13a911be2158532808311bc020453d8a7613bc29e475b95362ab23abcafd0e6f2b0c3a18ae88afb086c002857c8d4f27544ef86a713d21cda3a9cafd0db51d4650983568e9b23cc3c387891212126c29a474b852a1ef414940ab809202ac2cf47498caa0a0c3a3c45101cd143e015850e8e8b14ec29e46ef86120a3207fc0ff0f1119063c486bd08f6137230ac08f050917962f2861d0c21174e12081fe8b4b01b41424201840608022b0c12d0299136e2e9859883d308cc2d481e88083057c0ae849109b6201c020421b93ea086c4fb44c39016136a20ac17d0df610842f2851905310f9e28c842087030b2414c435b8c2a201c30c431d8c3a0a62160c3e7082902e6160856101720c72180c2c10172158437783810b4a0c041ad84c3163d18b62b080b90c8114f6160853c8653158405c86ef0651110605c856108811596160856488330b0420c4177817205da242c2c10172158437784848a6b02e42b0853486fb02e42b0837c89130b042b080b90dde1222269c0b909a5153605c85610a990c7e05c8561063d03ce05c80f288571584215436f8ac202e41b745458ac21512005c561001627244ee44658582158405c86ef08c90bb631682ec882b18b420a474385822b6239ec561138d1cee2b089c48c1b0b0456d4425884a137205ec5ef0df5009601680bd0049175e016870c8b8b) (ReplayFast.packedGroup 6 0x1c6a089c6c90dcd037e3c3811301bd110e2058409066510862f085d10c69104e4f68a0287f304642be43e38b8e167213bc54904ed0f762af84f887af126439a82cc83f3050c0d581f887a70b5c13182ca83bf077c30c43d1818a04b428043cb873601ea127c517049d0f2658482db16150c1e150830687871e642b386e687771c5c1a143b58bb21e221d9c2630e950e3610283d6829701440a5438183761e8a1bdc04505250d8617082ca86471e3c2af8322869f091c0a78648867709ac3ca817d0d92148a183c26305250bfe16c81b080931e340bf80490f410bc63c486bd05e10a3e2f386750ccd07e63c681a50f82069a030c06100d607e213bc5f7070206e213ac2830bd218d2132c4cb0006177a129c78b02de062a0fdc3b507761e8a0e8c31705fe0bf20cec3ad006a02920c3c499079613e20bac0eb0595058e049847b03f504fe3aa865c80db18dc3588603067601b43cb840b0d2901b6345806c81cf1f74157406d80da1b243ca406d8f2e10243c6833b0c0601b43cb8139026e1ac43aa8637027a1e443ca867f01ce11443a48039051e1e3c13a813f06c21e5a09fc2fb02e9039e31b87550f221e343ca867f0676180c03687970b2e1ac414f878902c6014402187bf01ce00e4147878f07fe09d43c380af0c560d843c98405027e021420d82f90fb1058e3c68795030e01b40b1844d04a5061e3c486370676180c036879707a61e3c1ff82470eaa1e443ca867f01ce09d43c382f501fd060e03081fc82eb18dc3aa87910f2a01b43cb8793080a187c20d878b04ee1ccc132406d8f2e01b4204879080db1e5430187970a5e1e2c1d6878d02de18dc0c385ef0d62175419d840508a614ac1e8842f0eaa13dc2c383c9083609dc24c85830c8e1e3c0c182f902ea165c14f84c109e601b4326845d03ca021c26683a508ae0a1420981330286059c0d183670f121bec38984ec827f02bc3c7826304ba07440ce835d050204fc1d1428f8f22165c36082f10916143425e83070e4a1e4a13ac0390f22165c22284bd0f1614541d6816f039a0294147818d080a100420182ad08ae106c266877a84cb0cec30180e708861e5436487910bde1ac43aa8637027a04dc28f847f0cba09d41f186a90d560dec1c6834f001216843d2870f0e26186c13285db05310d863ca840508a9094e31b87970eaa1b241b0879707a6094a1b0c40509c5094e39f82770d921e243c6878f048e1e4419d85ef0d621d5431b81370272147c23f865d02fa09d41a78483090e0f0c1b083b30b860f8c12985a90f1605bc3d086fb08421c5c24842538d921e3c3c4878d07f20f7412984c50e2a1bf4128851087bb124c0b787a10df6108438b821887a71e4431b8795080a13620fbc76303ed060e0e6818287a31d54216881b09ed0cee25a879108121e5a0f1c6cf03971c24589418387a613da036c7870f261dac31b84b50c62165c30185ef0d621d5414f813d026e171c0c3878d0f161e5c0b785d505f6060c3ca852b0f0e1e4c33f808508b608c4017806d0a5619fc11881cd0abe1e3c27984e307a2072a036c3dd09ee14dc19d83d3013201b20c1c4530f2a1b2433f845b0462060c0f181cd080a13da0f1c08503c61c2c1ed84e289e708c43c984990ce20e6c36542138f16171c280411584260452004c7150d860022111c78d0772185a010c18d00420f320aec15f02ba129c2798788843f088c10f83d887ff024c1ff435186a22694058865712fe25f43f489a687c71e4c3c383110d490e162d387c680db01b43c3401180221db21abc38506ad0c7e1f1878c82630c7c0984101827204021a2c09f068907a62d381e88f5b1ebc3c8433d8d620cf21b7c36f0f2d1e863d0878c8aab15543c6420184021e3a178c2f10f111b963d6879089bf1e6427c882b09bd106e20d87988c47188c3cb43d987b21e22360c6c10f21139627287908bbf177c584442d8dca1e620aac13d02aa1e643aa842c8fc310143cb47df803200540dc47dd803e006c0dc47db8f1e123c1ae467189321d0439a8670846f08dc5888b1306822b8429f45db8bb614223ecc499059901ee03d87928faf1b2437242b585b60ad2130c261053117f63ae85fc8a6b0b9c26544ed8e7213b20e5c1cb0f2507460e8848f0a691c760d2803d0e391f563aa866683970f6c0e586cb8f26021416682cf013202a402f44c396121b6a248c1510d950276248809c849b0934261433d8d7e1af419e82fc8b4b169406f423d847a090412384ab0f111f4e10281ab02cd177e58580630bbd1f4607581b88f9f10243c844d58f12124414c847109a91f1e2d481e90f8d19662ab874109f119363c982630cb202b605682d080f70974166406d8f260c1403d87cd0c9a0b3c03685268f9b1e4c182807b0599096e12d8258841f1e4c1f082e1041d1c4612e827084770eb4148411584760454003403d834a00f41a146b38fc6067a2cdc4af09420bf2273c3050d6513662cd87988227136408984e686bb0d743c746e38f321dac31b859b8dc620bc32345958b361e6229ac4e90f1d147e35887550bde18dc093426784ce09b43084211871e0844186c08303c9078624c83db09f1063e3888794813b063c1d2851f010e0c34166408b80e2078404e808b0c910c9629a8325089112163648794860312142ca83010f970d0457040dd8f0e00c408680dc87ff)) (q (ReplayFast.packedGroup 6 0x264c1c046e78d9e1b9a34dc1b90a71194618c8780832308cc2d481908b3b23cc3c3878912121a6a1fcc8f30ca21e1a0adc9cb11e61244237815b0f0d0c962ce8ae882b70c940ad83f88d3b1b24274469b89360d4a32ecb630cb1196e29c87448233046428184c0871716341c5464595220d4a2bfc43f0ca506860d084208a7b1b6c3e480630a7a14fa0b0c1610afd0fe64e5844907f203f231cc7990eb218a4270462786fe02e43ef85de88f31d6423c45ff934a269c0e181b9037a0b5a1c0c38102c91786237863904490ad658482b516150b76134862685af0b5c16e87a2837f177c0df81b48adf15b42b7865c87170bac1c544838bde17821c0c613090506d61c08003036905de079861302ed0a86150879488ef1af423b84108aeb2d842ba438795220e1a06ac2e301a906d65848b0b0bbe0b8c16d81b4891317a42ff438b85da2df41c582c08173122458980b886ff2c441bf45d79336175a2c6c6450b1919663228b728ca71a6c2c645758d362dca2a8cb03162d153e58085748a8b15142a8400b8016153a31fc5450a9d0bae5d282ea85832e94160458f8ed61e622c5c1c70cb1155e2c5858e898b131414145218ca61e6224fc63f0f3100460068010882f127c34e422f857616aa0fbc1f70f1d05ae0b5879082a708bc290410182a60402117c165082d047e15f87cc800f06b41178239023e001a205c7dd04c90a86150879682ef05dc3bb42a1881610143cc85570e82196c26f429785420a5a0c7c18f073111e623c865c811b02341ae46e782ae1302073c5f701cd0ece18183b28d3b14bc34e431391ea0c4a327c64f089119ee2fb85490cf5140e4908503123d167654d8aad0b39082e0af801f0edd05864fb820b13e9007e00f801d0e41055e0ab81590639057e0af816106391b3e00a80170e411b3654886168cf71c040dc40a181421e22091c7dd0245174647a849108de1742106c78b12fa17dc33d4007841a001a361c53b15d118c64cd86308b1f163c0aa85c68d771e7c204851c86f701741bd45c5848e1712353c7970d4e155c202879881231e24263809105011ace57087228d571dc42d846a996120b8c58546179532185a353c79f0f2a1a9c20287968d4f1e643a086c909bd0e065848b0b09820b8c16d83808d4b1d843c14227824e089a30dc9d30c35185e30786168d471e5c370836e884b01f404f41078f321b24212408f8f12023c085810681cf10842248a910e8a039c1a946938f1e091c3d345398f1e278421485388d2310a435141cb88521c7a0c1c1cb0d9d01ae03581828c73045c0dc4347868e272c0e745fd82de18e22f0c6bd0bf9134654d84d0839717840e5426f8f121ad425680a18b6e09ba04dc0a101350966140839b04b118563c7861506b906060c0878c885f1e2c0b783ad085d1a2e3cc83f509b1191e3cc863b0c8d19fe24b817b0f1919ee39d846e861b081c186464f84ee11ba30bc7230c2e193c556413f86ba024c09f445b8f0e0c1422d46698d921e520b2c1650bae264c24845238a461e32331c9930e75196e36487e10f3118fe31f842c8cb30f4409446518f122424328465387ea10b2328c49b09a518c63bb861301e508962378613084105ae0b582248c5b19ec14c462b93be11ba30dc9e906bd03ce07985d713261cea2d0c4170ec216844be44cf8a8a133a0bbc5ed02ed185e56486908b632b2435345659592159225ac5b10969183e2d88ab2870f0e1c25a453394021d421a8c35113ad02c605889d68a6302c44ec400b8162002a290c62d0a6110863168532882f18b44ea416582ca14821abc165082d03ce07985208563108414140bf817e0ac213ac72f04e9004600a8010826304c41ab44cd899a1e320a2c1450f19158e3eb879881ff03fc3c4411382261e621c6c38d0f1d0d3e1a7878c884b19643cc43d78e7e0f5a080c56302010b0e05d82c286cb10943c440f980a2090407c83648037006c3c6424f8d9a093a301c2bb00f5133e2a784cf069117b6079841688271e3c4f0842908250d1e3c789df068e104a1bec5ef0fa90ac63c880af095e0ac207ec37d01f90b0e15f82c28bd710243cf86ae81231e2418c80908bcf10143cb40fd8f3603f2048c789009e02422bfc57f04c90cb608b8119065a06822f0c5410ca5176e1dc86f08bb317343c5455985ca0b2a0e0c78d038217621e0c78d0782053c2ac8247009e1aca2ecc78d048e17aa285c78b04c60eb428545d1885211220e5cae10a82072a0efc1df0c1d170e3cc85a78f22125c2c845a183661e322cec65b0ee1165e3c681b102de068a2c1c63f0f3114ee3b887430c9e14ea2bdc4490abb1f7c2a4857c80f71c6403d45598f1a013c1e084868a6b1e6431e84d8881f1d743344023808a008c32441a785ba0b5c0d841a58f1a069c3bf81a4828b013c207401b82de007c00d801707720512295c23108d914a60428466841715ec105878e8a471acc1a1402f821a00bc07245118f2e144419845178eb214a2288c5a90a1b10243c8450182161bfa279c035075a0c2405244cf839e1de2266c16f0d2507e60fc878c879f14ac3af83cf083513162f68634898314d42ef44938f16111424944bd8bde194210bc1ab0266085a25ac5590aba193c558449182ca133a07fc04f063203fa245c797075a0e62243c78d029e198a241c99b0eed113604281e70d76) (q (ReplayFast.packedGroup 6 0x16fc3cc45918b221e62255c4ab0f31141e28387988b3316643cc442388461e6220ec41d0f3110de21b8798886b10d43cc441188221e621fac3f50f310fc61f8879887e70fcc3cc46378c761e6230dc6d10f31184e36a87988bf718a43cc45d38c7a1e622b4c5690f3116b636487988acf1ce43cc455f8da61e62292c7650f31142e3b4879889e31b5c3cc44db8ace1e62252c6fd0f29030e25780c30f2101fe202879680d701fc03580e4893f1e2c217850a8133155c505406f813201ba044c793010a1e4421985c70112127c03740898a560264044878a892b14b42978476863f1e341938247063d09be13785d3035105d637f8667093205d21fdc4db07f50f163cc83c5085911d61fd879882c3043434240b98a7e02e40b0837e86c714943334039807210243c8405b86c613cc1d6803504ba0a44247828100b604b423e43ab839a157c37b439f81ca13c406d4027816a009a0d7c1af04620e7c1d585ad041217ea1c2c0af005d038e118816f08ea125206ec23102de13cc1d68309006a038c06e84570e560a1201cc4050f2a00e43cc81130c6e01b41fd85cf06c50a363cc876b013b12943cc40398f2a10143cc86c90eaa18dc286841b09321bf43c986a702260734371878f061a0c0c3b5822107861e1c250878d02de0eb4036872f07f60ac400085cf066a0a3401682f90c9a184c3c3879306060a3401c83350c9a0a141c282e70139184e14287890286091c1ff87da80af015c02d80e48bcf13d405483d68aaf10243cb45278e661e62274c6370f31129631b856285a71e4c13180eb05a50b963c9808305ca0b3a037c2cf007e01bc293448581f2143a1eec1dd0b7105c60b88798861f1e64338856284431e64321856909ed07ae3c7842913c2272c2f680b108260c3a0c8c1cf0c2505c63ac83dc826b025c0f540778f1a04d43c483190f3e01dc2578797080a1e542bc865880ef1e5c09a8789080a0c6420483bd0f3e013c2af875902e21e1c2af817b0f2a196429a863b0af210cc3e180770f1608840d583ad032105c62028319015e15e42708794826b1e7c09a8787092e1e5c20485910f1604cc0d58170848b12140f041358f3e1e5c3348135010a16dc2af875903c21b0c09a80850b6e157c3ac81e1081209142f384a9094a13a4118861b0f1612a425283c50aad13a6274855701360fdc325878a8d8710242f384e50666055432a85770f7a0402122c135010a186c2e5809b0f16192c1228135010a04cc33481e101361bb410b84a28c3708cc114851c861f03cc30d4269850609a43a3411182220c3c07246af91ea0de22d3c3810c1e169c47a402782fe009a2fac0af0a0111be3c886af0d8a187a150c4910e7623d4372890a83cf021411a83e503cd04d623782a10f21047608e81350be91a9e353879108121e5a33bc75b05521aaa33ac46f0f220a82176c79f05d9193e3ad862b85521cda285c0350a1517d606587a2876f0edc3cb448b875e0a3216cc43f0b61048639d81ca814f2bf435486da8103020416c8121014d11be2048796844b01b41e24123921225f439d820d024504c60988676824724243c4846f02460892174c2ab05d1103e218840e876f0edc24545138db618aa0afc737003e057c33a864e89d716c428984eb0be91a6622485648abb1c7c2ae81ca8c5715d42d845338dba111e39885b0874b1e1c22383a489d710fc5af43a589d60e920e5c6a5039618ac2994675803e1b3c10d463195ea1452194c5e308820d0419445158a2a110457e82368c4f1f743134261824e098229dcaa50eb614ea2b2c4d10d850c9655283248a7b2a9429e453b952214ea1d3ca910d850ca6570873680671174156803284ff2bd42b241318cea10ea07ec13101fa2a6c194427984f209fc1d3438186ae0e043c6460f8f1a17b4318451396fe144a2d8cb7d0a25168e54d860e85d72e14175454f8f3a153a2b2c5650a9d106620c854e8ae71e742b9453b8a7616c22d0c53b15d514563b88aea893f08cc114851482b7056c3a6419383261e6215ec5a30f310896112878c835b0af424f4187835a1e220bbc79f030d004600e801082a705dc4c984d30b42054c3c6438786d60e1a309c779099e0e1a0a9c7830c26054a1ddc1510775138e3cc87330e9e138a0d0c8f312fa12444f089cb0341039e55280e687bf00141ae875501260f7a1d3c3a70d321a5237fc7990c761b4420d40e781ce191233bc43b0cee1eda26dc60109b51a7612e827082ef05dc3c6448b8dc2122a2d3c5a712150fe64c9878d0f0e1e2424d83f884a3094430444e18f32138427b46598d3a1e621c5cb8516ba1e7c5b08659087e0e2a325c1430c951bf63cc87550d921cfc314841a8cb706e432d45518f1a091c1618327063d138641784e084e30aec1384215803e08521fbc78f0c760fdc1fa41e38db61f2c2a081e2888311042a8464b82661f4a1f3c70507cd178636387568af7272c4be89df08421e3c3c5857b06f10876028821c83431124115800503410fe6479890907f20892292c64b0a49085636782150d8d122635e863b0911168e2b4863d09ed08ae4e5878f13c210a4115451786060e6c17e44a38a2e1e3a0d0c97d11e61e1c10681a08457178422441ad892e16dc020419387f6128a08ac1ad04560452046c78f011a0a120b8c7910b22168c2af85b702e2064a378c8f306ae) (ReplayFast.packedGroup 6 0xfbc24c847504d60b3400084248ab31e4c0418558843b1e343cb83bd071e0a14082829282b31e5c3c6816f02f61e3c3c38b091616018c26085df0cfa0b7c22b81590aaa0f34120821c8b8b1e340bd878f0f0e09042e24643921219120afc9cb02be0f1231ec00105860a02251c36309450ec61b183b0894b0d8c252412986c604a224ac363092a1e620bac36302e90fee1b183fa87570d8c1d5407786c601da146c363051905c61b18170813b0d8c04e43db86c60f6a187c363061d18ee1b1866685430d8c15045a786c6169a112c36304490e2e1b1838a89c70d8c27143df86c60f7a31cc3630dfd13861b184e087ef0d8c1fb463786c61bf209fc363027d12261b18488857b0d8c15e45c386c6170a317c3630c7111de1b1847688f30d8c23c410786c6041a315c3630d1518a61b186468a430d8c290437d86c60df229ac3630a69158e1b1856282270d8c08943e386c60f8a1e1c36307850c8e1b1832286770d8c19d43d786c60f5a0bbc36302ed18961b186e28c370d8c364879880130d8c004406d86c601b2276c36309d913661b184d882ab0d8c0aa423d86c608f226fc36309bd106e1b1841a8c270d8c32c442d86c610b228fc3630a3e1e621ffc36307fd04061b181008bf70d8c31443ef86c60fba2f9c3630c8511561b184548bcf0d8c31e40bd86c602f22e9c3630c7515e61b18578881b0d8c206879889eb0d8c27a45bf86c617ca066c36301990f561b183d484870d8c12145ad86c616fa2c1c3630b0516461b1859089570d8c255450786c6141a27dc36309f516661b185988b2b0d8c2ca442386c6108a20ec363083910de1b18436886b0d8c21a441186c610421fac36307e90fc61b183f088eb0d8c23a43f386c60fca2cbc3630c6d163e1b1861a89d30d8c274456986c617ea2b3c3630ba50fae1b183ea8abf0d8c2b4434b86c60d2a060c3630181149e1b185268a4b0d8c2d6452386c6159a285c3630abd140e1b186de89f30d8c27c44f786c613da27ec3630a49136e1b1850a877f0d8c2c742eb86c6136a0bdc36308f61e542d683b10f2e1e1c17585ef0d7a1e4c1df830307760fc427e879107d616dc3cf81770d76170c33f878d05ca0b4c0bd44fd88121e5a1ddc7970f0e125c3e7417b846610bc2cb828482cb0d8c2f787950b5a0ec405e83bb0de9054e3cf81530d4e272c0b2897f02f60d8c48587970f0e278420485c282f713f42ee416582f61a9c4e588f302ca1e344c981b30bcd13f6378878c82f70d8c0a9890b0d4e272c47987870f1625f40b285dd13c2170c204879682a7184c3c486a7139623cc4c98153070217744f089df0f3e03a61b1878d048e1e5c28683eb0f0e140c3ca8921123e13f40be85ef0b5a0ec42708647081203a41b18797081214343ca85ad0c8e0fac3c385190a3615ac196849d0d76172c0bd82330b2d03a637a83b9029e148c1b180e901da15e2291c7a10a4606043c5841f0f59184e35389cb11e61e1c24d815287a3063c1e8460183a61a6216ec5c705b90196032835c8b431e3c3c6890b12121a4c07b84868b271024505432995ea0ca21e5c9cb0f1e278421483ca86270c4c3c3432986521b9c2f145858e8a16842c244eb8c4a164c275807e81c71e2c22b80e28aff060c16cc5750afe0b6403f41219326183c3c5897f02410f063c4865505e108864c984d3092224241e0897c82431e344c981b3024100ae184802b073d064e1d886b10b1e08840c945e789221a92251c78f0b6e128a2d2c4af092e18ba2a7caf50a9d165e3c581330f0916365ae86dd06ee09f65b6879516ba10fc13e458595fa078a2b9c6ab0651153e2b9854f06821aca2abc039163914ee5708af50831144e3c789e10d210f2e2ee8512876700fc2d2426f838e0f2a056c79304c602b41d941fd83fa024c1738143053219cc13745338e7614e2289c71f0aae282a1e5c3cb091d13c63c680470b7a067a223c78f029e0dcc0ff43d38f1608c4096869685d71e541b1879f08a90b061e9879283f707ec2cb420384061d9a13dc30b04f509f62c2827c84f7161413d427d888e01fa13dc53300fd09e632e858d0b6201fa130cafd0a2601fa037c06f0599095e13d827d04f101fe160807f05d5095612a825704c1068635381a082b71a9c0ad40e381c61e2a134c72f04d108ae353822a82c305843c343db8c76179c3cc424587b609143cc42218b1e08821e1c4f1078505563098154880b18ac19243cf8cee14ea1e2c64f06490d8e2028796832717bc06083b100da08940c983c50c020d8a094c6a7025604a43438499079d05d63c9826302e90bb647a815285830b0417646718576123a2cfc04d0b3d0d464c986a713960d421abc6a7139623cc1ab80b08cd310fc3ca42c180fe0b021fdc3fb0f310eae1d5879880ef01dc3cc46678eb21e62150c2a10f31169e2d38798844b08943cc43df87be1e621fbc3f70f3104fe09f8798891312243cc44a389461e6223bc4770f3111e623c879886fb0df43cc43cf879e1e621f1c3e30f310c8e191879886770cec3cc43d787ae1e620bbc1770f310026004879880db01b43cc44ed89da1e6211ec23d0f3119663ea879887ff0ffc3cc410182021e62314c6290f310fbe1f787988c871bac3cc463d8dca1e6205ec0bd0f3118ee39a87988af315e43cc44f589ea1e621eac3d50f31090e12187988b7f))))) (q (q (q (ReplayFast.packedGroup 6 0xaf401282eb1522185c29d8b5d08820ddc00487870b52125c505879306060aa43c689e112120264268807d163a13a404e842500da1cbc13a84e30932148c23a82570cde10ec043859d074a18c413e814f0f2a1e7c22a826b00d21af41d8837d04aa0b4c173821c80fb1e543cf84550d4e272c1ab863f02f6104c0a9878f08520d7c1b588f313260e04008897d079612d4570879708122a4430b853b16ba11041bb8a0b080610043c9878d13c219a436e865300fe16c42ba81830b3a26943ee81bf0db62bd457e404d8f2a1e7c22a86a713960d5c31f817b0826054c3c7842906be0dac4798993070200444be83cb096a2b843c5879708121e442928a910c2e14ec5ae844106ee002450586bd0f26278433485830ee606b415d84e30dba1634291837d0ca61544098807f0b3a16c40c1857480671a9c0bd88f313260e04008897d079602643ad83570826054c3c7842906be1e543cf845515c21b345ae89e10f0e126c4e586690e8a145429f865300fe16c42ba8627017100b6370809f05020f442dc40258f3e1e5429283b10f220af43c3849700221e2c0aa843280431e7c3ca852507620af43c3849700221e2c0bd878f039a055437940118f2e0ec43ca879f00220734270840308aa1e4c18184010a4a03341dd878702f61e3c0e281550ace10cc26f878d02de0eb401983bd004a00840168083041e0bfc27a40258d4e0d5c0bd841302a61e3c214835f0f2a1e7c22a8ae100220714505871f139623cc4f081cd076213841dd878702aa159c21986cd00660aa44bf878d0366126c4c98025121203f439b84410c7e0dac25a853b0f2e07240b7855701f100963cb83b10f2a1e7c00881cd09c2100c22a87930606100429280cd07761e1c0bd878f038a05542b38433048a071c3c6816f075a0094123804f028a09bc12f84cd010607540eb81a7087100ce5ae87970aae1e543cf84550d4e272c1ab863f02f6104c0a9878f08520d7c1b58011038a282c38f84b515c223cc4f081cd076213841dd878702aa159c21981d308921b3429d830b12fe07243c681b31326126c19284410dba16341c586a3030605b432140118f2e10243cf8791009a126432384510d7a17bc3ca84550a4a0ec431c86a713960d5c31f817b0826054c3c7842906be0dac505871f096a0af43cb87870f1a06cc0b783ad0aae2d74570899313c2126c4798a910c2e14ec18580110b8e066c4bf81d30baa11241cc856508821b742c6838b06e2060c2d0864480231e5c1d687910f0e125c3cf87950a4a0ec402684990c8e11543c983030d7a114435389cb06ae18fc0bd841302a61e3c214835f06d6282c38f84b515c22a4430b853b07ca100c20d8583015a00cc14f878d02de155c0088717073201f43ca879f08aa1a9c4e583570c7e05ec20981530f1e10a41af836b0e3e12d457086170a76114414f89e111e61e1c04a860b08821234300407d954a17e4194858d029e0dc40b181ff0ce61c0a008c7950f3e115435389cb06ae18fc0bd841302a61e3c214835f06d6282c38f84b515c22a4430b853b0f1a06cc3cb816f13c21e1c24d852511e601f41ca8011012a11042b284490a720fe40e98221009e179c10c834a80231e543cf845515c21a9c1ab817b0826054c3c7842906be282c38f8a910c2e01f44e5863f06d612d429d86bd0bde1e4c1818797075a155c3c68aa50c2217e425883290b1a0d9c1b880110d4502560bd878f0f2e12dc3c6816f0aae163407c836706e200463258011050901f63ca879f08aa1a9c4e583570c7e05ec20981530f1e10a41af836b14161c7c25a853b0f2e155c3c6852506de188c2c680bd154a110438387050356192c157404d8f2e155c353817b0f1e10a40a98a0b0e3e0d5c209835f0f2a1e7c22a8ae101921e543cf84550f260c0c3cb83ad0eea1e340bd878f0f2e12dc1de87910f2a1e7c22a87930d4e0c344e583570c7e104c0a9842906be0dac505871f096a1e1c24b816f0aae2b8422e828508ae079432583cd00fa025402681590d9a14ec57a85e301f1032636680c915722a940d584410dba2d744e5863f06d612d429d830b0f0e1e340d9816f1326126c479858d07160ee41b7837103061684269853915221d120d5c17b0f1e10a40a98a0b0e3e1e7c3ca845515c20a5a07cc3b70b1903263cb84010f2a1e7c22a879302f61e3c353830d13960d5c31f841302a610a41af836b14161c7c25a87910f2e1e340b783ad0aae2b8435e800908060ab40f2807d01921e443cb878d02de05ec3c787950a4a1e1c32581e90e0e03e438b8369017903e63cb817b0f1e1e340b781ab01f21e341de829b079903e6173879100121af43c384970f3e1e542aa83cd0482171402880f9080e179430e83c70e26066c276864681931c8410884b3154a1b3429d80c90d7a17bc3c687950a4a1e5c38b83b90c22163405e844f0e0a132c57a85e281930324389839903621e1c24b879f0f1a05ec3c78795029e1a8c1b8829f02da058c0ff8647048213b426e41b18b1a0a5c22040c9896605ec3c7879708060ab43ca879f08aa1e4c18186bd0bde1e340b7852507621844028844f079a115c356826301920aac16881b10b060fa41f68226852f1cdc54885f8805b00b414b84568c8f1e5429283b10c7211d426f409993261e340bd878f085202640d044258f261e543cb828d00da) (ReplayFast.packedGroup 6 0x100425287930606242c3348001057609742e382d100220bac1278177065a0abc0348a9101ce2bd42ff830108ca078c13c40118f2e1a9c28687950a4a0ec43cf82bd0f1e27844e588f313260e042048a0b0a2600cc00085c70f0e16a40088283039a124c13e8797001e1e243c6850d094a1e4c12e80130f1e091c16183b9066e053c12c81c10c2901fe04f8b5d0b1a088c32981bf15ea098203ec797001e1a9c3c6850d094a272c479899307021024505801b0a262b843c78429121606845488564809b1e5c00786a70f1a143400d878f139623cc4c983810812282c289842906ae073c3bc84a515c2242c026878d001e1e2400d878f048e1e5c353850d094a1e4c16189cb11e6264c1c084091416144c1ab81cf0ef22b842f787950a4a0ec40b6816f0d4601f43cb878d0f1e1a9c4e588f313260e042048a0b0a260d5c0e787790a1a129457087950e0e1c1432582650d9a2bd42f1407d8df61c5c2aa84c90bbe1b3457a85e2809b0684366844115221592019c6a713960d5c479899307021e5c2048a0b099e073c3bc84b50f1a003c3c482470a1a12943c982c308522b8448587950f0e1e2c4bf81d302da06cc0b786a308921b3429d858d08820c94202804f03f203f40b287050659006e58e86a713960d5c47989930702073c3cb840914161de4267800f0f1214342528ae10f26242c019878b024212d402686cd00fa14ec00d8077064a11042c6407d801e242c3cb840914161a9c4e5803302420d5c47989930702073c3bc878d0a1a129457086cd085e177c57a85e30d4e272c1ab88f313260e043cb84091416133c0e78779001e242c0198121096a1e243c6850d094a2b843cf87950a4a0ec41f580cd0f2610bc57a85df054e01343c5816f02da2c7436e838907161b6c57e83250ca202ec07c404d8f1a00cc3c581b312fe1e5c2048a0b0f3e264c007890b0f121a9c479837902b603a44ef40338f2e14343cf87950a4a18a41f583b1057a10242ad87b2804b003c3c4837306e900861d386cd088100463c381550f59003e03e80210f2a1e7c22a8ae10d4e05ec4f088f3132600444be849107020f2c3c587970812282c0268aa5152217e40af878709361e3c21489cb001e2424073854106ae18fc209815306be0dac25a86cd0a762d742208377003e2bd40194021804a1e543cf845515c21a9c0bd89e111e6264c008897d09220e041e5878b0f2e1024505804d154a2a442fc815f0f0e126c3c784291396003c48480e70a820d5c31f841302a60d7c1b584b50d9a14ec5ae844106ee100c200878d04722bd40108215006500863cb84090f2200443c5879f0f2a14941d882bd0f1a1e1c0bd878f0be6171c11c814f08aa2b8435389e111e6264c4be849107020f2c505804d154a2a442fc815f093610a44e5800f1212039c2a083570c7e104c0a9835f06d612d4366853b16ba11041bb80210806100435e8af507aa00cc0b183ed0d8d00960bd878f0f2a1e7c22a8ae10d4e27844798993002225f4248838107961e2c3cb84091416013455287910a4a0ec401282eb152217e40af8787093610a44e5800f1212039c2a083570c7e104c0a9835f06d612d4366853b16ba11041bb80210b521af42f7807f0f1a05ec3c7814f0f2e0ee43cf87950806100422a8793040e0ab422e871d00460e4c148407f8742024c57a841107e200cc228852f0926105c10f8abb02ae0c740be860504a1003e353817b11e6264c1c0801112fa12441e583570826054c3c7842906be1e543cf845515c2013436689e10f161e5c2048a0b154a1e4429283b1057a009454885f902be110401087870b52272c31f836b096a14ec3c9878d048e0b0c03f8001001e004c12e82bb08ea171c0368493163a16341dc814f066e09640e085ab08ba111a03fc7950f3e11543c9817b0f1e0b0c3c682470f2e10243c8802108060c0c200809f00fa0ee40a78049090e199437080f7073216e434983a106ba08041ce83ed03b2076c16087a280fb1a9c0bd89e10f2a1e7c22a8ae111e6264c008897d09220e041e5878b0f2e1024505804d154a0ec454885f902be2bd457e89cb06ae18fc20981530f1e10a41af836b096a1b3429d8b5d08820ddc3c983030b1a09f458e87730e7a08dc274809d08fe147c031849905a613bc32d404d8d4e05ec4798993070200444be849107961e2c3ca879f08aa2b843c9878d0f1e272c1d887970bde1af4026840914162a442b280990a7224242a485f7064e091c161804f063201f43ca879f08aa1e4c0bd878f0d4e0044479899307020f2c0268ae10f2e2a442b2809912120b0c34e831e80fb01f4008878b11e6264c4be84910d4e272c0bd87970812282c1c083cb009a1e543cf845515c21e4429283b1057a2a442b285390bee152404c89090f260c0c35e85ef0f0e000412e82bb0b8e0b442f3843109ae197a03ec4c7013e15e41398164809b1a9c4e583570c7e05ec20981530f1e10a41af836b11e6264c1c083cb096a1e543cf845515c21e4c3c6852507621e5c20483030f22009415e82eb1522185c29d8441009a01f4123804f00fe1e543cf84550f2605ec3c787970e22154203fc58d163a0274212806d04ea1b640b2407d809a1e543cf84550d4e272c1ab863f02f6104c0a9878f08520d7c1b588f313260e04008897d079612d4570878b0f2e10243c885250762)) (q (ReplayFast.packedGroup 6 0x3c3078a0b0e3e15742be873b12fa08c41c240878f22021c3cb408d8d7a11ec244841108a20f02043c78f0b6e0fac2448577092a19542214083801e1e3c3c885b707d618ec27085950b060fdc0b882cf09ca0f6c11983b2810307842ca879480fb1e7c237407b801e08cc1148358802300443c6407395ea153c2b9827a80db1b6c16c405f95fa2d743ca86dd03c60b62021c481014900e600783110e5a0a1402f80c50592126419d848b0a0d00962fc8a0b02be264c39d401180221e3c31287948037006c366401d854e006e3d88ae080231e54353801107d6272c01289090bda02c4209842913c2151404681eb01e60dac00d808315c2007435389cb0f2e12d42c98512803b021c29d401b803a0d04007801b003a177c00881cd09d21e5c5848b0b0cfa1a0c01287890d6a12b4353820507d607f4094875f02861a0433c84c1077e0c24175855f0f2602141e486a905be14ac3c5872f05ba163c2cc85e90c721134135813f007208b412484810d3d00e60078793073602143c481cd0932148c365807b027608cc140834d00f2024c0d485870b7616d43d581f4803b023400e8025121203cc00883eb0d4e07ac57a85e301062b84043401d803a1e5c36e873d0aae264c00882eb0abe1cbc01287970f622b8400883eb0812282c175855f085201f200ec3890d4e0094484801107d627844e587970122020401c84090f1625f450580f30a26025400780250f121a9c13e86b509d200441f589090f2e00e44be80f31396102450585130612006c175855f0f6216bc3c98ae1010a1a7400e800f010a13a40e683bf0762158c24c85ad05020e6c1a68073012612f200ec72f00da2bd454884750b2a0ac457e85650bd202643cb80390f161024505897d004a242400883eb0d4e272c00e82770085026614283b102e90256552806d15ea2a441fd8afd0bf22b840af89930e75020636d837f00222bd403683fb15c214fc04a8793001e02143cb80110abe0bac012878900361cbc036859504ea09ac23a85e9056213a457a86b904fa0c241df87b10b5e2b8429f8099001e1e5c2018a9100220bac2af872f077e00943c484e9084e1ae40a784091416155c4be878b0612006c256890907d627840e686a70852272c00e8117040e079c13b813f048208e44c9835311ea12ec1b2809302c602041f6829481330ec42b1817509320f5c14285ad0735025600787970022009435385570f160bac2af806d07f6165413a826b15221024505897d061224241f583bf012a13a41d8856308fe12642ac4095954a272c28f867b09de264c299874481230b645ae408d8f2e00e44be40878d4e272c3cb84091416144c03f40838f2e1ec203fca910c2d01f600784e90f1212b435a83bf0d2a24244be873b01e61a9c4e585130f16278457a8a9115fa15942248539024608344d289a70a920e0c47a854b04ae12fc35083f300fa09542cc407d8b8e09a2034caa51416057c4c9873a805b14bc0a783b90be611142d4808d0059013609585c08087198c29c401b801e1e5427483bf0ac6174c24c84550f2600943c486b506121e5c021801b049200cc018801100da17bc23a86130b9e0cd414982cb07520352021c14f02a20044175855f077e01b42f782250a420fbc2c0841c8037003c1df80250f120044175855f0e5e0c2435c8797003601b42f782250f2611d429083ef00021264135837b023e027c0d24033801e08b40dd81250405009600780250f260c44042824700220bac2af83eb039a0efc39784e9076201b4112842d098a0ffc057849904d60e3416682cb08fe156416f83a3050a010c1798108804b00442af801b844a0d8c0c9401182261e52007c7950f2e003c3c4878d0a1a004414684990a4a0ec42df81cd0f3e00e43c587870942090c31282f505f60f0c17c84e9057a12943c983030bde1cbc03683ff0c6a040c1c6826b08fe01a4169828480232c7435389cb06ae23cc4c98381039e1e5c2048a0b0ef2133c00787890f1a14342528ae10f26006c3c78513058612d4026801102da1a8c2c686cd0a75004658e804d0dba1a9c4e5835711e6264c1c087970812282c26781cf0ef2006c28984b5001e1e243c7850d094a2b84366853b07120044024827c80232c7402686dd0f2e003c3c486a70a1a12944e5835711e6264c1c084091416133c0e787790036144c25a8ae10f1e10a448586cd0a760e244be878713c201f400887dd00fe2bd457e80830f1a003c3c4801b0f1e091c353820502861e5c28684a50f260aec181825d05a2000458e89e1139623cc4c983810812282c28980330f2a14941d8879f057a100c20085ef0f0e0cdc1178373004a07dc1d586f3012602fc2cd81d10d7e03d41f8864905c606da041cb6d09d6060c36d81190c8901fe3cb800f0f121e3428684a50f260b0c140809f025605342c6401180fa2c7402686dd0f2e003c3c486a70f1a143425289cb06ae23cc4c983810812282c26781cf0ef2006c28984b515c21e3c366853b0712091c3c982c3080610043348011163a013436e8797001e1e24353878d0a1a12944e5835711e6264c1c084091416133c0e787790036144c25a8ae10f1e1b3429d83890f260c9c048869d04f9004603f8aa512fa1e5c00787890d4e1e3428687870f1e27844e588f313260e042048a0b0a2600cc21487950a4a0ec43cf82bd0806) (q (ReplayFast.packedGroup 6 0x73c3bc8ae100ee2a4430b407781161e5c2048a0b010e242407985ed0a621a9c4e581cf0ef2133c25a89930e76026429283b115c22bd420c858d0bc60ca40bb805f001e0214182826f001e012c5858b0905be19f43b7806303721e7c007805f0a4a0ec435384290f2e102450589cb1326021418280871212012c15e80770a6e05544f082cd011218cc07e409981161e5c2048a0b0d4e272c5708af507d6144c25a807f08321634048c3eb15ea178c2208b091616018c02782df0d35021e008805f001e02bc18c87970f1a0c9c3d887930b3e0cfa027ca910ac9012e353801100be003c3cb8789015e02443c983b109ce160c15d82c30f3e0c643c68327009e091c07f83bd013e0cfc1a18795009607b40f8808681231e5c3d84073861e003a037c00f061202bc3c5818b0462067401a81330a020a12033c08b15220aa426880728093003c02f80990f260c1404887910f2e0fac31d87950a4a01240378789017a12bc17b84030f3e13e4083851d0b9612642e983db09ea19b43c5812d069a0004007879708020c1403382db015902f63c987950f3e01de008800f0f221e5c18284030c760fac292806f0f1213e406682bd020e055424c85d305fa0f6c27a8401062a019c3c5855b0b8e154a033c05f001e1e443cb83eb0dda031405e800f00be08c403b81810f1a12dc1de828500ce0b840f781f30f7102f6080855280df004400784e70f3e14da024c795013202443c88675009201bc05e8011001e017c3c98305015e08c4042802f0f2e100429283eb0c761e7c201817709f2033437681d107b613d43658133050a07cc3c6811505c207ea05ec7910f2a1e2c2ad852f0f3e18aa037c0910f2201bc05f40bb9326183a05cc7910b22170c25780e080df017c00780990f261e2403786750f2a149418280910f221e5c1f5863b0ab61e343c5879f080605dc27c86ed07b604cc03e80ad8c7617bc23d809480fb017c0078793060a0214167878b08020b9417182db01c606bc142406f8b06120a024c79501321e4c04887910092156c03e878a8093022c3ca8351132619d44e58aa50a4a10fc5ae809915c21e4c0488a0b0c762bd405e805f001e02643c980b9058602bc05687170f1a0c1404887910f2e0fac0a780490dc2030404887910f2a02643c9852507d601bc13580c9001e149418280bb07ad03263cf84de80df017c05c80910f2e1e5402480ad0dd2026433a852509fe1264007805f0f2602bc04283050f221e5c1f5826f01761e7c2f586f900dd03063c5816f02e605a40d1839b04b617ac3e240bd96da0f9c18e80bd018202643c9809100f903064be86570542175c0c881cf0ef22a4439387230a9e01cc2c685f90bc6102c0e540bd80fa1e2a05cc091017e1e4203ec00f0f220fac03e40ad801e1e5429280990f260c14048879107d618ec2f780c1001e17bc3c6852501321e4c04887910f2e02b405c81df017a156c08080c504a502f63c883eb0c761e7c05e40ad801e017c3c6814f077217bc29283050c7605f4304851b0ae2146404a829908620014056826d0bde120c35e835b07ea062413340ad8f120b0c02485f10dc2032419e82bb0736027c2dc812b0159032613685ef0822099c0c486188183183420a851b01820cf43cf85368183077c3cf80bc817f02343c440bd89ee066419940bb87d618ec3cf85368173003c292830507d618ec19e879f0a6d02b633282848133030404c409b8e2e176a04cc0910f220fac31d84fb0f290246204879681172c74008c797002210243c840878a4a1132041c74515c21cdc318857e80bf017c204879680bf1e3c3ca805f0f1a020c3cf800f0f221e5c3c5816f075a00d40c683eb002218ec2708087001e1e443c485b7092e10d425c8640810f003c2c18035061208c405785f50bf60bf422b879308021c34131808507c20b52036c6dd15fa01b2041c79f0f2a021c3c9805f0f16020c22f87888107003c3c787910b6e0fac31d84e10b0619d40438793010a0044182805f0f1608c42b38597064611ec04183f7049a12a404580af05e1022e17e86bf01bd020e007878f0c761e44191815107d6128c27085670b6e1e4c042830500be1e2c11886c5066612a4040878d0106026c10b40878f221e3c1f587950a0618ba02fc05f0f261e543c8878f07d618ec2b484fa80bf1e5c007878f0f3e1e441f5863b0f2a13842c180c1010a0c1402f8263048a0b3202fc00f0f3e1e3c3c883eb0c761e5427085830022021c3c480af0a6a165c2e3830505fa1a9c042805f074603b4077809101a61eb4045850b03c10246007879100221e3c3cf86a7010e1e2405783eb0c761e5427080c10b062d7458e89cb0132282c48585ed0162139c0c883470ef22b844ef85dd00be043410d871f0d9a14ec1858aa5094e23d430f897d084211241e2875b00421b7400787890f22004457a8afd021606e45ae84a712162c7450589930c8a078c16c405f801e1e4400883050f1e1e7c3538085010e1e2405783eb0c761e5427080c10b062d744e580991416242c2f680b109ce064455285350b2e171c57083470ef2277c2ee8af5094e2c7423586c113260244366853b0616156c24e88f502c2187c056821b12fa0f143ad802101ce017a056c8f50c3e15ea048ca0b0e3e0bbc048409d8ace11e204cc90b1326183a04ac00f0cc2197c2c1833c8123) (ReplayFast.packedGroup 6 0x1df400c8675011600340018017002a003c05789090bda02c400583eb082602dc5058779070e278457089930c1e144c366853b0046003c0068015003202dc50580af121217b405883eb08261de44c9860f0a261a343c6800b070e02d405987930f2e06cc35180070a721cec4bf85e70035008e3c5897d0bce23d454881230bf22d7422480690616008436e82d903061d1410580e6803b006431d83eb09c1006e02f8675001e0214182823101b200a402d40198e521e5a00bc42900bd005633a89ca801b000c552400781161e541e7875b04fe02e42c6400380061e32002c79f09b1000e3cf800f00be001400687950a4a0ec43cb80070f1610243c887b10f260c1400186a7010a012c15e80cd048a171c27282330d9616bc137400580be0044007800d0f2e10243c880070f161e543d8879300ce053c0438305002a100c00186a7010a012c0e6840d07d6157c17584750b8e195414f800507921aa426085df089608140f381b7009a0cfc35f814706da059c00b805f048217cc03d86070769005e14e8070800b022c007805f16ba1e543cb840914161a9c4e5800712fa195c0588791010e242407981cf0ef2133c1f58513096a1e2c3d88ae1009601fc29d830b0f26264c39d80910dba0b6414f89e1039a019c0018af508521b6c57e804f089214e4091820d0fba152447a80bf005a001422886bd09a9003604587950762001c4be879708121e44043890913261cec5ae8a0b0d4e272c32b80b101e6073c3bc84cf0f161ec4570879300962bd42cb84230c72149c291879f09b2055428984b500fe14ec048830b0dba0b6400c805f0022003c3cf81550f2e1004204879107621e5431c849900021ec43c980150806000c1e486a90bbe16b40db8017001a0afc03c833f01261afc1ea40198db62bf40278539001204c200bc05f0f2e0ef404f85610501005600787970812001c3c8878b0f2a1ec43c98067002a0b1434e834c802b003c3cb84090f22001c3c587950f621e4c03387bb01660ef400a879708121e44003878b0f2a1ec43c980670d3a017c007808b16ba1e5c2048a0b0d4e272c003897d0cae02c43c88087121203cc0e78779099e012c061878b0f3e164428984b50f6210a44f089930b5223d40918449003614ec185823305ee0ec43ca879300ce1eec39d80b50166000c1828ae115ea123c140809f0d96050412285df0122013c0364015802a005c04f818e802f017c045800f0f2e10243c880070f161e543d8879300ce1eec0a7897d010e24244c9873b14161a9c4e58657016203cc0e78779099e012c061879f0b22144c25a82f70802100c05a80b300062d741828ae115ea005424785b90502027c0628141076214942ef82bd003a01fc18585e30dba0b6436d8afd002e003c353800712fa1e5c2048791010e24240798a0b1396012c061878b0f3e164428987b10f260c14570813d042600dc222804f060e02f200bc2830a42108c24c83db05ca01da00ac7970f621a743c9400380be003c003897d0f2e10243c88087121203cc50587df0d4e272c3c587950046000c4c9873b03961ec43c980670806053c1de804703020f340228019002e00545ae830508c20ea43cf80768047003c00b80150f2e1ec43c98305075e1a22001c05f0f2e011c3ca80070f1610243c887b10f26012c1de8067029e000c2f98023007a067c02e83930521000e008800f00be000c003879708121e443c587950f621e4c34e80668007000c003879708121e443c587950f621e4c033814f004e011c042830500960ef42de803f09e20f34119824102f2027c1cd833f00f21e7c35f809307620f5425540038f2e1024003897d010e24240798a0b0fbe1a9c4e589930e76072c00180c90182132c05f40c9801e017c3cb84090f22001c3c587950f621e4c03380b312fa021c48480f314161f7c35389cb13261cec0e58403029e006400b801516ba027c3cf840100ed03063ca80070f161e5c20487910f621e4c033827104d6149428440bf81161e5c2048a0b0d4e272c003897d0cae02c4043890901e6073c3bc84cf096a2bd400e87b115c21e4c03f85e30d3a163205ec8f50455001e02f80070f2605ac31b87948173110431b8ae10789001e007805f0f2a0c142828007039a071c247839b04ba0f5c3cf861b09bd001e02f800f0d4e021429580b90f2e003c02f86a7046214a4200838f05460a9400384030f4502e63cb800f006a08ea003c00f000e017a04cc05f091e0004379408d801e017c3c98085060a083c338846681131e442c884a90c5501de007808b00be1e5c3c684091416021c48480f30bda14c435389cb039e1de426784b513261cec1de8ae1010a0c1457a804b03720a140238105079a06fc02c801d017201fc18585390bc61b7416c86db009e2bf2033c6a70f2e1024043890900ee019c2578a0b139625f4079804b011a144a033c087009602243cb84091416021c484897d01e617b429886a71396073c3bc8ae100ce2a4430b406781161e5c2048a0b010e24244be80f30bda14c435389cb039e1de426784b516ba10fc5b689930e762b8457a84190b1a178c5848b0b00c60b7c0dc85390b46019a046c79f0b2102262ad808c80ef003c3cb878d0b3e1e5c2048a0b010e24244be80f30d4e272c03b80bd0a2501de043890912fa03cc3cb8409141617b429886a71396)))) (q (q (ReplayFast.packedGroup 6 0x6dc1e6402986a2104a013c53913261cea012c08b001e1e5c57a8ae10f261b3c39b8afd0db61aa415a866b0f45008e007808b0f2e1e4c201839b15ea0c145708b0904be1b6c1f085e08043006400a805f011600344d287970772053c2048a0b15ea00144f08993033e08e42f986c70ba2161200ec00f00021e4c04283050062015c148401b8022000c33a800d01161e5c57a800513c2000457087930a2e100c07d890900a6015419082b9079200943a940098032017c007814f0f2e1af400280010f260214182823102de173427980350b4a0eb41b7825d073e0394148836706e2015c325828500d60184242848e800f00641d882bc800b1e5c002840914150016002800703661e32003c019000a1e2c00484fd09b6003c3c9863b060a001c4d389a50a8e152c2fb854907fa18b40984007800e17bc04a40098f2a00742c185f70a92003c00c83eb0c761e4c04283050bde001c122809508620b3a002c01b002a2b84002800903960d440e781910ef21b3429d8795001a022c570875b00421b741c48b5d000600340458ae10eb6008436e83250116000c16c8ae115ea2bf436d8b0916161a0c548853c8037008c3ca879f0f2e102400c801b12fe00742cb85350b8e0fac013801900be19d40078535003a165c1f5863b00021e4c1f1808908b604e40c280810dd9009e013805f0032006c4bf83eb0f2e142c20f89930ad617ac18940278f5a264c1894023803225f43c587971326102439d8491121623d42db85e70912125200dc9930e76124448588f50f3e1af4014801c80131e5c4c9833108121e7c2d34005800a1e52003c05f0ada11cc02440058a4a00140118009001e00642ad80010f2e1e3420480070f12006c06e400992fe009c008800f00be1e4c1828797000217bc00482fd0636021431d878d02de091c016800f0f2e05bc3c985ef001208c418282c908e60fc4341849f05a100b6024856d0ad60fc404d8555005a00641f5863b02ed00b616782cd015201f2002c675001e00644be878b0ab61e4c182879713261024003842b00360cf42c180048053003c00c83eb0f260c142db80ad092e012411f85c90a9a11441fa4027801e006433a8789121216dc4c9804902ba061c35740098b060022011c019001e1e4c182833d0b06001200dc5ef013a002400c85a90f2e10242cb85c7093a1e7c360400980be18ec093856f0091001e00c855b0f3e0222000c00f002a00643c98085060a1e5c05b80af0186282c3c48909000e060400087bb0d7a1e344c983b9001217bc1d887950a4a008c3c5897d0a5a14bc17b873b08a60fd41d7841b0a46149c27a83db07ae09ac284801b004e09dc147843a804f14e4050840e8037005400c800f001a022c3c98305000e1e5c00087bb0f1a0ee4011878b05ee1e5429283b10a5a14bc1fa841b07ae06042298b5d016e282c05789090bda02c405d819115c2073c3bc80c300361b3429d830b0eb60a1c5488ab90105008e007879700021e341dc87bb0d6d006e00a80190f12144c2db802280030054006808b001e006405780b7141624242f680b1000e02ec0e787790322030c5708a910002162401186cd0bf214ec194858c800300540068019001e1e5c54880af1212001c05d80b714161e4c182801b07d6157c28985f900020054007808b003219d400180b7141602bc48485ed0162001c05d819115c2073c3bc801b07d6144c366853b13c20bac0e687970f2a0f4c29783f500e616344be8069088100061a6800104ba171c2ec4023802e003c00a89090a261c7c024815d00820bb200dc00f00320ec400387970f260554122800b069a1e541e98525057a171a005c00f0f2602143014007802a003433a8003001e006404580af121217b40588789016e282c3c983050f2e2b8400585b713262784209860f0ef2064428986cd0a76001c00d8a9104ba17e42e6878b12fa01a4220858c8037003c00680190cea000c04580150f26001c15d830504ba0b443cb8af50f76096c0578789001602dc50589090bda02c44c9860f03222b842db84130ef2144c366853b16ba0c2c3ca89e1152217342fc878b12fa0ca4034873b0dba2bf416c86db1616018c34181b90a7214f2003c00f0032017c057878900161e342db8241018602d40598797069a123c04f82c50292008c47a80070f7605cc1dc85c10296088c3c5803d018a11640c7832f03ea162c35e854309aa11141fa83de800f017c007802311ea0d3405a848f00160054006808b0032003c33a805f0f2e1e4c04280c708c602bc3c4878d016e282c48485ed0162264c307819115c216dc20987790a261b3429d868d000e163400d812d075a13cc2fe847c8047002c00c805f001e005400b800d0006022c05787890f1a0d340a487970166027c05a848f016e282c48485ed0162264c307819115c216dc20987790a261b3429d8b5d06161e544f08241004605cc1dc804d024600f4224875b00420c9436e82d90bbe1b6c57a8afc8047003400b8015001e017c33a8019015e1e2405b8a0b121217b405889930c1e06442db84130ef2144c34689e10f2602141828797000e1124091823108da04b41d680350c420d540ca401b802e00640078015015e1e242db80b7141624244c9860f0a262b842f680b108261de4366844913c208341328af50bc5002e3cf800f015e1e243ca8019001e) (ReplayFast.packedGroup 5 0xc0458017002a1e5c2048a0b15ea00144f0854515c20d2436684b50a762a442fc879516ba0ca418586dd0b1a0b64004878b12fa001c119822d046a00740068011001e022c54885f90f2e2bd40008ae10f2605fc0bc851708060e4c01180cb00361b3c3358737014e1e8a00dc00d002219d4007805f0f261e5c0bf800102f2145c54885f90046032c0c084090f3e13940e6839b060a0e4c32684030772053c1d885ef0036117400f8019001e017c3cb84030f3e1e543c98499058e04bc31c824b023608f40cf401f801610f404f807500f20a140498097012a0b8c010401d803a003c02f808b046a08b43cb83b915ea1e4c042830515c2071c19c85c1009a100c22981dd056a1b6c57e873715721b1c390828706c1007600e80ab1212007c33a8003000a27845708068803f2bf436d8b091616018c07586830372009c29e401d801e004402f814f0f2e0ec42f780010f26021418285170736008c3cf84030196009400e839d0902082408e812f05c609bc0b18094803b003c00c805f00121e2c3cb83b9029e1af41d880050f260c14326839908ba0cdc1b8848f02c607fc1ea84950479001e0068015002e022c3cb8409141600144f08545069212d457086cd0a762a442fc83290b1a00244be878b0f2a2d7418586dd05b214941d8801f02fe05e43cf8393000e007400d80110cea017c007808b0f2e00040bf879302f20e4c00e839b060a193420184010f3e145c0c0814f15222bd4570802b005a0974144848f0e6e1b2c57e82c7098500b602f800f0f2e05fc3c98179073606040a78085060a0b3416883e103c20734010800f0cea00143c98085026a065c03282848057006402f800f0cea1e5c0008793010a0c1406d80e50522125c2f9809901a2192429480a30d1d007e0068015002e022c007805f0f2e1024505800513c215141a484b515c21b3429d8a910bf20ca42c683b900021e4c0428305003e00c4072803b00b20f3200fc00d002a005c045805f15221e5c3ca8409141600144f08545069212d457086cd0a762d7418585f906521b7416c858d00121e2c4be801f001a003c33a80190006022c00a85f90f2e1af42048a0b15ea00144f080010f26021457080ab0a1e00ac484805100d20f644c98afd08e21cec36d853d16122c2c03187d10a71007e1dc8af50f2600b4007808b0cea017c3cb8af50f26021457081c708c60ce42ef84530db62bf439b8ab9003e055c1458038805b006c2008403005a003c02f87970f2610041cd83b10bde0c1415982b7006e0b9c18e8471012a1a0c12f83e10b6500de33a805f056e0acc3cb8721011a16ca016c73715fa1b6c1e486a90bbe)) (q (ReplayFast.packedGroup 4 0xe441ee400b8bea039408884630a5211a408780428013005402f8011001e00143cb84091416000c28989930c1e242405587930586242c0008085060a0e6c1a2833f03a2100c12e800b01e21bbc1f087a8800f005400c80050f2e102450580030a26264c307890b070223d42888497066210dc23b4003802a005c006808b00be00144f085450f2e102450580290ef20e1c57086cd0a762bd43c98a910bf21e545ae832906161b7416c84030802001c57e86db0792000c01980248007003400a80170116017c00780030f121e5c0558793058600144f085450812282c0148779070e2b84366853b152217e4194858d0dc20ee420184010f2a2d7418586dd05b22bd40038afd0db60024007805f0f2e0e743c986a9056a06d4195822d040500260048452800f005400b808b001e017c33a800d0f26000c3c482c30f2e02ac00289e10a8a102450580290ef20e1c57086cd0a762a442fc83290b1a1a8c4be80071216057c4c9873a8013003c008805f00061e5c3c48793058605e4000817f067e0c5c1cb840308020e6c04f8005048e053c12d800901ea07dc1b9822e8013003c02f87970f12091c0008793011e0d3c14281b707c2002a003c00f00061e243c9879700020214182878b046205bc017806e80071e5c2048a0b000a00a43bc800d001e) (q (ReplayFast.packedGroup 3 0x3c00c805f000a1e5c2048a0b0006144c4c9860f12160e0447a849712120cc43c980ab0f3e00040e380990c7a04dc0034001802a19d4008800f00be1e5c2018401000a102450580030a26002401a897d0f6a26944d381bd03861f7401889930c1e2424055838111ea033c06b824700021e4c18285290f460c5c19f81490c2a0b5c1744009802a017c33a800f0012071c3cb80050812282c00185131326183c48480010f260214182840300160054007805f0f2e100c20080090292071c00980050812282c00185131326183c48480ab048e1e4c1618085060a08c4116897d0f6a1f7c3ee81c30c2a098c16b80a50596) (ReplayFast.packedGroup 0 0x3ca80010c6e0062000c78d002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000809000000040000000000008000010084024000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000809000000040000000000008000010084024000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000809000000040000000000008000010084024000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 77, 86, 91, 100, 123, 174, 204, 207, 215, 231, 234] 0x48000809000000040000000000008000010084024000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
