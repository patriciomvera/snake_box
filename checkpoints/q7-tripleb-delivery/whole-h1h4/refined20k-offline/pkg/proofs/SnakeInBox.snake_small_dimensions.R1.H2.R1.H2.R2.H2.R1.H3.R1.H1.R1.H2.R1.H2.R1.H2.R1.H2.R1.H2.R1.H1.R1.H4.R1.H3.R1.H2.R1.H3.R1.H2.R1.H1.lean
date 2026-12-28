import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xcdd94242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11d88a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b124a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xb5d64234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d44c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc658523e)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12781e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xb1d5c2b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c244)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc2d7e23c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb9d6c236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x141852))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x102175) (leaf 0xc9d8c240)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c71867)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x122814)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc0d7a2f2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2844f897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x15623445883) (leaf 0xdd5b324a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe37a)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 14 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13625c49883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11a804)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3345686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4581300)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x143856))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xe05b924c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbcd722e2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45689d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x13224444809) (leaf 0x12589a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xcbd9031e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1a233c668cb)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2cc51833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c718a7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1f63cc6d8d3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xced96242)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1722a453889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xbfd782ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1428d4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb224a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13a2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xc758723e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xe25bd24e)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722d452895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1422744d81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x102a03) (leaf 0xd259d338)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc357f2fc)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdfdb824c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbbd702de)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1762744d893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcad8e240)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de39c678c7)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722d4598a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45788f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd0d9a244)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11e80c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc54831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb8d6a236)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x120810)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba354668c5)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2d459833) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb4d62234)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d88d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23646a899)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1722d454839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f80e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe0dba24c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x125643274))) (.fork (.fork (leaf 0x108a0f) (leaf 0xbdd742e6)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45683d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb024a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc5588f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x121892)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ba36c6a8d3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc6b8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x79072)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1622a453889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbf57723a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56891) (leaf 0x142854))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdc5b1360)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x132834))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d9)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xc6d8623e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e899) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b448831) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12789e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb255d2b8)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd1d9c336)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x10d197) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc357f23c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5789f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdf5b736c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xba56d236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x108175) (leaf 0xca58d240)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be35c678c7)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x108177) (leaf 0x122894)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a839) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc157b2f4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x20220438861) (leaf 0x124898)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5983b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622b45588d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xc8589310)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe35bf24e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb4561234)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x140850))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235464859)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc4d82302)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xe05b9370)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10416f) (leaf 0xbd5732e4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdb5af24a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x121812)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1b235c6a8d3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1d239c728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xcf597242)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc05792f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdcdb2362)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 4 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11b806)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c15f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239452865)) (.fork (leaf 0x1822844f89d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe2dbe24e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b897)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x104a07) (leaf 0xd2d9e33a)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc3d802fe)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5783f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdfdb836e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbc5712e0)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023846c8d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xcb58f240)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee39c6b8c7)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2d459895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xd159b244)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e88c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239471865)) (.fork (leaf 0x1be27c4d897) (leaf 0x134838))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xdedb624c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb956b236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x120890)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da394668c5)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xb5563234)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11f88e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe0dba372)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x73066)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11d80a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x13f677282))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdbdb035e)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xcd593242)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec6443847d09710ebe0f283970e461e8201eca3d058a0b3401e82ed03c10eb651983e30b8615e20ccc82d033220ca1d5c5d90bbe0de21d4c5370b610e9641a8af710650e8e0c08a36874328ec44789c7142e1d9c4008afb10050e7e32a8396873b1ad435d8a4e87331e7457a87a0872f1eb43d381e4872728e40c1812d037d0e460c981df1182290c51e836306a10e3e1f187ad0efd0e361bf834e87170e0c4f78a3686f320f41bc4389847e09040ec43818346201c1bcc84103c90dae2dd8ad90b690da61bf83810c750d9e06380c903c10d4e4e68354869b1f043e281de86970a8c41e8836834728ec40181a3100d0d261b3861a846708dc11981d8868f14d429b8a3706fe28fa11dc23d047607621a2ced71dcd09d613a8d34868709d4699434184ea34c219fc2751a5d0cee13a8d2c843b08746224339843a310a189c21d18810c1e10e8c3e85fb087461e4247848e30da17dc24718690be61238c3285ef091c61842f5848e30ba126c24d18310bce1268c1685d7093460a42e9849a304a173c24d18210b860058c0885ab099c5d942d184ce2ec215bc267175d0ace1338bac8563093c5c8425d84ba2e02156c25d16fd097e12f8b7284d7097c5b8424b96c609ac1258b54855709ac5a84213945a084a154c5bb157616e2153c5310b710a962df851f0aed0a5e38889270e8d0a560f9842d0f9a108a146c0bf146109d669480011a5509a660d8527183909864338295050d007e51880bb003e030212bcb891716094621b8a34849b30340ff8c0e848f30ac61681038a7a14fc51b8103147d091660d8a811839087e6238c490237046c2ae8a32843b30e41068c3a811f11fc0478a38815f2fe45fb8a7b179902065f080af17c5002e0058bf317c22f8c059800b04ca099c5f9808117462ecc5e2800b04ce093c5f9808117ea2f645ed8bcd17822ec413a8ba081672edc53c8bb881032f8c5f08b9914da2e6a005c28d0102099c5da8265174e09845cb825d170e02cc10f8245048e093410e800b1dca3b8c58b400b80162c9210ec21d166509361288b3c848f09345a54245848e2d6a10fc21f16d502ce12b8b788103099c132824f04ba097c5e48bcb176e2ee45d98ba3174a2e645cd8b9317022dcc059824b048a2d4c5aa8b4f168602045a040b396c62d745af80b304d10a361338265049e2f745ef8bcd04e22f145d98ba504eb2e445c48a69171509c65e68bb714ea2ee2135c26b167e07b45a0426b848a2d0a134c4cd1461099e5d482011755099612782611729093e1328267049e092c1228b6516ce2d7c5a98b55169e2d0c03f8b4084cf097c5ba426584ba2e0a130c26104be095c5bb426184ba2e1212fcb6d00062dba12ecb7b03e62df212bc21f049e2da210fc247043e2d62123c24d048e2d22126c251049a2cea128c25104ae3b8c7708b1484af002c5914251843a2cc2127c21f04962d5a10fc247043e2d1a123c24d048e2ce2126c24d049e3b8476f8b12849f002c590424d843a2cba125c21f048a2d1210fc247043e2cda123c24704963b7c76e8b108497002c58f4247843a2cb2122c21f166a09141238edb1db22c32123c00b1635091610e8b28843f087c1228edd1db62c3a122c00b1639087e595821d945a2c9a005ca29163100260048aaf0015086e0048aad001508660048aab0015085e0048aa90015083e0048aa70015001e0048a97001500160028a5f000d08360028a5d000d08060028a5b000d000e0028a59000d00060008a57000507fe0008a55000507ce0008a53000507b60008a51000507965178a2b149507865168a291491077e5158a2f148d07665148a2d148907560058a210011073e50e800a8393286c00541bd9432002a0dbca11001506d6507800a836727dc00541b193e2002a0d6c8b90015069e3a28006834b1d0400341a38e7a001a0d0c73b000d066639b8006832f1cd400341938e02000a0c8c6fd0005063e37c8002831b1bdc001418b8dea000a0c4c6ed001505b62a9800682d3154400341658a9e001a0adc54d000d05662a5800682af152400341558a8a001a0a9c543000d050e2a08006827b143c001413b8a1a000a09bc507000504d6233800682671194003413188c6001a092c461000d048622f800682171174003410988b6001a083c459000d041622b800681ef115400340f58842000a076c41d000503ae20d800281c3105400140df8822001a06ec40f000d036e206800681a3102c00340b78812001a05ac407000d02c62028006814b100c00340a18802001a04fc3ff000d02761e7800281130f240014081878e000a03fc3c5000501d600383c3000901c600383c1000901be00383bf000901b600383bd000901ae00383bb000901a600383b90009019e00183b10001019600183ad0001018e00483ab001501861d0800880bf0e64004405d8722002202dc38f0011013e1c68008809b0d040044049867e0022021c2ab0011010610d8004807f0804004403d820e001201cc105000900de06e8000806b019c002403380c60012018c061000900be01f8000805b00e4002402b806e0012012c0330009008e0188004804300bc002401f805a001200ec02b0009006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14420cdc19b146d080e0038202833b067451b460b91ee28f22bac575146515be2b78a328aef15dc51945718ae228ca304c8f91479181e10d8a168013002450f46058d3e28e2301c61b146918064778a3c817b02f451840bb817628c22fdc351148517860e28a38838f071c51c41c3838628e226dc4db1461108e0f9842289bf137c51844d589aa28c226ec4dd1461135e26b8a3089b31a8451c43a789b228c2175c69b14710ade34b8a3884bf00241d340b3947a254428284e880f70bac03d8c01015e2fdc5fc8c0309d628c45f18be717a2097c5db808f177101ee2f082b717c62f8405982b717c2178403d825f17a62eec159855304ae0ab4135858905562d345318b4e81672f345e880b304bd01ee5db807b177117e60f581ca88db37ac2368dec844f28e434c8ae10d3905160a28a328447088c11381d88117022c04381d88bef1aac21a84bc8b8f31f42e38c7e8183030451843d383da1d341fc83d2854f16fc15345f3862a29022c4c58916c10ade15b8bea86cb0d9475545eb86ca3aa22f0c2b717d9095e12b8b8c8aa7154c5ce45df946a10cc2ecca350c8e187a118cd9b046236722ebcccf0c9633422e9ca41063e0ccc18a45d1946a191428f86228b9f37ac4218dec8b5f0f9c3c045ad8baa05d40f285a3800a07822cdcd0f03de34322c8ccdd19be333c6688cc3152a32ea2c7cd9b0f5e36722c6c635146d0cce4b38333147d162e08082e485c30cc4170454b8f420e6439882e2898b0e5c2a581e4892702340e542e195360c52158c83f1076293a138c7c704df0e3452141f787ba1dea0f7c6d7147207bc0fb8a370dbe28c2133ca3903a20702132c18503060762127c44b09a9093629d85b0848f09bc4218a3a848b07b41e9421f946a188c56a861e843b147430d40ad946e14cc322863881031f343e481de801709142c5821d048e0974614824d0562087c005824f04ca099c6048bf718162edc138808117722fe42498b8a81032e445d2808117722edc5fc8bf717322e6c05684c5146102065d98ba117622f1c5ec808117dd087e10f8bc105c202bc5ea42b185c202bc1588bd917e2002c605458b823e314a122cc6718ca162c62a824518ad162e12e8c2505f60ce4179c11f18a10976179858b056e2fc412e82b117b5162e60382b717d62f845f18c0517f229f45fb42b784ba2f5c5ea827104bf092c5de425d8496087c5e1424b856e162c2c6825d04be1624125458d84ae2e3a2c5c553173d16265ae83fd16bd161e68d80071a3916166ac80051ab5160e3a78d668af715ec5188e190546386a2bdce19115e386a2b1c563147a39f44a98e7a8ac739ec1908e7c86cb290c75383651d490b56763821b1d910b4676780091da10ac610f8bc705aa154c1328ba2843f0b4410f82570561087e2a98ba0823f311c08f8c47043e28e42b18c48823f28cc624811f148115ce6a587311a9906560ca8a368adb149430d455d946e14ec366863c8aa72e6402c8b9a8aa32fdc5fc84ff09f207922a7cd951b5236ac6cd8d9d1b1e2a846c3454d840207821efc3df0af1152e38787828a93223c4448a4e8a8f0d941ab45458c8e19141cb45438c4228d2181ce5f060639822a0c10300b218cc0ca453f946a037c0f2815702ca187229ec5b50a1e037c0f2452b947a23d457888f68a37143432b83c48a2f200451d45138c3228d2287c5b102a616d2286c65b0cbe0e5a285c6db0a6a16c20cfc19f146d0d961b28505147914262b98a328237046c2b18a388a0f050c0ab85b28a0b272c51a450389ca0792280c72f106d06fe51c8177025a07ac0df44fd81fe065227bc07914610bb617682ef03c113ce18c8323149913c64578a3089df200c51d44ed86c60d62274c8f11479139e27b8a4e899f397c4958e6086430c8452044cb81de0b2a264ca41153e0c5225aca3903e2043c0e144b39132228c52744a18a02140c527449f8bc2177c527447f8ea2077a236c853109a0792235c653149d119e4968933149d11966418c9888c710fc31d44619572137a22fc837158a20c2061c0c31461117651c85590d41116e4058a3a88b31cbc4b283ba88af20dc563883483171ca40c588348383070451c43098612293222ac91915ea2472229c51b0a21114674782171d21113e54881c0818b28c40f580c4889b28e40f483ca8873397c73089391276079221bca3103f20312212c0c5146110860f2870f1015107e45083a4817f28c453580be80b301642268a30883b36fc6ea441b9c4a083c713440f9d62103a20cc7151479105e5528354882b18fc51b4411947e1cac0c6840687a30f4475d440f87a23ae2206c9251246293a205c6db0da61b8c1e58a3688130d8c1ab4407923628fa0c3ca37030e102451a42098412101a204c6450c7d101e38c8a3c880b28cc2b981570ae1100e2358422880317bc28843cf93d20f3a1ffc5590d8a17042dc43ef8b82171452743eb9cbe0bc473043e98f462aec3d043d58ef62be43bc43d19d6a086475b43cd879a28c21e7c53b0c690f3626a8ac909ad0f2e51c817b076d0f26098815903c90f1e2d88add0b650f163d487ab149d0f0e25c8ac9096d0f0609981e4877f28cc2b88add0add0ef6394879885970b2454c82ca87771e6c57c879887631ac41d843b9838628e21c0c38114750ede0df8a3880b301642278a36876b1d241d9c7090ef5) (ReplayFast.packedGroup 6 0x18ec297843f072d1a8e299863c8a0b05ec28241b18ab21a8a0a6c1b1149d051e519814714fe0532328c333065e1e62326c3970ca219323aec43f09c613823adc3db04891d662b3856503bd1c7e08a81d88e0f1c1c38f865e88ab115451f453d8f321e740cb853c8e8f15842af81de8e8b0f7412240fd81fa184a350ca3b085a272435044538abe114a350ca3b0e2a1a823a1c1e5072e1c943d1460b947a182430587110e83148c0f2473f8a8a0e5c39ec5230c391cee45f88c103bd1ce6385865e8e6f049c0888a330d52046c26c4735887e191c399c41515b618ea38dc8bf0e351c861b18a428a0b020c282471d924e24a40f246998e161a6238dc70d0d3110262048a428e3319b40eec18102fe07620b3c1d103ba18ba07dc0fb0c25058e0b1816703c11c161b183588a0b07a40e8810f03950db6282836d14791afe240842285370a6c4498a3a8d5f08a411581d88c9b0f1432683968d4f1ca432f418f8326063c31946a1947621fc277469f947215643548604867f38cc708833e8d3b37bc6ff45ad9b9237822cdcdc91bb516266d08db68b0f35dc6c545838b0e160a2c2ccd519d515ce66a8cf08ac732a465f44519952331217ac2f5193101f603e8c728803316c639439580fa31b219dcc5b18d90bde156859b1b450ab615685851b190ab61ca82ad05ee0cec69f43958ae635e2156c395055a1abc6814395872a1a9c6764395872a1a8466b439585fa1a7c66042fd85fa1a7465542fd85ea162464d42f5823e0bf4642411f80fa0bd4637407d85ce047c62e404583e601f4025817900890dc62e6816f0b590cf62b288c103fe14dc28e840084371aec10d888f12ae271c50b4211867a08421a2c39506e1092e12586be84d7092c5f3826b0ac62ffa173c24b05ce0d145f4436588a20d9235bc4510d6d1ace35986b68e07397473647019cb639b237fce5d1cd51bf672d8e6a8df738e472546f99c72392237bce0906851bd66f48dfa8de7379c6fd46f19bd237e2377cde71bf11bb66df8dd68dd737046ea46e99b2e36b2373cd991b591b966cc8dae8dc70c4c6c1427599ee09d2370ccf904e91b7e6668ce08db3332c67046d7999a338a365cca11969002e0058c908d93002c64746bf97ce0b9a125c6bf04962efa35fcbbb17a50b4675f82d086733af416842fb9d7e3b0a179cebd1d8501ee03d8c76855701ec63a400b80f6002c63d425d8556317a03dc6bf05e60ce417d807b04ba309a35fc2ab18c51af61558c6085a33b0416843d19d660f421b2cea306c91ade75083648bd73a742f544519cf21142359ce7708a1154e73a85528af739cc2a943439c2e0d0a1a0ce150681106e709841b0af6387a20dc41b1c55166e6c485858ae635d2189cd4706250c1e6a2830685f3350417c45839a7a0bda2b9c33b0b06161469d85731a9d16162c28d5c8b07160c6b442759a1609d2174cd0905d10ace68282b28b0f3404156433b8d5e0cec2c38cff0b3634422c3c5871a3d1abe67486a799a61a8665e869f994e1a7664b858999020bf663582f5823e3162173cbfd04d5047e2b1811f05fa0bd460f8bfb05cd047e08f8c4a8ac72f941a2cbbb179d095e5a7825685ab2d3412b42d1868a0b4416a8ecc85a30b4476a4345868a158c16a8eca8ac70b44769445188a23a342b18e8288a3114474b45538aa63a2c2b18e808aa7114474a4343868615ec7114343883638ba1a0c3410af638821a0c41b1c590cfe19f857b1c390cfe20d8e2886270c4c19f85731aad0cfe2c28d648627160c6b84307860e0c4c2b98d54862716146b143078b0635ba17cc2f9060e15cc6a943078b0a358217cc5831ad90bde17b82f90ae6354217cc5851abd0bde2c18d6a84eb09d417b859b1a310bde2c38d2685d30d0c174859b1a2d0ba62c38d2485670d04159859b1a290ace2c38d22855b0cfc156859b1a250ab62c38d2085570aac189807b18460be2155c11f189d09ae135830705ee0ba4610426b823e313212bc2b30aa6095c156826b05561622294c52914691a6e74283331d0d0e8610d83a087070dfc1c18501147d038e0ff812301f6038a34cc0010eaa1cac38144f19472046413342a38d320a8c278469990ca0a1a34bc1ff01d2038a341ca330b860f7a265c1f300e6015c022435794860d8c1ab445383fe114a177ca3d05de132a201c1f30805061e0bd8186854b0a9451943a3948627ac4f483a3069d0a5e0028296871b0e34521468197f213ac5fb4675891e17c414a462389762afc26041c59472070454481c48c4328d43118ac10c410d561aa8a42817f02fc06142cb859628f2338c355148519b61a78a428cd30d5c52142df85be28fa31ec63d146d18e631c8a368c3f187c51a461d8c3a28d2332c623146918ee31d8a368c6f18dc51b4663800e1bba2bcc5791465098e1318a3a8cbf00043814217842e25da32cc8f31479195e48b8a3e8ca7247c51f463f923228fa10cc21913f118d600287468c67245451f4631923a28fa1cdc21b073518be34e8a3888d308042344627901228ea30dc805147518664038a3a8827000c209420f841e22ea162c2c51479184e0ff80e28aab08342aa460f83e60112166c2cd14790b261648a3c858f0b1c51e42e585ca28fa171c2e3147d05360a68a32828f051c519403b800600ea0a4c1491465052e0a58a32862b0c54520451183fe))) (q (q (ReplayFast.packedGroup 6 0x6241f187ad07e6170c20983e90e52112424a87cb0ff216ea0c4c8330c7606b40d98189036e293a409ca3903e2200609383b6836f06d40db877c8fab290c51c818503061abc52047b7816a027c26b479b8f360894520479b9472020c409879b115a22ac3ec8287146229043db8a35148619b41c587cf0fa91e6e41588131472020c51a866d14861e6c4008a4109e228cc4258a430cda0e2c51c87cf0b7e09bc51f853108b225942dc83fb02360f2c518484b875e2aec40848478e4620dc0d287a28f6f28e404187b6908b202c421c37910650f2e0f583ca9057204c51c8083105622ac51881f1076e049c520482b902628e40418a3514861e6c3b88a409027290c51c8183030a1abc520404980922932408c39703ca1c8c3d1480b958e110c3f548098e221dfa0b3c167044229020b3c167146902de2b880b70aed1c864a8838e86972b4428441678e420d2c0b38a3901061eb452084f114660f8c1f985c3092a104a403ce450fe7395c73347719472049c22683b7146e07c42258a30838b29042788a3307c628fc51c81c50662049c0eb82e3076e0c540f88959055e28c451e83f10a4a1dc426b4721948628e40c281830d5e2902123c24703c11336359857b07a217ac179840f067112be51c81d109690d2e0b38a4314721fcc1a587d9115a12bc51c8a43030606143578a40895f19b42fd879b06da1c844008a3d095e016451c808304de011451f8a410d5e06fc51884cd08b112be51b88070a4612ba403c39703ca1c8c1f448058e460fa23fbc17b146e1f3c5638186834f069c30047e18c8e07923efc64708d10d2e3f9834a8fab17ec1b68a430cda0e2c51d837908420a6c57682a30c361e6c07b87ea8697290c51c8083069622b4455828714620a6c3ef866d0bf629041c5836d08421edc3e7434b948628e4041834b1476290c041821b14821f540c181850d5d1f56336879b0716016440087eb0f9e16fc1378383147e206c41f84590a6225941f483fd07f6002432b83c5146203140b687f6869728cc3ea8287069613c452047b783d606fc2f086af0146132a1a5ca3b02f61f7c51b8aed069605ec51b8a3b0f6e112c4f781870a8e1f821a5c34b14611fde35a80cf0cc51fce1128a408fab290c51c829b0fbe020c2788a408ecb2a7414341679472020c0b387f30bf6201c0b387f3148628e404187d51482049c22683b7146e07c451888ab08961d923eac1670faa1eb43f9866d148628e404183f30fee22b457982870f3e0a6c520896d09e228cc1f185c30efa1e044ac8709062a04b408d86af0b7607cc1a347f787e61eb43368a4307d211643ce8a410e5228fc4b5895f09e209bc5198a370436170c3fb84490f962012403ca3b0e4228f451c8a4109e228cc1f189510a4a170c2ba83bf0236075c0e0480585521fe62ab855b03bd1fde1c583691066190c15847f3948628e40c281830d5e29023f6ccad19851f463be8aed0efd1f2e3d683f30a6a1e740ef85950fa11de621684228ecb28c41f884d482cf290c51c808302ce1f644568a9d0f961d9451c8a43030606143578a408ecb19b42fd879b10020db43908a3d0ef2148c2578a3704de0e0c51f881b0e3a29042788a3312a21d943004779872e079439183e882cf290c51c80831476059c14d82a30fee19b41c587791486059c51c808305361fdc2fd836d0cda0a8c51d83830fda0de43f981c50a0a075c3fc8a328ef328dc3bc84430fd61fcc32281c50c7a075c3fe47658eca0fa23e5ca9d115a28e452180830f9628e45218183030a1abc52047cb8cda17ec1b68721147a1e6c02c88010f96148c2578a3704de011451f8a410d5e06fc518880387f61162257c6450a8612bc30e48018212110c1c18a368f970e5c0f28a410e2213c43c1895114651e6e521866d071620b43cd872f0f950f06518844b106606641e084da8f3728dc3cd86470c751ffe219880c8ffb050c31047f98a3e180a3fbca39030606143578a408fc31f8451d434b869627bc5638547030e1f861bc861b106a10cc39181e482cf28ec5218a390106059c3f08a4082cf17ec1b684210fe607140eb81671466147c5208621024e19142268a368fe7290c336838b147628e404187cf04de28fc29889650e5e195c0b6816902b616cc1fd86211462075c0f585e08fbf05ec51b8a3b0fe605ec3ef8a368fe71f3c21083791582189c38781e50fdf191c221863a8fbb28c445587dc8fd70de40f28723106d1f865218a39030a060c35747df93de2b1c2a3818708410d2e4568a370ef21f3c22181e50e460d2a3eeca3108960fec26a47db8852108a3ecc08305220a1a3eac2251481169651c83b7150e178206fc3e30efa037c2844347868e16940ef87d187ae09123e7ca370a5e191431e47cb84de28fa3e1c77b01a21e0a210ca3b07020de421984208f6f28dc2258778897f0f8427284be8f6b0de40f2870f0c4d1ec652081190f5f290418f84c88f3728dc0cc863b0c8a07923caca3109c6110426d418782f6061c51b479394761c544e484ee8f1b0f944a8877a8f0f22441f284350d7212e23bcca37106618ec3228378830f14bc0c34777946e14ec22589e90b190db64e6836d1475048630181210a85182e51e871d0c151cd639a8a368eeb1aa422e477386660cdc3cc477181b615ba3b4c1df0eb209123b1c18102fe1aba3afca370c7a) (ReplayFast.packedGroup 6 0x3984181830882e7333c32e8cd082e305c40b98a4c81e303c42938a3293030bc41858a3f03c224e44c049979bea399c7028e570682265644a8e448c0f1ab44a78606932710c40f24991947e0cc416f492b947e0cc417242ff85fe24ac51f498f8922123c0ef40bd817629bc05e498d80b220b207ec12301f914a651e85290c01262e367858c8c7f28fc3298ad90c7d26263558987886a12e24c2c917000607824c1c02703c1260600181e492ff1cb432f4945913a1162280c89d0a011a7e34f8a38923b07bc31e48d98e4e20c21d8c3e507611a7e366869e80630a3401880ba81e303c42948a3c8bdb1e0c3e181a503c905f62f6817d146d140e51c808311b105be63e8c7f02de05d40f044dd89c6140a1d3ca31074e2b0c26e474581960334526435194860d8c1a84561890a15841fb8744816728f438580b291e7023404784d88fbf1f7c0f248c792be1eac43644cd947623cc30d42d5899a0b5446344cd947a0b5472c8703128a133242cc46f09b11bde16a88588dc70b5426646bd923a1bda19fce31123a0cfa20dc91d083509a613486bc8b0721542c142f990aa0be2183c855060d0aae42a86e284bb09a4155425784d2097203ec25704d201f203dc26900f50ab6134885504ae0ab217bc25704d2215417b8db6872b095c134839485eb09a412b82f4823f09a412b811e85cf09a412b82e6815f09a412b80ae85fb09a412b82fd19891b2e00586ca8d670b54359436585aa0d9235bc2d50d6d154e16a85528af70b542bd46fb9c621bea37cce310df10d0648e834086872474705834292fb38c471a48959c6238da38bc47508f2077a1c2c8950c0d082638b8209147507ee1c2832d054207ec12f497b81fe184a4bcc11b146604645204977825a04bc0ec49758b22328c656465d8cc219740f24973946a1794323821e92e328fc0f2871d0e4a101a445c72b1115186630d8aed0c3125be51880790181259e519857915a6142247ac88311e925761fd89650f312566221883089d72fe42758bf692a72edc2398bb8928f28e409381e9038d25167338e69099e393c72949418d7215c249ece5f122e3982492ca3903d601dc2f0492384ae09a408f85c708c9247e44e8878846308c46c78d731af5246e1e885eb081e246a42bc63715c616323dac7490e9a077a2f6c5ed14691b264958301147d002e13486c910ae31a434d87b50015215e155800a8d3705ac62a426998361a6c60d8c1d10ae09a451a485781e228ca34dca3d0a52307216ac69b1481095e12b83e705a9215642a88571475247670788971c19246e76282d08f6b097403d44838f6a28ea222c483088a108a42eca3900ee07c442e49198b8e315a0cbc197034a20d248bc947128a079248aca35146e191c2ec80f70c7512be51c8077095d244e3cf850f072d242e241848703bd1fbe3f78a36920b27bc33448fd814a036c26b48f989b6028426a44bf89ca0f8425f8abd097523de51d871711eb10d427748f3957e116a478c8ed157a1cf2477ca3109c610fc26d4403888a100a39eca350c8a1cf2476ca350c8a148c2a148e78e5e2482472c95306410efe51989510a4a0efa190c3211479238e3be81a10ef5056630181590c3d238651883f10799034606e80d1096d0f36518844b079923760aa85b291b70d6c1ac48d99472074408c83b890130e5c40481e491af16fc29782a88fb30e5c3ec48d5872e079438887828fab1f543c148cf8f5a218a466c37f06b1011602b8044854b28cc2df851f054a2ad42bc405380a6011a461c8c3119a09aa400ca3903d22002466c1070262135a465c5bf03c9211e4168847106e04240f248c983fe077a463ce590e061334462ce671cd20fac7268e529187042c07b84d6917b394c7314463946a191c219826b946a1874568861e849728dc1cb854508c502be12580af04d500be017826285770aec172477183a21dc451a48bb9af6363a2eecc7d0bba31fa45cce5f128e39820b5cc7d02d631fa427c84f146d117e1bc845f074a1c9c22081e4916f14c431881690b7122d67208e529097093429d884a8bab31f42ea8c7e9167329465648b1946e14bc2dc8165082922be51b852f0c7a05942dc48a78ece13ba451c63b02aa163244cc45b024a13ba445c7090cbd22060bb817903b121ee0f183b890db1e74579879e90cb0fc43ce486387c625643e848618a32077a42eca3903a2043c1dc485b95760eba278ca350c8a13c22e6cc7d0b9a31fa42cca3f1c9e0fac37e8e571cce133242bcd37041234e242acd370e2e34e2427c443106604d431d484d906e0424416484b814a16e2415c63b038b190c0e247d983ca131438787d5956a1e023e5c3fb14611e6e29189290c011a8e51b86450d451dc62928a3289e328d40eb81d10a86147c51943478a22077a130c15b0a85059e0b38225148107163248a4e836f37440d9cde31be9011e023860e835b37d470241898892077a0b3c167044229020b3c7d50cda1e6c0b38a431472020c3d68189115a22ac57987d904c228c451d8a4109e228cc1f187810efa1c244ac881307e6170c3cf8413066617cc08d812d0b761abc0f98495068d06263cd87ad14861f54336838b0bf6059c51c8083031228e451a8a410ee2049c416844d0e5e1cc42c68103038906261f483f314821cbc3ce84f1147e06f44af8a3304de0f8c2e18a370826)) (q (ReplayFast.packedGroup 6 0xf2430f4a7781d203ea53aca3b0e1e295a538cc9302fa32524baca371976331c4ba4a6f94860d8c11a85fa94db290c11a835091eb37d447a4a6b932a395a38fc1eb17c1182651e89270c11161608e871e8b0716142c1424588f61d5c1224a6987f21e7a533c7250f3d299603f879e94c7333c0d48cd0933706ac6518cd1195a266a52fca3903d602342d24a5d83d604640e880770395296e4188b01105d197e0ef85910cbd254e02c80ba85cf0b9c047cbb71772254c0478a30940332bc661898482fb05f45008a3894b3106c6c94a579476224421a851694ab0d8c1a88a930cd123d64e888f494a70a4403c82868d1b339c3468ce494a317bc2f881de85cf0b9c05784eb17c5292e51d887f08b5292651c817d0bf519ae360866b0dbd18c62038af70c6127de0918129071127be08e811507111dde51b86db0eed00f651e81e1040a00f2113ca390d56089a42ac0f1133d1a5e1598cd919dd051e0e6814685d317644f740ff81fe1a5a159c855056509d642a86d7199209d466e82ab19e61ba4174841d08361bbc6c986bd1b521bf46de89f70dc5160e42a8582948f215417446e190aa1b82522c85504e90ab642a82ac85ef215417b4a2f947a0d8c1664a2d893e15ba515c61f0c0612dc05083c89453393451f83411cae0b543818e410dc638f42678e66944f023423987dc900f0d841cd46eb91ca0c7c47183e51465153e6bd8d950a9e1b946de86eb1ba21bbc6f186bd1bea1bf44e888070dc522ce66e83d90bae22ca48ec3b9089e2472364c397098a0f8c3e842ff85fe1b240f049bd87e626f2512c38b06fe195a32ec65d1469288e4f4844913f9288629885c90b71251e51c894714e22002458ca3711622b1c4574a1f946e1b344d781df0a6a10522f1cc7d0bc631fa50ec723107a115a287c3fb0da6143a3dccd9b0f7236724c2ccdb1946158a3face3b1c811fc636489848fbb1f7436d8a308c031fd43f8860094371d5c1fc8798943328fc3198b070cad1dd62f28a390d9a1a7c5678774942f1b6c29d86409303397c730893b130128562bc8ab50aed284e16280f181e228d2508c06d00e2120a2dac3f30b8616d24c9c9931475261617f8984924b0de449284430749283e22384d49327264c1c04a0d8b7e15d2505c6a50d8a181227dc51f0c8a16fc2aa44f589ea13ec21c485599fa1b0467d407b90aa01ec5048c7080f701ec6454a0998fa31fc5478c689303397c4c08e608eb711e43ad4a07947a1494501c71513f7180458384e891f31b3436d89fb147103b6076813b03bd17d622588f8869f17942fa8a3714860dfc11a834e940317d451a4485890212140ef442b8856108a4fec82d15f620ba4fdc08d146127e6132861293ef37447338de31cae37d44e8899493eb315c2008a33190e32240b58c69067527ce51c808303a2113e51c844f07710f2e1e58a3893df05640f2489587f622524ecc6cf08de136a31dc1ef03d218ea4beca330b7e14842bb492586f2079439388368f1b1c2c3c648958db609321e6ca3111560f3236fca39038229dc0e346d78dbe1b5c6678cd1198e32ec54a8cb8839305ec492414d8392053239fc9c914691bee5188be112a602ba37cc73f14690d0e1a186fa85f30d0c37c42b385660be212ec25d1915215603d8c8c8df7225437d4341912a391a189c3411bde380a183c30710aa0c4c6c248b7860e360220dc3071afd0d0620d897c8127381c1a040918122024a239c08f08e628c21c3c9ef070e28da246c08f091a28c2360c6c11469122e047848b1461196603586588fef22dc51f441182fa1fda0c6c18d0e56104456d8652937722444ec488b937628d242cca390da621623b8c7491115075e0e881d70ee215c2478c8f1146927c63ba8a388d7f17c421686be8d3322fc34c49e3844229022c5ca3f06fe162a1b7c36d06dd0c261ee830893030c344c043d387a628e230cc6191475157e2f785190abe144238dc7c90e35082e1048a29041510061348400838707bc36781c293c328c402a80c08a4f17a429349df83de07ac42bc857146d277645688ab113a28c4046828693b310d44ec49db87c21e024ecc715139220324ebc5190c05274670283408cb3196451e49cf8a6a179c4df49cd83de0eda4e5c535137d024e04981d88cb31c742918658937f147428849bd8b8616da2ddc0db014216ea4ddc5150c8a19924dcc17b1199267e51a899f0c05149e2168526936f024430740c39462030453280c28d7b1af437c49b5899e28fa08fc11f05ea11940b58c6884e709cc2e78a3a936737c44d8c97d1c02106a49fc93f1cc1232e2e188ca935f17fc2fe81de84e737ac1398dec81a72fe45fb80d309d628c20d6cde3035a0d024d6c3eb087228fa34ecd9b1542367219fc69d067d26ae51c85590d9a181223fc75308fd26a6452879d87f61e724d3ca31114a135243cc88310f1269651c82b7159618124d1c63b15ae18e21b6c36d1469268651881eb0181045e23b84290bd2149a089c113022e07624cfcae30a25267651b8cb90bae266e6618cd8928328cc1f289409333024435748f58af6201e44a88068faf399c2bd42e591ea28ea020c2df00820b921e0ca3711f2228c1e043cf879e28da2c8c7d30fae077a293c7d70892108a1ecccdf0b2232e466143d3838e29c41db424587f2156c1ec82448613156c1e943039cbe) (ReplayFast.packedGroup 6 0x139e72f8e61126e398421c84f51262139a186c30d14012d4e4d88df116a337646ef4b3f86f21c7459f81e4932f37644cb449382f607ac249423b86c608ec5494b299bea2ca25a7c44310712d363d683f30f4923664f487e106f223625a5c1690cad2d263778de30d7a37d44e88b479c9a28fc51e8e3b099e2c5a3f9c6fd0fe52d165488b4386f226ea5a0c46508a10b566ef8df505a9107e037841e94bf297c51c447388e6169252fc17b14bd2cfe39387130c692cf651b89e908961b6c530c53b10ad06de54e81b713a1229e3b588a68297052c530814893eb27d45504aa7932a2a9a58dc1130bf10c361868cd890bb0764440897a8df71bec173885d179929fe3608aae93371194002899b02dd03565fc80d517ed0b4e16982c8858f0b1c51e42cd9b9a2c6c55442c7859a29fc163439b86da0d8c2774327864e0d7c1cd4a7783e2072a1cdc29303b60e6a086c10d14ed012651e80cb019a01241b34b3b887238f458b40d98e1e1e9c3c040d797ee035c06c45b3923a1b0430f454d81b602842d9430d8bae32ea0d2ce5f1cc210e4186830b0a9906863928a85034a06844064b398d8207023a0ca3f124e1c94329450d821a1432295c7410a552b2e0fc80ba92e301d4036807112e106ae65d8cd9130a2b2c0b941a9999e33440b981ab0352168a59bc3411cad2cd60e681ca937f1b044cf47b98bce26fa3d9cd9b1b3a1ee43d94acb8baa1192077cacb097101260778048895f1bec17384af1799099e51c808304cd2cce6c78aa4823f26cc08f4b3199e6291a597c5e50d5618ba596cc8715410dc61b88c7e888b10b42224aa59b4a2a92595c33b08c911162f48444852b17a414a4ab191222ac258acb151cc10b564e88df105a9153e160854e9653274458b4b279b521bbc54e86bd1ba2265e37e8de3132d2c962328cae85ab26c416a4b2388ca158a26fc43f09bd2c862b18582963f36945528dcc932f265c3714b1d800a154248dc9951d36246a58dce411bbe26ca159ccef05652c662328caf1985246e72b8e670af6246a06cc0d91499024604881ca962f1bf44ca87f38fe61b8a58ac30b061a0782558c39715612c4e1f0877c96230de440881e5072e2bcc38786348b7f1b3446b42ff9cbe0bfc73045218b7e14842ba49bf8a7226fa587c1e7051914360bf8a76880b147c35484050aee0f740b28a510c410e7e286839e961b28fc299893b0cad157e1b686f70bf603a41c445378a6e157a585c9c71386293a584c1df0d7f111c35f4b0590961c72581c5870b112c06384897e95ff179c2f481de883f01a41bc8441083d2be64208618817b02f45184af786ce02fa57aca43046a29522b6ca35139215b230acccf0c2a334201fc3b7007e0702570ca3f0e4e2b82578c6d500112bae0be83b689b728c4455844b09b52b9e0f5808d076d144629a8510880f0b34164836d080d2b8649c865695bf28e40468812844f28e4528822695bb1c5428b495990822562215c5ff08552b6e4e98a4e87a707bc1e94ad9946a272456ac525133d2b4e04683ca95a30e3451f4acd88fa11c41e58a3088ab2b6c22a48ef98d223ba565c0b509792b1621a821d939208723efc3790fbd2b0e23c8717069a1a9a55fc2650cd910ae224842a91df0e544774abd8f7e2112353c70d0d4d1e4e21a87929513224438a877a91df119448c808e88ab01b4038845481e703cc5444609947a1c4c30444df80e201bc26e84df157223ba22aca3f0e3a194c22a87250a66079255bcccf19b12ac63e883e109892abe283851311bb059446e4a9b9536079246dc37711b52ab605084b6955724c449b8a4e950f11ec1ed84b8950b1e7c55c87a2880717a42014a7186da0d4c16782cc8f671ecc0f2487b9472073443d45eb8e5e17aa1adca4306b60dd433445eb9156112c4f489fc881f17ac2074a2994860d6c1bb86708feb0d6c1af8a4c8def0db44e482c48a9f2a14543854e85ab2a1c514411f950e0d0416a86f70fe9023e538808f023d09d65428a8704e92aa654382d4924729c40478922954f2a1c37b46e3950e1b8a2c4ca850b111bb654286ec883b2a1420e407d811e01f21cac08f07290bd60478a7105e902be04780ae88cb29c423242fd94e2023c17e46cb94e21b2a005ca710016328465b43d1950e0f42207ca87081d2a965428dba954729c464f4aa194e2327254eca851b791e4e448879295371c943a18ab90f3d118623084da942722ac1fb87988f23087c50940d181a20de40f281a10c4d1e3e16682cf0cd1146e1f9878f0f220de422b439f8a360e7c1e24a2b87c228ac4364a93948619a454985fa953327ac4fe4a9788de13742614a9582b20e02548ca3f0a6224a431847e18c8a1f82309c0e90c252a3e239808d0c5d284e30f862106da284a203c0f10c050bde079861282db28fc298816d080e056c289416d82aa05b4203404985920124162805d0591016e51e8a4306b619a402d82cc855b29c4542808f055a162434e82f692372a1c35b891a85ff0bfc1008916951729444f84573800e2932160c57305650afe15f82c104c52a2607286128d3b1a746c34a87950e28fc75689eb1d5d2a1e75683871d5d2a166d88a851b621f1c6d94a85947608e46d94a8399920f62540c42f14fb29e453dc4bd15661302130c16d04c1185632581ab146d0f2630a85f7097202d41e44a798c06)))) (q (q (ReplayFast.packedGroup 6 0x267c2918379072e2d12222ca370d9a1d243da87590bfa14d42d888b10a350a562228a41052a28cc51a848d16fe27241988a3f066e1a643a5887f0e2a0ccc44e872f0ffe1e8c3b987ad072e0ff4141827f050a1d8c38e866d144a0e2c296882d161201645658a30891b29041998295066e0cc451a848d146d11ee6f8809288ab0de45a7410f80ee043a222ca41052a0cc451f8a33146a11140888acd137610d44e4869910fe1154355898916ae0f840ac837888ab0444142844c888b28dc51a84351392290414a8331147e1a643a5887f066628cc110847b088a1aac2f2898912e605644cf83e103ca115455844458d3228e42228183030a1aba22ac8d308a9111621a811110fe2b7c518844504520a144d48b71038112364e4874b147e21fc38a889d0e5e1ffc5b087a30a660e5a14aca41066628cc14a848d100e28d45c584b9153e290225cca3f0d32272443f871516ea2274216867508b220341f984b8971728e408c89f2971322dc6c941b79b5206da5c3cdf301252e161c48a92970706042654b8187e61e7a5bfca39023227ca403ca41065e28cc14a848d100e0ccc44e874b0e2a21fc51a89c90ffe2d245bf834f10512dfe3c98a3496f31ca43ac4829886a1aac0ac4807947204644f9448d94820ccc51a8b7f091a28dc51a8b7f0bca1b344e4871514820ccc1978b78891b28dc51f85e50d9a20a43e78b5b0919076e0ed880696f31d2c43f889d16f21f3e51b852f0c8a1f3a5bfc295148228cc51c811904ce06140c186ae96f32d243ffc8410ffd2d261cb8811168b0fcc4364b39867a077a1a3c759068d2abe5638414903b0fcc210429590fe2904199829508fa28d44e4879313762dbc4c483e1103a21fc23e898907c21aac21a834f107a29f240eca3f13762d1425c86750e751cf60f6838889432fe42508bf6886310c4420880c8c5322fc58044b9947e0de440d881d16f10ce620e8aa316910a565208333146628e408c874b146a27244dd8435052a28d421a89bb139228e408c887f06660cbc114822b050a099419c81c10b4a1b040f78a87097229ec1f081330e7a28d44dd8a3914be18a451b4295947e2a7c187822904560a141328699067207042d286c103de29ec14a8133146e297c39e49a9947207b4543826516711cf651889a907f62abc1cb4629946a10d44e48b7f06f2045c0ef85e70e790a5651a843510fe2a1c25c8a7b07c204cc51f8a35139214ec4cf85230a3a07940ef8725052a17a450c86290f212dfe51a89c91082227439487a3072e1be4291866b133d11ee21a89c910fe1c5423d847703be14742f3821d0c3a12742a2878089d3077c39d851d09d12df613281d103952dee2f287e10c412dd6397889d067a2dd242ac6850c410516228830c815302a421a86ab10aa0512492c759124a077a5bcc53114312dde0bf838c96eb286c0ef4b7383020e32492c3f90d9a0932414ca3f146e06744f4853b10522862386c70d12fd1c6e2f287e10c49123651f89e90d9a14ec4928a1910961cb43ac4339910610d44e48a390232123423d8acd08ee070451b86c1133e148c28e81df0e1a1c6c4068a3f113a0de439483f30ca10bce179833892e328fc29d8b6088ab28fc22a897096e3077c36085e704392ade51c85e50d9a13620d5c1ab156d1f3e20a8ac70f9d172e4ce82b28b9317242e58a4e96df22441ed89888a9f106c2a74b6d8866110c2344b6b85b619b2562ca350bde1aac5624a77815e2f8c42cc6ab10b1043e0e8810f14ed2da6057833a91c3364c3efcda9154511ce6ec859a874f10d4518844b09ba1f7c51888ab11c20fc40f78473074d2d9e1c4826e96cb0f8453e43cd94620fec36d83cc964328d465185d7164101260248a3c96c706947334b61947e27a43978a1896bf37946fa4a9d90da027c3e84a4b891e1ef24cdc7090735261643f8a4b0c4f2b043134835908220d20d5ccbb146e06ac4cd8984885711d4215437186e231f23f8ce5f0fe239824fcc5230aa91b8600a89f889bf137c51843078dc20c1a522ca45060d0aae37082aa87a3291415542fb87a20bea179c3d105e51bb654e86ec96372a746e94aa3953a374212ec25d154501ee03d8aa2948f33d45234aa199122a82068c0d11475184603b8b1a879318441e4423b8476290a597cb2f147114862908a328d4f1f043534acd891a2b3252ec17b14b9295652a8a42942301d45084419864a239418f841907a91bae18e86ea96bb089452041c9839228e24ecc9d9146119660378658831b063451f44458f9a11123dcc8c10f71100e21484028f271e4c51d466b82fa19aa3bac775147115863a6856088a717f4460853908a5084e398821281db0274076403b804e00ea47acde311e92c3e11a8a529613284c58447bd90fe247a3ddca310e8a2c3c52643058f7a1eec0e24049819603343a280490fea0c14163496f94621d144b74b5b946e17fc22486cd079d2c6e0e88b1a94431b14510465b8562196c5acc93504311d9611a82910ec91ff60aa87fc95572aac7304b57912226241ed8a50931728dc225898a96ab09443074b3b9c9a28fc38e8b3a962b161c2c48dce8c6328fc494852d0c612bc602b80ba843b087451a477988921de2530c3790705280658a8e5e926f3394159419d946e27a43668a6080670654019819c9263279457844f58a1a0e22160ccd90581) (q (ReplayFast.packedGroup 6 0x29dc51c413d827a0a0c51983d91472046409e816b147a0c7c199840b147e1324401889d1462297c3a78a3f0e5e200c5188a3713d214ec32b8451161a056c163836d1472046451a82290456099436f8435137d11465a684551691101e51a86450bce145430e43d987b20a0c09e43d9946605ac09e850b147a02a431883d9080e29521ecca3302d604f427a8a3f0c6214c42e6806f00d6142c51e8ca3146a0ccc71e8a9f147e1cbc2c78c5704ae01ec6588c6918e22cb46568cc907b239bc2e7800b0dae28cc6c3880314622f8c52e80af19ca0cec5988465060e114418686e9056622dc6c98da90dda29546e182210ec635cc6bd8d8f154a2c6c3788dd91b9a378c6fa82f91d3619b46ec8a251bbe11ec59d4631946605ac09e84f5147e28f451a850b01520ccc43f874b113a1cbc5a6842115e913d628580a906fe13d4178854d82fa19b227ac32f0e9628d405483330a0a13d2285c283147a0c7c51a8a370bca146c366850b147e27a40ce844306661d2c44e872f072e1e941f987ea8a1728dc51e8333065e0a543a5889d09ea2d241b189050fdd101e51a847d05e20b943848b5685e320a451a42d3872e2e020b6c17f01fd04f6519816b147a0c7c51a82d3027a28e4115822904ca157c08c84350e9e1ec451f833310061cbc5188a5f0dbe28dc360853b13d2267c32b80f102b60b141b184f4827b28cc0b58a3d063e28d41788891086a1aac09e8241046a284435781ff01d20b1437b839b0e121c5c285413d946605ac51e831f146a0bc421a889105a60ccc20380a90a0a2a7c51a8435112213bc38486ab147e1cbc2a6816d02b204f444c454d8e9e13d2203c6ab147e28dc28d819d0d9a179429d89e90886101c570844503c9142e4c48b5716c9141651e8af4888b0f842a684b685e30b4c7378e4d147e37f462b825718d231c403d800b146605ac51e831f194632c436b8a35066638f417889ef048208d43d786af1bb2370c6c3874f044203a42e788030b1e35cc16486f714622f8c0578e9b06762a846568cc907b20aac374841d0dde1af42228a5d19ca2cc420d8d931b522a8c6f18df513a2265472b87030dc6399c730893b0a15111628d850a85e32a7c1698a3f18ae095c6348c7102d628f451a833310062f8c057833b15420bc40548a3d146a11146ec858f1b0e315c12b807b1466328c6588cad19920f6400586d7147e200c5188a5d19ca2cc418386e90b9e39bc6fe8a350b9a1194228830d056601bc51e806b135a393471e82211ae6106c6c98da90dda1bbc35e86fd1af6363c5528b1b1bc637d44e889951cae399c3718e9a888b1d3c27a8af485e3200c5188a370a3606745ad86cd0bca110c1cb84451692141443688ad11222b041f98b0f090502a61b68a92814f28d405380a885a728cc0b58a3d063e0b4c1978a3d063e28d4199865304821abc31880e90dee0bc2329c333065e0a54178837f0ec619b2169ca39023208ac205838901d20b4c370440b947a0c7c51a8a39045208ac1328a71065e04643a784350666102c51a8a71086a0f3436f86c1133e03c416482cf0cd9102e51b837f14be03fc2768a31133213d41fd840b14fe0702178ca350d5610d451e8a370a36179421585d9072e101c22282f110da0fcc5884631848227bc3b180ff0d5d146e51b86cd0bca1f3a285c52d072e21b41f981e506f229d2282c7cf146e13d45298363115a241433a44f58a5a0e5c28d448d94620fec455875b0fba142c242429586da1e3a0b5ca41091a0a544038a33066228fc19b8333146a328c37c82211cde173c6ec858f1b0e35cc62b825700f6002c65886d71466141467283d10dd205ac5c5863117c602bc2008b2d195a33241ec8b310836364c6d486ed0dde37f41158653046a13d46e18e3b15461af46f18df513a22d1c74d46538ec61d3c51f872f13921c543298b070cda289444887ff12ba14c458846538ec61d3c51f872f13921c5444887ff12ba1c74329838b0cd925763d6886d013e1e02318ca3f0e5e22ac35f83bb07e20fdc39d877103be18c41bc83a508820e5c59f480794821234198833312e228da29eca3904ca099a246ca411466123429e8807147e0ccc54f86f9946a26ec41e8715139222443ff88031462297c56286f90be21ed431488988df328d43558ac5086a272444881590c06187c37c83c908ea1ed244cc71716ad201e520848d0ec6201c11a826e900f1e4c51a40d781ae2fe229ec48d052a290429e8a3f100e22644ae8841088222ac1d2495d94620a7c587881d1469226651f88410e9e1d8c4068a31113208d458788ad070619b2403ca41091a14f440348039156200a44cca35103b2724296480d8e5e22ac4ae4807947e0ccc3a78a9f0ec61cbc37c89290a62289433682350f2628d237cc39710da0fcc59f453d8a7a21044dd8a348a7b290414a848d0e7e28cc37c832f17160ccc3a78a35069e14f45188b0f115a10d4355815916911d6e36985650eb21214507453d91560fec29e86bf16f20eea37cc793146914f636988ab07f614f234cc3f90eb519d63f78b488a5b10cc57c451b90da224440e44b9913217b422d448d948212e451a8a41066628cc197848c897328dc1998970891b26ec21a89c9112228dc38a8431107a123435585e508560ba437c8445168912361e68435139228e408c874f045208ac13286df0d82) (ReplayFast.packedGroup 6 0xf941ea4627947e0404495449f90760de41f1849e83ef1d4c0fb4527891e149a2edc05916a916ce51f8e4f07d622f21d8c4350761157e244855e8b1317bc4eb458788420de4313455f8bca1b3c39b44c98252132229ec5db0561065651b81f903291456737857a81f303e4495449f893e1422285c6370c722ba451b4505927e397a281cafd0f9a020423f81f6836f2d1c20d81b689eb2724274424984b609242fd4195946e0dfc0808194849f1b3c12744c982460762232ca3506662b141a64145994632b40a28a3488a339345b58e4e818f28c406389e0880f3364523440387da1e7a1ecc7590d31029e0538a408787106c47041b79b2606da1d3c06b0a461c6a199c47916dd03d617380f4864b1ccc51b424d8d8618f2053ca430092093451980a7063e23941928a3d0e2a2b14164834c814f029c19b8a37146a0c3c12685e5066228fc52180490e9e1aac21a87910a8a1cbc3d1882303390a564488294829f053c146430f86662902126c0a7049a0cc452042ff94720744133808302fa2472168cafb14ad09360538a43146e290451f8a39045208ac1328adf0bd628c209ec22b08a104ee6d486ec81eb100459640b98886215a053c0b9146e029c2f28a3481db1c543bd40a7827a02e405380ed146e28fc4b48a3302fa05d41268a350bce0fe41a640ed946602e40538a3f12d204f4520817d027603d451b8a3f0a76290c121866d13da063c44881df01da022416887dc85f71c543c242d19472046451a8a3902fa1b7c33581d1130d02e651982fb147a28dc0538a3f12d202e436682d1109614ec09e8a43146a2bec4f488b1079e110c0f28ae10e1e0b1c1b6836314ad0bee0538a3f146e25a409e80b90d9a28dc51f853b13d20f3c4138a1885a302e409e85670aca0d32166c6c103a210d454340b9948228cc51b8a43017207bc36d8a31010a07bc47c83930d5d021651c8185010a169214aca87010109d66c3858f160502e609e80a7044a28d451f8969146e1f3c4f483cf0fde208c3a78b48814f029c1108a40814f029c1978a40814f290451b80b9014e179451a40a7814e33942c78d871d3635cc09e8a43146e02e462b825718d231c465c807b001628cc51a8ca30bae32c436c8cc707a233743748b310836364c6d486ed04ea056c19d8aa1195a26741598d7b1b1e2a9458d85cf0f8a1efc3788dfd1bb2378c6fa89d106860a543da8e6f158a38f417d89951b860b3214ac7c50f8228dc366896d052a209456388210f4619442a283d8852b28dc16887ef103e208c489858d07f214d41a64275827a02e42b385650699029e520813d0f8202e43e28759146e029c2fe89af0f6a1a62053c891027a1f0405c87c50eb22bec5198a43048628dc366896d116209d43e287c114660464121896d014e0a5456287b4852b1d6434c8ac503bd029e51e831f146a0a543a780a70d56177c4ee8b4884eb09d43e282ff158a1ed217fc7c10f8a1d6434c8ac503bd09d651e82fb063e28d414a874f086a09d2162c28b053a0a1a13aca75078502e609e80b9148628dc5198275058a2902164c89107b60f52162ca39048605f4194832d023217ec336836d06ea0b3c57d83cd144e1b7c335887b146a074c5268ae3086a0a74289828701e2096418782c90e2a295a13ac7bf027905d60f788f90b4902e65218a39027a090c6738c5704ae31a46388cb9146e01ec0058a33148239bc19781191b0e0e9c2c78d7304ea28f471d87151d36173c57d87bf079a289c6fe8a351946175c4e4843514ae32c436c88f1198e0f446ec8cdd0dd22cc420d8d931b521bb437786bd01720cec5508cad133a0acc6bd8d8f154a2c6c6f18df513a226545548e41136237c46ef8dcf0b12161c162846518fa31fc2ea817505fe1bfc3718e671cae393c4f4853b0b66191c2a28b3e817302bc1738be3179a140c05c8a5284eb28cc51c8a4314820e9c6b9832f0b1e361c08c8e6f027a090c6738c5704ae31a46388a3700f6002c1f58229045614f41328bcd05ce0cec5508cb31d3629bc5b585fb1bb2370c727836d0b9e2bec3df8a351946295c6fe85d7195a1c5471e8274879332b44ce43a78442290209eca41027a290a17dca3d046a0d8c20482cf058d002644f89e70dba0022168c7cf0ce90ab65f182ac858b32e45908a3683471f2c4d341a1887e10520b5c2fb05a103464198af310610126519816b147a04f40888049034214340d18a3d063e28d421a88910e9e0cdc199822b0ec614142af84ef0e1203442f78898834728e44cc844c834328cc0b5813d06620cdc1998a37058a28fc4f4872f147228f418f8a35086a22443a782290456099456f855f1462100c0d08a13074e2c3420382c71336077a068ca350a5a10d444881a30d560bc454a80d114550f0e51a86ab0bca0ba43d68a2a858b04f419b8a3302d628f418f8049146a28dc21a889106621d3c51f83330d5617943c886450c8e15141e18a31058a1cbc43687a30452022c1fe88ad02bb05744a9819c858b28f418f8a350bca10d43558791112207fc07482c50dee0d8c1cd81a3133e1c2438b83c887870f0c1f08a9a88ab0164061410f84ca043a228c2290a79012609e8a3302d60574281815f02ba0cc451f8337066a0cac51e831f146a200c1938a3100f201242128059033a143402b86ae881728e4355847d156d0f661fc8a1e82b7))) (q (q (ReplayFast.packedGroup 6 0x58c385843b11ca25620b1c7170a3a180c24b84990efa053e577878080bb01740bb81790d5d052618f87a480bb290c01a8a3f0d1619cc1bf8a3500ba08d41208a3b086a0d4c30180f101c61aba02ec035147e122c2378a3102322b340fd81e9039607340e9833102020dfc020858b132208944dc805d029e0a74021828700ae08a411582890426184c0a4414f823213cc3e7414986de0d1410a40358d1619cc2458119148606340f4817b0396074c0e6846f159a28c43a7822b04421964357838900ae010c0a4848b031a290c0bd846f02322b3411586730d161d3c1108659071228c43578057008607a40e581cd03a600d418f88db029d052651e831f11b6052418a414f8be6052619583351499010e518829d050e010c4d04135853a0a2414340358ce6290c08c818d091605ec566822b0d161d3c11082250cb20e24357846f1462015c3078251043e11d423c873b03d2072c0e681d3146a13040ac860301e2149428e8717006a224444b8a3b050e0a8414e841706ee2934279832b0be500d6395870b0f1e1f2c01a8647020e198409a8195033e066c081838713ae063c41788e50f121e0a01ac3970c1607942d788e5000a05242f98163006a053a32cc47508f228d40ff80e30a1a1c5c0788a3d0f1e1c2c39d82430982048432c8603072e25ce24b84990f011ee651a842f12e506362378a43031a06140c186ae8a731eb41cc418d946e27a4345867f0916046451881f1146a1a8c3f7847908ea1ee418f874f044a0884397839713b629bc4ac831514760c3c448879f0f460ff445680bb00b2215c29c890103be2c440c687ca93b728dc4f4811908f211d43dc872f063e276c29c89d693b71d3c0ef8987147629b24ebc959062a0c3c31947b9946e27a4345867f023228d435187ef0d2211e423a8a37147a1ee40ef874f04420e5c385843b11ca256440f46138c260762432c7ad10c926fe1128a40927f22ac1f446e39b9a379437a86bd0dfa24fc3714653946207bc0f4865309a911ce4d884731be50f9e1fc8458840b28f40f082ed04090bee44883e512a20bea116c3e7045a1e024dbca330e8e15c24acca4106620c521d4c3fb12ca0ea2491ca3d063e0bba214c42914f510ee4ac87828847109c21d8422844705fc0c0822290a30b9c428408f9246023c5194387870e27ac51f49af87ca1ac426149a9872e0e621fac1df07ea1da212ec25d18fa01ec12b8c5718aa2a3463f44b9897228ea24fc49f146505760af815c87b301941ec42af855e290a202c4051465161e2c38a3a89d313a451e47c58f8a292a17ec29f115a1cbc1dd42f585ea0bf22bbc5771465037e06f8a32859b21fc16642d380d60b4a1d3c075074d1d6e3ad8a30934f2dec51a464f948608d433644f7913a13da0eac1d50c9d1e3e45f878e91f322fc47c48598bca2922386c7bf0e19093e1278a308d33159c34c429990b228e20edc29903b51de63e2877893472dcc521479b8f3628f24cdcb77148518a63e086288a5b14b451d481d903a28ea4ccc2291481258e1108a409263258c49849878f822c024a9c17f12f5105e52184170cd90ade4d18a36847b0adc51c4073847a254a023c073008d21f651b8aaf0c7913460f784d088571f1421546bf8f8a1afa151c8970545091e1238dea802f006c00b816e841f21f41074985947a38f4553497f930a28ea4b8ca0b1471151e0be836d0bf50e2e1c585468127024c6f88df30b9e37142cd496d82fa0e2c336420d841a11b2428c8ef10a125a610483d48ee71cbc3b944f7915a22ac27b8286840b081416342479bda09cc12342eb85d628d24b3c4990ef917e644085f8928328cc28c894092bb28ec148804b04c52566559877e85d710bc2ec405180a226da15bc2eb15ca0ada4aac9e9088627f24a9c04b17050c9651b81c50bca0c9249fce671cae26544e8862396a237da2b6c56d14690c864aa832089830db454944bb8c46130425d8251112e098a49dcb2d0b8e27d2495c1190ad228e2428cc69146631542e38b2a909321244288a4e923b0e2c33648f98e1625fa3b2c0830ec912fe44384be91c328fc4b28a1885fb0bf415948bd913a115a07cca3f03c20bb407c4425931a10921dec89d077922661fe8798808f01440234843946e1b3c42b48338d8a1b5415848298e961b22182ca350c3e0c141744827995a25d466488b2903f28fc4b28970897b28d435c8ad4861b10d444184bc85fb0b9c1348c71165a32bc17e830d1469201e1148a408fd728cc2ac82a4886317c42114109912210c207bc0f7021218623e7ca41066217ca3e6c7b50d4d1f2e3d689da8f7b2aac72f41519462015c565414b829628ca0a7c30f150a1e8c4568151029d193e327864c8f4b2904198831484eb35cc13a46a194761f34350478f8e561ce20b7c16f0b8e28ca268c05909a202ea3c2c72f15311dee39788ab0f310b7e081873105bd1d4e1f189668e67228c42146378c6e28f2076c95101d91c6e44883e5096d1c363a587bc855f28fc2c5837f055e19c20ccc1990fc11c0e45687ba8df3016421b425f883a1bba0fec1fd04bd05860b181608adb10b42b645038e8e02da25cc50309711bde45f870c8dc3170c2ba449f907e127a202c405146919d64f489588c6f272431b4653889628da2bbca350a3e15dc0b286208ca3147c5bd4637947a254450346319122) (ReplayFast.packedGroup 6 0x290a102c1df08fe0812327cdeb04da37b219ccda90671192e53185a302e50ece44883b28377192c0468a31100606ea325c225148118463848a508bbb10bc53d4281861e0c520ddca3f03760234140826f079a28da0b7c0d30bba2c740b7457187ca15c22c4c3870ce114f62c48a3485ef0eac29e40e781ce0bda2d7ca330d520efa0aaca350d5215b20a1c14302a9153e1c38719148514460ef87b50d3113b6577877c82ab05542a144d78ff2144224bc525136d0d1630a8344849f28c4455824e820f18f4083858c892725945684491948204642e943d3844229021e7c3870cd90f2611a8704812b020c04a878687731e1c35c843515921c6a076c3dd01d90dde51983e5077d0d162eb8173146e000c53181e085df210c1e98856859f1f841bc8b6d03c90b1e521838713d219c40bd8a36853b110c4208838851f1cd4351824b1535094e51f89e90e5e195a116ca3107f622ac36d844b09ad08561508744842705ec100ca3519460f220fdc17d04dd06de51b85350d9a1f8443e41ab8e4627f20cfc46d0006091a0c6c1ef0d9a0ee202ec8e5061e0c52028c3790e461efc45e40319486017451f803102f60dfc20b403188ea28dc028868b0d2200c41128221031a272c51a418d946e1a2c339867f0e2e1ed4394870b0e7228d43dc851b072e10ec1f48949129e22a444d8823104220aa0a2c7ef072d010e1c384168063017451f8a3d06c6010c18f819f040200d4345848b0cfe1a4408c846f044a28c411a85d30e9e22c45a48397115a2774436822904560a3c14483fd04ca00c427681f503c60dd452683290be501460288183030a1aba028c46f1462088401a805d147e11e423a8235028a28dc11280430d1619cc33f869100a217ec51a87b906da146c1cb874f02e1014611a8145023228f418f836309da174c0cf874f116208044cc8315169208ac16782d913ba28bc309825300a105c60c68aef11a625cc301414582f609ba02ec0350d1619fc348805d14860514521805d006a1a2c33f86910912123c2488a3114ba28dc1e78443035606dc52186910cfe1a2c01a805d091228c452e874b0f6205c20dbc1b7147905163b28291045208d43a7822b028e25944ee880d147a0f9c5188a5d028a1cec0fd42058b2223e20fdca37079e110c4f4853b1162212c0f2871d0e4e24820dbc9e90a76259458288e682e328dc1e7844302e106ae51b83cf08861cec51e87b10e9e05c644e896511622d220a2c1f316b62204308405d806a08840a28229045608944b2847508f21a2c339867f0d22290c0c7823504ca28f40bb838d0c9e1cec51a836d146e22c41c38915109601740f2414584420894397896508ea11e434586730d2a1d3c114822b028a22b449887a3031e28f439d8a9102e22d220a2c47d045608a43a78d73044a163c6ec803518d209740058bcd05ce09a4638893b19661b5c4b28d871bfa11d423c848b14863a6c0c78235147a38ec143881f0e762a4444b8cbb12ea39bc1558a3519461ba419e8cad0e2e2b0c661870b0f1a37143e58c57083a11b419d86ef03561af40a24171946a10bc0b84145948e06da021c22b0452010c51e818e808708ac0a28dc508f2000c34581fb0e9e08ac1028043148508163a7822b028a371423a8479147e1cec5628ac283f71abc0ff8a3513920bc40e5c34d168505160a28999031f290c11a8146828b051451b846f17c602bc01a8c6904d231c449d825d196632e466388b31c7628f400586d7000628dc23e82251b0e37f423a84790ce63a6c1108d73146a328c3dc858f0556146c656893d03ca1ba4236899d083a291c20d8d931b522a8c37886bd00ba1cec7278e6f0fe626544e88df51bb2378a02eca43046a11d423c868b0ce61a444e587b50e2e017400081cb02ed051671d8a3d006a31a412e800b08de2f8c057826918e224ec65986d708fa28c406a8dfd08ea11e4001867f0d2228d46518dd9104e290c74d8221046a29740bd826f0c9e35cc5e68a3f1c9a207c1c382ab11de2594267873b19761d043fb81450ac605cc2368a471cde153a0b8ca35043e0e7c4e2894f0709051e521826506a1010e11082370026051c0bb831f147a239423e823708ea11e4237867309160db41ae8a3502e228c408c849303f6015c0e6804309e505c651b851b0f72063a0a3c47d091608dc2378a31023208140098265044208dc112847508f2000c3458673028e072c0bb4147846e089400180350d16122c33f86910232247418a830f065a0ca40a38237044a11d423c868b0ce6122c34885fb146a1ee41b6838d0a360e5c0f28811031a1c4402e82a30f02234c24b8348828f28f41b18705119a28d41ba82cf115e1fbc1638397102208244ee82a30faa0a3c144822d149a05c40a34205946e124c0fd80571372074c0e6804306ba293419485f283970db41b182eb146a28f4476839703ca063439187111292253c1f488a91136203c0e2863511be150a02ec9cb0e0e1c5a01ac119006a28fc02e831f0f49067e1778204833708ac087405d8336017451e87931469066e02e8a3b147a11e4562834c831f0e5c0c6ca3508761c2c38881df03ca14741f08967133d05e647287ce82ef290c13285fa80bb017451e41638c96094410f405d806a28fc521805d146e046411a82210ce61ee451a8a430d161d3c114822b04ca17ec1b688ed072e)) (q (ReplayFast.packedGroup 6 0x291a159ccdb0565097612e8cb0919b0974659400b84ba002a03dc07b19611f1603d8cb28ac701ec005408f811e158a200c08f195d0b9e173840084d30b9c13440af815e10020aecb3d02b917fe4a888fa89bb191446c411389ba290a07fc11301fd135e57f84d68bfb17fc2fe8924890b2a2c51c41b78bde06da1fac48507e91e763a587c48417082c51d405f80be29022ecc4710bb100460c280108f1f05ec3ce478d919a29023bcc7d30f19181e4e2860680a301d4028465383e2194a169c06905a511862308a3088d3110c23440bd861e02f23a4c7490f1d1bde3e086f68d331d3434c45e98bd21de232ec06b0cb923ee292871d0e2a272447d47518ea224563e988f891ef1d2c48f47f788de2f8a24bca330d52125a270c6d709c1113e0e8844e8df71bec67387f7196629145988ca3104d224e5988a4489c31384522464b815e09a230aca371972175c3b245e38c2a005c2f1864a908f0e1c1a9483d889627a450b47f7801632cc36b40859472021404683930d5d06b671e86f10d7a06b44c24029946207e401447af942a28ca3a0c841020a0342353c965137918a61e28a4f12b61e8a309c09f155918162ac85690f5e28ca10bc5590e5e210441e860511960b4c3d5894d042e24bc1bc4605907a20cc2bc45a38e56211a2bcc9650b6a0a9c0f24425851a22b421244b3946a28cc354851f0c4205942bc446581a603542d18550829f0e5c0a788ae87b30e5c3ea43738b0a184a1b7c027086d09de1e284b30f45095635a8662842328e43ac82988417272456e40e98c0a2b3c26c405f863e04442f9404f957e290a01bc8bf0d4e06443b84015822a07fc07880e9146a1d3c3fb88e50c6e18a42f9836f022a03c407487f711ca00dc11085f30e9e28d44e4801507b209544498277041608441b9804f0c5207fc38b404f88ca197c02f804e88cb1d04149804f0bf50f6601b822507b207fc1a68465048613dc1f343d9946a09243c9436f80920f641a6404f86de013c33647f7946a272438a87f68e571cac3cc48ef8e962d22234c4330c8e210423447898f1228da39aca370bca1b3c39a48df8f5a2a72084c34d0211233619885f2805b15a42f94023804600b405f48b18d5610d454b44d783be146426b409194a20552008c01300220242452ca5115fe290c52f8a368f9722443e54899810e263430748958e9e0894428488184a209aa428c397073225941f98742904b29040888958849b28dc02b87630329075651b81d5049a0f1237dc07b04ba095c1348c690df6315240cc47d131103fe44080ff03b11e760be829914691dde3a7822510191d7e2da8ad713791d76519806700ca25441ee89b68e5b1b0435485e08dcf0e1c20b46e58442290232ec0750cb9197e12185fa89fb28dc1bf84fc8c9b28ec326804883870fec0e1464d841213ba2ecc6db0bb1113e08c844e8bb30fec452875c8b2f31a42e3882089c3209c598422f946a271447640bd87fa08bc1dd4029946200a444c80bc89bb077413741e383c62cd2269c587146912d6194832d149912be4288562848f1cb432f420d841a091a21fc72f12ca286a211c6e50dce1a746c9400d801a2f8405789f51161056e6518826801b00345f180af13ea22c2006c00d02b605f43bb8a3e8447259444a415b801a28fc52082230e5e22ac1fd8965077500360068a3302fa290408c8a390ad208044fa815b14690cee173833a801b003451a44158896070e45584e0801b003451b8763148100362ec82e7179a02bc5f1800d18ae095c5198079082a1b0435584b5038631a463888ab087d10562ec80af17c61b6c2ec82e7179a02bc5f1800d18ae095c51984dd0bb20b9c5e680af17c60034519817d095e11bc4b1874f148226fc4ac87630452239418f819b147a1a6414c87b90b2e108c45684d3114a2c3c20a8a3b112221e226ecc6918e222ac21f846f07f6112c27084a509ba1c8c38c83ba89bb13940be84dd0fc2141c332443f84262cb44f9817d0e321d3c2e683fb0f3a1e641cb8545049610fc271842f103211a21d3c6ab086a27241d345d993ea0804520446b871617620eac7ab0f520754235864c88471e7451b86cd0a8a1d7c1fd83bb08961ca428d8825143e108c5a448b3871623b243cc6450a8a21e2458ca41040308a41158200805300a414f80bc801b00345208229116115fe62b82570afd22c662b825702fa09941008a350aff27d42bf815a801b003c00686af148122be1cb887996262352424c235081120e620d86e91b26107459344ed8f961eb41f084ec8aff167c2bf8c6918fe2082109ca3919ce084c159420184ca080449b482b8f7e21e2100c1dd040120866388b2c8ff32cc4523821319c906c636681b08fef27ec51e47cf95a628e23c6c89d0e5220b23c4c6db0896215a3b2ccc719b913ee29784fa8eb7361c2c78b328eaf290c0bd86728e8328ec47b878700910ce66b9841b06711ce644184c3886a130a2eec4dd0ae50ce671d8d870b1e364c37483388a730fc429c43a986da17ea0d1ca3111421b4c40681a307f61d5c3aa84470eb60ea40ef45738d561772136cdeb1bda09b42b988488ae315c4519472b81621e8a393c22514811c661128a408e0f1aac3dc464183ca1f8422186408e0b28dc367844b114516261b685888d1728cc1f2856e8cff284c39d467394860dfc20b465996ce) (ReplayFast.packedGroup 6 0x209a2e4c0590f090a8665d8cc30b9223620fec37b054207f2118cb890461178e34b85e30565116e6bd845a85ab39346e18e3d147a376452c87df1bc637d416a89d1154a26546c787f31af6397c7308697061624e41a2473f81522a4c1b18a9482df2c940b784008e73006c174469d964a1a72383cb25168108ee286823a8dc728fc3978b611432153c51b445b91f6116a358c51f0f5d130e44884c28bdb04cc2f6469f81aa0e521dac3b512821c5a2e4cca3164513e66e286e287bf0294519874707bd0dbe1b78a3285c30b8452043db8b2217221b3c3e506cd0dbe29283da86cf220c23e86ab0d3e206204fc0a1013e130a19cc4f90ae50c9674d8a3712ea295459883388057028453c40259152226c192401b8da21b0c585401980360064518836700f20dba010c021005602fa00ec01d004a02fa201cc69092e0e542014521892e31a45f08bcd09d60e54290460d99a2183451a42d59476370c2e78dcd05a906560ca8e408d3f033c39c44d39476079438784d284631f7c11889208d3b330c15946818f7e108233fc37b06ea293231eca3312a225f4465875303c910a635584288c5b1854652882689871aac261461b86c62a4a300c707146911760dd848b08b917f62fe8a328b7f15642df45fd8d521faa2fac8e50f4917860c28976801f003c0ee80e28b93221c47b45b783de1b3c1db45b18d9e17d21b8c08f1646034c1b8457186da17ea2aac96514d1046e08d892b146502260448a388a4328c45f086810805142e72f89431cc113f609d84470dd9133616e859718ad125e634893a88b71f7c49084478d3a363a20cc6c10d520702202c47f0766077a201cb251232100210cc2b104310f6e51989510ae10f563578a4085cf1abc52042dd85ce2cb45508a0906750b6e51c808d03e20eda159cca3146a1a5c15985d719762c8a144cb151bbd085e2f2869e842b085421b41bf913a168a0cac9b1033e37c2083cb2d0d3602ba07bc441106903ae51b81dd03290226358845c810f05fc27e403f810e290448689070e9e089410b8a4101ee28e452182290456099411082250e9e021c486890f120e023456f810701d61cec1fc83e7102e208c01f8adf1472023411a838914760e4c38a81ef0b62022454488d1099900fe089866d16d627741518a3706f60dd4221862d12260f1c1ed8979146600fc2f9841909e60a2451d4107920e243452082250e9e290c114822b01ee28e41328adf05a60234043890f12122c1c16d8235071228ec1c981bf03de28dc083863d08922c4439d83f911b90b6e5218a41045208ac07b8a3904ca08943a78087121a241c08985fb146e0db422184490e760fe43cf88f1072d085e51884470cfd04ae1cb8a650255055e519895105b504ae1cb8403101103de5208225045208ac3a7808700b2290c483880d146204ac121823504820e2451d871501ee03842248b5b0ec61cfc0ca861b09de223c10b8157146503de5208a43025608d451d871504560e241208243120e2434112874f05a608a404388bf160e1cec3ac83f907ce1e7c40b82dd0e7e03dc22d8b110ed61db40ab852085bb08d451d8a3708862c4428d8a3482af161400a895282572904114822b118222fc0898b5b0a21037e3e28974810f021c518890d121e242448388bf0256037c51d80871462243448488ab13f904ae51c8a3501da28ec3ab8a370e321d3c5428a130a8a2bfc31c40ed915627f206fc08714622904521890f121208d451a88430ec60e32043ca411486055c114822b010e0c5447280df06fe07741ea865881bf0b7451c890f121228d451b86cd10ad021e5208221045608a43a782dd1472290c4878909120e22fc04382dd14722904486890f1212241c45f840501da125a043ca3b046a044c51a8a370a16125c32386450222132409588951466021c15189510d52037c46a440584421c5411582290e9e290c0ee8659022604541218a33106225441c7811b080a0de2076ca41044208a43a78111099228cc0f9889101da1cea24bca370bfa163216eca35148629040ab822b0452099416e8497025a0c54472819d06fe0f5224bca43045608a4132865903390f56339897b06aa28ec07882bd06da280a197c6b906ed0b760468a411486243c48482290456099419781f30e7628d44ef80850bc20b74519432f94860234357839313be28d216ec6c107ba0efa16dc3dd092d07b638a887f0f05055e521897316d60b6c20b8a3b0486259c38a867106da2904197833105ba243448789091182241c5838241047e20b4418889b1152210441f889109de055c16d84170ce20db45218b6b1476090c38a84ef085a28d20abc73b0f6a0fe4169886d1622055c469894f0b9215541cf8a3482af0fe40f683d501120f742db8a3302ae0dcc3004973921e24240be8973147216345218763148125ce521818503061abc52048ef913a23ba4b3c2211481163651b86cd0b191eee51a8435139212f2145c28b0f75252666184068f9b1f340ef40af815e2cb45508a0916d124ee3258c711542165c62b8b68926f0b4451d40f5946631542e380f485a31c544e482d10f25138636584e09127158c3e286d70c2a224a492c5630f8a1b5c4ba889290f3191c43c407d8c9601f2490cdab1545247e6d58b1a8ddb36ac37648b79b522c6a211c8b7084523ee45b8d948837106c21148d999b6))))) (q (q (q (ReplayFast.packedGroup 6 0xd423c84751482000451e8637118228cc10389588003026c4f18891006a11d40158a410662017c519874f07ca036404f85e50b561aac058889107ca036400083b30e12261c2fa87cb121e08ac4fb87e1022621f2058c7170a320f7c4d340a18f961c2438b409f813e2904198846f1462278c02f8a3311220f942ac83b50bea08a412684c8813f28f456287170e9e1bda03fc955072d00d604d85ab005600d4448809f14820284520876300560dfc520809b00fe0d3c0fd835505a2090411f89f7147a0f544ac82bd001d01fe015809b04e20dfc1a98891013e10d4355807f1529028651b85e513d21cdc41c87ef12b21d3c47284c4806b290401a82e102fa17944fb838d146d026e51d802b0b561aac11a809b146e17944f488390fde02842458a41044202c41518894816302ec1cb8a41066208d402f840914660b5c1f2874f0efa1f540a788e5016102ee51e88c10e9e05e445740b1841228ba050c09b0b5628dc2f289e90fde20e451d82350056290401a83310e6e17cc39388e50e9e2254114872f072e22b43cb8ab9113a10ec5188a5301422ae4518889d0f2e239452085e5046a1aac1b1831f016228cc0f286eb08ba0a8a050ca3d0e2222bc095870b03ca0a8c050808b0852232204dca3b00ff00ac11a899b13460f5201aca410e6e0b82015ca4308fe00ac23a8a3f006a28f401b84ba806b11fc015847d16ba361c4f18035146e17942eb8cb91bfa11bc5f18a3f0b5620e44f487ef00fe28cc02f82150e9e029c10487ca80ff16ac51f8035146e179441c847f005611f44f487ef072e1cbc52089e308de28c423a848b112210d435583fd07ca1d3c36482fb0f021f6447282090e12184c38b822b03fe14641c483df00b60b1402f832706560cd43818336806b00ac51f847d1bfa11bc5f18a311d3611e4245847f112210d42d586ab07fa173c5ae8d870b1e1cbc5208e6f13c62bd46b982d1006a290423f84350d56026c0ff822b071201fa04dc02b07fa28fc23f8a410e9e0f9457a89e308de122c51881f908f2224421a8717069a1c24277839b0f0202a43c5827b0ec602ec2e48670806b28cc62b803512ca017c3718ce50e9e09040c0805702a2183c1d180a9086e22b404d864d0f462f343e0834d0b4e1e9c528872b05aa222c320407f815214f2015c02b146e17942eb8cb908fe224404f8a3f0b5620e44f487ef03ca290c03f8d870bd601445f18dfd042b224451f8397167e28f47378e3d0c96158c36c87b30b9e37644f18d730e9e1f6462b80af19461f14656882719860aac20386e914b204ec37786bd1d361d246f187df116e370c5528a6f1b1e00346bd407f844a2902015ca4307f611fc51f83fd146201fc5188a4108fe28fc1fe802b02fa28a41468079042a28c403c8891086a26bc06780bf086e22b402c878504f619b210aca33064e201c115805f0dc613d4195805704290a362f78891086a0ccc3c38b57069a28cc384850d04560e6c5c2402b948228c4112847f1122027c51f83fd067201e426183fd08fe224404f8a41146228fc112833900f21aac21a872f005628c40fc8891086a1aac3df873f048209f4371828d06ce28ca015cdfd15ea0b4471e8dc31d36278c6b98be30c96361c2e78dd91cde163c72683e5135e033c05f8437115a016402b89fd0dc627a44f2874f18aa0364057802b06da271c16384e70a81130e519850d064e201c11586e300be1d8c1c484f500ae0cac46d821480ff28f41688037046a16745ab8a5100f20a4403f84f70986153406786f90f0916763558a3d08fe28fc168872f0b5625942ce433994621e1c519850d100e08ac37189650e9e022c1c4805702a210dc05488ad06720bc440848d196820aca460c11b02220dba23fca4308fe28fc5ad8a3b08fe230423a85ab0be228fc39786ab12ca16762d3859d143213640bd86e6918311fc51f88c116b5041e6388106918328f451d8af48dc71434357447f948611fc51d8a3f148208d44b282290456169c37148438a4a02ca41cca3713d21a8a23fca3b147a11fc0be8a6c8bbb01c42ee47d3838a21f2284c94d0a1111fe23f8a4282a7054c5a5447f947e16ac51d8a3d14822d743978e6f08fe37f46ec823506c6278c3e9848b15260d5c1c386a30fde0e5c41c805f0e9e0cdc456815c907328ec51e8363046a2a4c51b85d7197211bc5f1864b0ac61b645368e9b1ae6163c6c38e3d1b8a315405787c50c2a1fe4155841b14b210743ef8de30dea1af41f987488fa728f452085ab14761aac3e9859d09b11f4e536818503061aba3a4ce4d147e11b421c8b2888ff28fc3a485ef08fe1f4c48a84ba8fa728ec3a485e5146e2bd451e4337861e0cdc3d14749907228fc25d87d30e9120e651d8a3f0b5628f4397874b113a290c11a8af506ae2d741c387ef0d460e5c4b287a28d3b0174408454199ca20e2200ccbb0d390e961d283830a81005600a80e285ab38f46ec8dc304d20b7406f8b31124a106c20e86ef0d7a28f465d8e4d147e20e416a81a519860354200483981be2494598883889eb14340a881d889770fe459c4143828604840f242a1964a0a820e7c1cf15b5081e472831f09ea00dc51e41cb958a0bc40e540b1814202c41f0872b040e22b452984ba906b08d41b189b8840f0824103843a8fe70d3438485868fd72a9448f44f5947a1c5427a47539946) (q (ReplayFast.packedGroup 6 0x28cc354836e815722ac3d040339486036401a80ab045607e403c82250066000400a86af0712015c5c18459013322b445584f701320302019c229006a1d3c4b180ab01b208ac0888a3f066204041bf81790082047c01940d9948602ac087803701b1043e4f18a330156043c01a40d994661494354875d14a2254406c410f939228fc198858b06fe04044a887150e9e1d8c1158229071e09c40878235071220740078917057614a2087ca3f071902ae51d80ab147e00ac5218291046a089427b84588157290c51d80aa816f0f941df40ab846a00d403983d51335026e3a683af072e0f5a01ac225146e00d4521809b029e28dc01a8a43013628c451f83310156044411084310e9e064a055ca371486026c51880b708de04e204dc035146e026c00080ab021e207a09fc72f052208d427b8954821f04443978079007e0cc4110874f02f225943cc82fd11be2274587810f103a210421987c70546082a087c05f076902ae04d872f006a27240558a370bca28cc354852508a600dc4a8821b0eba077c1a68449085a189432484dd14460f8c454889b1459026e49b874f147e00d451b809b022208840bc811e813700d44e48a370bca28cc354871512a208841c7809a806b089401a8a43000228ec11a829109ee116201aca43006a28c451f8a3b016e0444110874f02f211bc11a8a31115628dc36785e502a2136c27184a90d5611fc40440b7946228dc055874f04560884114846f1466254429286a9046a28c436785e509b618bc27184a9094a12ac132868b11c61df42b8853e806b28fc51d80ab146e17943a7822b044208a405b86ab118216ac521823502f204fc5978265033615c401a8a32816f290c51b810f04421d3c51f80b7022205e409fc5e50d5604fa05bca3b02c602ac087822904561d3c0d88a3312a214943548291046a13dc51b85e50d22099405b80430ae21fbc47683ae836328dc51986a90bca26aa0b1c6cd146d04fe24d84a310f2087a087ca43045608a409f8163015628dc0878b2e82c728dc2f280ab14661aa40d8413f8d9a28da055ca37027e28c405588ab13d2179438287351129053e2f58a30827f089451b881f015604fc52180010442053c3668a36829f28dc2f289e90fde20e40a28b3f0e2a1d3c0a0886d1152226c4ad891101d6253c44787c2827f28dc09f881e828b28dc4f48839028904fe09f8a42828328dc4f488390fde225209fc1ed14760a441128a37015627a42f28235161e00043a784f705fa0e640de89110a8a18e443e84430cce22542918a370a8a1794117854313820752055c7190e9e02ac1108a3714621b3c22588ab0bca1aac23789d90f2a129425484ab029e191410f41399476272451886cf089622ac0a88461094a12a425583a711620de414a40ab9486088451f826302221d3c0bc8a370156047e1ef8a89095211a2055c1ed1476376411a829109ee01e41628263147e08a40cd833100be38ec73782210e9e37f451b8e9b01561aac6e28ce51946315c12b807b0c2a2cc41e1858f1b0e35cc51b85d719721b2c36c83d10dd210742f287b9023e1d6c6bd85cb001a32b42b8857f11da2d2208fcde30dea1af46e28e4f1b9a13e43118ddf0fe22744139811e81570a4411a882506460c64088874f02f20cc40fe80790bca1aa40a0813f027200d41b6866906ea19fc3a281e70406058c0554035897a12c401a426394661aa41bb41ed83da08945218001128907b651f8a3708c6258c439886f10ce098c08881790bca272438a81ed0ffe23c41cb4263946e28fc231896304f20a0c088817910e6219c2f286ab10f200d410f836d04a212b44b4826288c728cc51b84630ee911fe51b88b30e09118e51986a90d260dba075ca370bca1f4a058c6f10d7a393c05840e5910e22ba02ac89d0e9626a2019ca3703f20dfc0808111066203ac0ee805500ae00cc0728982802b05fc00a4415947e00ac3b9402590da1eac3d48a370bca271c00d802487e30fc4272841488bb28dc65c85d71291111e4418818804b21b43d587ad0e5e0eec51b8839004a110c19b41af9c7a3a6c6e78de51bea27444ca8aa91c8226c40d78df0835b163c6c38a590276393c51e83eb1c7a3a6c6bd875b074613e42e78dd9035910f652182350c3510c64728314884f101c1e140358c0200d2195c31706560c52147c6cf051d0f5e1eb877e863b0c744728426852f1c943d3829681b315b428180d88853002c36b8ca304b90f0e6b98d870b1e0f0a0c9c6cf08de0e9c26f8ab08167064c059442790fe20a2204cd7b0eb50f7e1d38ab084f727fc13d41db8646076a1daca3d1392182438e852a852b1c4c28b41d9852a26ea072c1d901ca038a1d9c46f00de17721d1c8b7088e247a1b3cbf909fe2fda050c891014203ba19cc5050a16293a19bc39714ce079217dc6a900d601d432842d19b0e2e2416842d799a2197466742d580e201d43d942d18b1e1f7a0aaca410662017a06cc9c90d5214940aa812101b106be6ec8dde802329040c181af024e07c400883d4851b20e426880ac84f72214303424d887a109c21842158f8a056c3fc41a18c8e0682103c9d11d362c5a0b0c44101d905462d88a30825729bc51d40d98e7617fa05dc6a50d86190c33140b19d36265a04fc8e512b1026e2318ad911da1fec26240338066058201ac8f1115d000601586ab0136) (ReplayFast.packedGroup 6 0x1d3c00c8015147a10f451d801113d217944f1872f13fa18ac05d80d90f8e06840c440d993fa18ac4aa85e50152068413581890fca08ba067c94d038902660fc807913ee026426440bb8ec608a44fb84c90152220426540ad94821d8c11582290662044c32c837f01fa27dc1aa82bd062900660088b3d0031026e3eb81ec80ff0a3448d40259cce05ac00dc57b03d9006600a8a3d00322d74521801b1466017c3a7801100020c3c43687a70f5a28dc2f286ab086a0094174401b80322d7403f88a9003628dc521821b0d521d3c008872f0bca259421a8001004a1e7c3d6830480ff00545208e6f0032173c5ae809b1b86087c00d8a3713c6086c354874f002217940d0872f12aa27a403f8189045e25844ad87e30fca22240e2861e813700645ae8a31146e004452080f90135006e0088015147a2d740568a3312ca05543a780190e5e28dc2f2801b002a28f40568a331462017c03c8011115a057200dc7a300fe1ea43d581450a66199c00d826104a501fe03f87a2815b02ec00a80d905f622a452086a904421d3c00c8a3100f2004451b89e90bca1f1c41182a3015a016c2ef87ef0fd2271c4e182ae81770bec4568015147a004451880790176057402f40bb802200643978a370cea0bec44d88a9148208843a78a3100f227a42f2813f0d1e19ec2f48839028a1d1c14987090d921f441c7888f0ad607941bc82df0c6a033c05d8466827f006451b81a10022006400a80d90e5e28dc33a82fb14862904110822b0e9e0e5c02d838903fe0a4c364888f0e5e28dc33a8397113622a435489e9093e1b243e8813f15da0f8c3b881e50c6a24b4233890103cd0a4e06c8b5d14861d3c008805d000221b20f3c6c301d5016e5208221147a2d741cb88ad06561d3c518807909ee0a8c14986c90faa0c8402e8209062a21b402d833507fa079a17dc74f003200445ae872f146e25544b287a303420e5a157c6c3078a1f52117c6c90fb20174395418992aa0e5c2d1884510c60a0209fc397093e1f4406883dd0311026e110874f0e5e27a4521813f013606841cb87a30502017446784c50fce211200cca31147600445208a430136006206cca4101b2089407c8dc30b9e39bc00a821f9bfa38f40938ce517c6192c0888c55015e1f1430a8b311126014c20e822107861bc435e8d73194632b42e58d7b0eb637345af89d1025239044d98dd91bbd04a671e8a3d051623142bd81ed05e6048e1b281018e020a341f58e4c81f3004452081110e5e046c0918129146e0a4411984f712aa28cc112874f0d5228dc2f282bb10a103665208123025228c403c801114760a441198287115a0062044ce410515006651b85e50d9a0502008c015002200640448a3d0083290c5208a3f045208ac02080d90225022651d8a37148228f451f8155146602243c689e306621d3c46785f50ac21b3c2f286bf0d5203e43e0834d0e8e250207cca37089622ac50e87330fc20e1c43e80f70ffa0792044ca41024e0222029cd870b1e1ba200cca41002a28f451f82fb00321e34020ca3f0662290c3b182ae8033393c00a8a3d147e0fac6fe8e3d002228ec2e78a4105f637646e18155044a361c4f1858f1ae6315412b8be3015e1f1411c812719ca0f44374841d0dde1af437e8123146201e473782290d5e015c00c8041045e014c12b8be3015e1f14651882680a70bcc598821f078623d2020c129147e0404198837f03ba27dc020805301f10bee00a8a3d147e055462a825717c602bc3e28615047229040088a3b044a361c2e78dc307d6393c7378dfd1c7a278c6b9858f05561ba420e8ca3195a11741e186f10d7a1bf42e78a3f07d6393c6ec81b313a229ac733857b06ca0bcc0f640118022089452042df908a0de44568af308aa20c215dca330aee2ad425942b59be20c4a14ac3410dfd0a3e1a08e58851b265437f428b932a396213ccde51bed098e6f186f2848f158c36c400b80161b6211cc5630dad08de00586d684631b2c36b422f9d321aca10fce99081d085e74d86b284073a6c35b41ed9d36103a0b8c8ed05d605c20f3ca730515075612381de837b08e41c84149822205220b7c8491485055e057816e80cb01940ab41b195ce28e20d0c2fb146903a60748a38833714845184087810e28da036c217147101460368050832708c416840c184ae328c03d4089947a28fc0aa8a33146e1794367846f011100465218a3f002a28f457a834f14da030451b80110d9e28f451f8155146611bc4f840c1830a060c1ea4011948628f45208a3f13c635cc0aa8c5504ae39bc6fe8a3117c60044057820119ca224c10a80c0808b08dc02240fb848228fc1bf862713ee03ea07bca3701ee0b7c0d041638d9e11bc1f840279462032401384248133015c04c8b8281f70ad407d86ae82c328dc4f4828c818728c421b80c302a30ff417e414f915614e451b85e513d20a3a09ccd730359030620d81ac802b0054520407d80fa2cb204dc8ad113a2c3a01acd73081100ce4328810802b00cc5188035018204e40a882250e5e00dc45587150d7e27240888a43002a00040878963029e01743cd84e9045608a404d83890a9e05820a8ca3f006a290c3b18673126d053e397811102922594015810e827308940198139100628c209cca43147e00d451d87630ce5047e3b183c8821f22ac1dd40d993ee1e92060ca330ab2))) (q (q (ReplayFast.packedGroup 6 0x4f462a82290456099456f8be1015e32b42e582e11ae60304118861505562cc40298dfd017601540008a391482049c51f895911ca0b846fe813d01061134114822b04ca2b7c0e08a370b6e339c62a80c10c2a2cc46b98ca304620aac0298be1015e32b42e58015146e112c51980011472290409388ab07ee0f7426a809d03ae02ea00acdd90b1e361c52c813b006a0104131844b1cde22ac06c8aff0e52005441640d980aa29040008a39024e28fc114822b04ca2b7c041844d146e04f42db8dd905c2163c6b98ca318aa030411886150556339c59880531b0e296409d8be1015e32b42e580350082098c6fe874f1cde059c11a8a3b1b86173c06f40b3946e112c51988e5115614942b880d901ee03e42f38aff10b20d3409580b281f328dc4cf825111461fbc0a188d50e4606ac388829b105e0afc0d340f787ee0f7426a809d03ad00560218a3b1b86173c00a40cf83d228dc22581ef1156033c1e088a304961edc434877c81db080c06140df9b0e00d400a40299c9e1c0451f8011042e38ec01482f2804f399c6ef820313660bcc7208026802b393c51f8dd9032606cc4e883431b9a377c00a40d991fa1edc2b740cf833218ea064c8ab090e0fdc32940bd8e52242a04dc72f113a0a7204cc583051226ca02dc7bf037d01560008a31147201dc0f88a41102606141c983d48083163c45b4015802226cc71d8b3707d60052014c3eb013500760f682f28037166c00c40119bb2393c6ef827913a229ac3808011003500667278a3f170e29ac380821705e607b42bd8e671cd2397c73088b91ca60c04720819f0569005637e801c8023393c51f8e671cd2397c73088b91ca60c040ca400f9c7a0042000ca43002a28f452080191466003c00080990f7e1d2c43f8b5d00be0554403830f009228fc142822b0506053c104872f03ba08ec05483cf0dc613bc2ed80ec8033005451e80010132290400788a10e96089400c80410a721cbc244870d15ea158443f86bf0f7e107c26980550e96006457a88a1044a010429c887f0f7e107c269872f09121c3450289ff02922594403822b05061dec542854f0f561ea41cf80ed02a600a406784c704a9015650289ff0d521efc02a851f0d5220fc41d86290756195442a87ae80ab25fc3848a51017900a636381cf019e117a00cc225114228dc2f286cf0abe1d2c4f1887f00321cbc39a8839045d00663df8a3713c61d2c2af86cf0bca228451f83310f1a233c0d0831d108a0e1c07b400f9486036400a8a3d0032037c52080010132005451e89e30032036402d822501f200045208015147a00643b18a290192000450289ff1482227404c8015147a1efc4f1801901b2016c3a582250d521cbc1c3878506fa0e0c4268059107e20ec31483ab0052003c2f886850d620152007c0191526005451e835f1482000404c89e30032036402d82250d5228c40fc827f001e25bc0f9832b00aa046c15d40f98f3a03e4354872f113a1efc1c3884d0bfa015207cc7630191037e02d8a3281930a0c336402984fa259401440bd8e8e0aea052ce3d019228f200cc015147a03643978001113a28c404c87bf146e17944f4829d003228cc3a5807916ba259402f87a3017a09fc0b083968033000404c80d9146e1efc397889d13d20a74520822513c621fc3a580190222068411740199482000444e80990f7e278c11286a901b228dc39789e9053a149c2f280550d461b4436180a5146e17944f486a30d861b443df89ff0cf6006428040a58e1a086c33c80190a0101563a5887f0e5e227402a8397045e1f6405283ed0faa046c3d7870910c1036600a8a3d0082290c06c4019946600644a682b081b328dc06c8001148228fc00a8a3d02aa28cc1988a37062a049c3ba40d9813228fc00a8a3d02aa28cc000874b13c6233c520831b062e0cc451881fd0d52036403c87bf05060d6c0d08745063a0b7c219846a81b328fc0be85e5148628dc1bf81fb01f619c2067cb0b0cb6293a03fce3d147a28fc72783eb00fd026600a8a3d00020264519874b1482044418f889d0be6055420a40278b66009a064c28b118a15ec0f6812302d5031e0f689810fad006e10b801a818707b417940bb9cde28fc1708138815b02bc34d807c813300545208a3b147a2bd451b8001045208ac0c78774807711f41ed40278aa607b2008ce410251000652080010eee0042011c3c300431bbc0d986bd040d007610b8e670037006c17940019482089400040199466127c28f82f70f5d00065218015147a28c403c80191bb210f451d85cf13c62f8c008805b18aa02bc51980271b861cbc0fc8e6f1bfa1d3c0568e4d000222b40638ca3195a02640118021003a032401d40018022000422c40999976330c71e8d870b1e35cc32580af0f8a08e406f82ab0dd2107437786bd147a280437e821705e607b42bd8e6714d627440d983c3080e06a44b282d2801f0d7c5208229146201e435784c9001e0cac15e87450502030a02dca41146201e408886e3064e259402f832b00ae09040c080c3066a236c3a240278032290400a8a3d087a28ec51880790d5200444f485e513c61cbc0fc874f045208ac3b180bb115a22a444d80c70132016c3e383890cea009c00780e7034203c40f083970c4200143f083e30fa2255c067405b8032005451e843d14761aa42f280a90bbe068402d40bb9482) (ReplayFast.packedGroup 6 0x1ba451a8a330d72021451c8a4114da28ec6e18937086a0ee410d871b012a10745188be3102631a42e3833b164a2a0c59883c3002e28fc72680a50e9639bc6fe8dd9004a01fc06340a5947229040048a33146a02145368a3b012a0ee45188813034a005c51f89650e5e39346e18ce7179a09a462a82dd0f8a31a419d85c7164a2a0c59883c31b0e163c6b9823907a21ba420e86b9086a1c6c10d8787112224dc1698e6f004a37f444e80af150e21c41f48143114e0db414185fa80ff0d9c17a40258b9e1bc471e8dd903660be43978021014a26b427384011152255200bc085148229b46e181a519ce2f34134800918aa0b743e28a39146628d451d8095077228c44098c690676171c5928a8316620f0c49b8e3d1b0e163c6b9823907a21ba420e85cf02ba172c01a80170e9639bc0124017947229040048a33146a02145368a3b012a0ee45188813034a24dc2e78d870b1e339c6b98bcd04d2315416e87c504720f443748dc3083a31a419d85c7164a2a0c59883c31bb206cc0ae85cb006a37346ef807f12ca28dc4f4872f1c7a224421a86b91cde009444e80af150e016c1f48143054a13ec3b38557002d01fe737807e802f240c0ea4009947229040d28085092204643a78a35017238f4673858f1b0e2f341348a6d1476370c2e780d715be1f3c65180c9146e224c03d8cad104e05d437485cb08ba107401a82d11b9a1bc45af82f901da02145208a6d1b8606946c3858f146a339c5e682691472035c56f80c902321f3c44986e9083a28ec2e78ca300f6209c656845d0b960b4437880b91c7a00d46e68b5f05f228dc2eb86df0d8232e4634843509220c7c3a78d731bb2377c0a9872f101a0b4c5f18193001222743df83e9117a1eac1d0883f09420e547378315002e0a0c22841939472290408c8a35034a021406b87cf19ce02e45368a3b1b862b7c6c3858f179a09a406488930dd21074651807b104e32b422e85cb05a2173c01a8e3d1cde0092076ca3f1c9a1cbc29d89e905a6215c22189ad0dfa37646ef847b14d6399c0768e6f0af5054e2e78e6f00fd035e08c8a31079a200c51b8a3f02da08ac32c40c79b0e031a05cca6d126d02063608a3b0f2610d416687c901022bfc10e4085947a28d40d081a502a628ec0428a5f0ce628c44018a3e810b28f451b881f146e28e4520811902a628ec11a8dc5147a069451a8571123a006c5b5803f08622cf45188085019e07bc29d80b90c15018e5e68cad03262b7c064401b9b0e163c6738d73146a28dc2eb8bcd04d232e412383d10dd2107451c8ca300f6185459883c3032a290420b837b046a17ec1ae83611bb204647378e3b147a006c51c8a41082e0dec11a8a37123a17ec1ae8361023228d445581a9011a21ec3a780fb07f61e2409a852f08e2176425f83ae803728c45f18adf011a21ec06480fb195a018c32785cb01ae06cc01a84af05f237342c18ddf04ea006a0d4c3cd146d054e51e81a5146a054c52f8a31126e19cc4018a3e82a728f451a8937046a28dc51c8a41023204fc38a89c9112210d42fd815304b6029c218874f15121e0c16488790f4e06a44cf861d0d821274253866b038e07bc26d41a98e2a272428e8523021207920d3c11b1349050e51983e5080a050c4a040259bfa0fac5378dd91b8606cc6e689d1004906961128a4083430cbc51940f781ee38ea012cddf0049066e2d6847283332d4413c41959bb2098a012c6f113661af40124193946213ac5f08bcd195a02b40cd4189915a0a7c2d1416b8606001c3de40c7806a031a0b3c07b0471029671e81931af606cc6c789d1014a39044d98ddf1b9a163c552414387ca156c0a1416187de1424527412398d22f345198c570676048a063ce3d147a28ec6e181931b9a098c6ef86bd04f227440078a6b13661c046f58ded04e6085c42f80c705e5057651c8a43071a06c4120823f12ed048e5918919024502662df8c56808338f437786bd1ae628f46c386971af600d46c780410042026434f81a482ab22a4498401f803e06920a9c6e511221d3c276414f92ca14ec1e341438aae101209fc71512a218c209cc3cd146d04ae737802082532f8c092c46f0da60492091cbcd02462c8a092c44109c6070a091c5cd011e0dc4038855081fb390c14740fb89e612d418a40d581aa0d9c10640f9851a1c042678e4e81ef0fac4da40d98a7625941fd86db078d033e39789650e9e0b4a064c2690999030612284d68177191c092826a816723344ba4033915600ca057c4771055026e3df809a804b0a347208217051e009200bce3d1b9a377c23d800f14d60ad4380859b042e2c0c179858303da2c8c2bd801716c5026671e8021036606944e880170b1e003c5918aa50131026e4f4809a813b06b451f407f9c7a1bc423d82f900fd015635a839d078a083a00ac7190002290404e8a3700aa2cf400a409d947205ec4a3401580aa112c00a8a41000228e40938a3f12b223943a782e101060a0c09e8229045628cc1328adf076e070420c85b7123a03243bc82ef15fe033c3df80b3147629b451e4015800228e45208127147e0b846b9874f12b201546738dfd010604f4114822b089a328c5198c5504ca030451b861515be070420c8231089616dc59882ab17c2014c0578cad0b960054121891d05de02cc05d40158002339c51c8a41024e020c2268ca3147e)) (q (ReplayFast.packedGroup 6 0x24dc51e4095844a2902046c3b30065020651d84351122284403187e1059e0e04082836906a5018e51d8379112210d424181e50172197a00dc43100ba0cb419488ef046a023404c81351499003e031800f046a0d42007c00f003628cc51a8007147621dc3c34063946a006c0d08a3c801f003c6738d73179a09a400d8c5505ba1f1411c83d1146628d45208a391bfa018c5368a3b1b8637641dc8095126e28c45f1880102ba31a41128a3f1c9a171c19d8d871946055c2c786e9104e234420e8b311cde031a031c01b146a068451e400f810229b400d800f146a28cc0038a3b10ee1e1a007ca410102339c6b98bcd04d2006c62a82dd0f8a08e41e88a350c2a2cc420d8a33147229b451d8063077202541128a31102631a42e3833b164a172c5368dc3006a37341e18e3d083a28ec6fe85cf0de22d7c35e89d1001d020600d8a3d034228d2031c13f1475006e00d8a6d1472006c5208a350232001c0318887147610d43df88770f0e043200dc0d714be28f451b881f1472290408c800701ae1b7c51a8063147a28dc04086c110ee21ac4398175137e029c6e2801b0ea2050421f88a4814f28d44e48a37110e28d421a8787061a1c54124899f014e148c28e84310bda076206bc063110e28e45208119000e28d451880d710de29b451d843507720436536831f062a0a0c1d4864c81af28d45208a31147a24dc0d48673147e089440140639472290408c8ce7146a35cc5e682691bfa035c3e782db1946032403d806309c2209c2e58b311af6106c47d84fd021a29b451d8dc308b624dc2e78e3d044a1bc435e80351b9a2d7c4e8800e821b290406b8a39023228d43e7808d0b4a07d451b86df039a074c51e8937046a04d440f809901f5003e53689371476173c6ec8ddf136639bc00740d79472290408687b101ad04365188a41146a28f449b810d0ce604e2086ca3f044a200a084c1bb03c604d4279408f979a37346e78dc504ea04fc2c18c57011d03ae4b28e61135a23fc16940af946e110c32382b681330d741ba8358802f0db417840078e9e001a004cbcd019231a451f880317c624dc6e1858f1b0e35cc134806d00e215440b980a11976091c20180b319860aac374841d01d6328c2574007834a0024520800714da28ec0578dfd146a24dc71e85cf1b862f3400b8a3f1c9a1cbc401896505a6026403785fd0a3617344d68dd91cde022a04cc1a5002e28fc397896505a6200c5f18009000e29b451d80af1bfa28d449b83331122370c2c78d871ae62f3413480e31bb200ec04c8a35001229040038a6d1476224419981a5002e28fc397896505a600ec0718155086a1aac015886d07420e7c052409981921f1411c806d00e215440b984031cde2a0c15586e9083a028465d8cc301d6328c257408b80be328c13480c90f8a08e463482d70b1e361c6b98cad104e0aac374841d00420f0c2038cc3168232ec04c833a80bf28c451f896503f200ac086880700be0bf404586e302be2bc2075ce4d147e236416080c6814327a429d86cd0c8101b651d8379112210d424181e5048602a453a403b947617bc3f98a50802f002451a800714da28ec1998891086a005c01d851a802f002451a8a41000e29b451d8333034a03b407180170f5a0fcc4b2886c802f002451a800714da28ec1998891086a1aac51b86cd014232e45e68269146a28dc2eb82471482001c6ec81a5001229b451d80af1bfa24dc71e833100be39bc51980f500da1f140938017119e1e92050c0e307c2028425b856501d503b65368a3b112228d421a86ab071a0dfc138824106a628444c980a103fe1aba075c5350b75038e51d837900460d3432f81b701730db453a40af88fa1c32052c4350c42187c07880a901c60904357403b86fe09c41aa83530736184417840078e9e28f451a8937000e0024520807f015a2f341348ca302ce01ec0d2800712ca1cbc1698a3d146a0024520880300fe207c65d8e4d0d320cf401d8dfd17c639bc2678e3b0b1e361c6b9846d1bb2021403880250aa205cc6e2876505561ba420e8021014a0f0a056c72f0a621b9c47040a5880e330c65680ad080502164b2872f05a60cf434c885103ca021414b88bf0e76205c4078a510e2e1f6a042c9650e5e0b4c428871d03ca18fc40a829680ff0cf449b82350d5619cc1a78571146e146c0ce8b5b05d61ed42888895104623e2003ca35147a24dc11a8e3b1482002435581a5147e19cc1a785710bf6105c6ec8a3705d6328c1bd874f034224dc51f834f146e1b3403f8e6f1b0e163c6b98bcd04d2059c03d861505561ba435583cd151e0d841ae851b1c9e08d40038937069e1aac51b83cd0d9a2a3c28d8235118205e44578385111a0a8c5a4896b12be16a40754007819232b422e8a590276001c55d83f3102223bc49e846d115a37f40108287010a0f0a003c39710da25ac18788c71cde068449b86ab00ba17cc4578ab101ca0e1418c888d1b8a37f409a826d149a0f0c00383390161021612c8dc480ff04640d340258666272438a8ac50211005e5378a3b0b9e224421a8dc30d321aac51f8e4f002e090c011837f06aa0d4c1cd86111529008e51d84351122284451b851b036e10ac2c387090a21005e1f5858f1b0e35cc3a9826f0556328c3748cad083a11740114009834a361c2c78ce71ae62f34134800918aa0b743e2823907a2) (ReplayFast.packedGroup 6 0x37f46ec8297045608a4651826500f6339430a83d116621ba452c813b002228d4012805f148600240ce8a370d9a001c0be81450e5e0fa440b851b12ca0b4c0508297147a0f34221822b0452099471e88ef1bfa11b46ec858f1b0e175c5e682691972091c6b98ce507a21ba4651807b0c2a2cc452c813b0dde1af44018be31246052423280c9095e08042c18d7b006a09d41d18e6f035d0046726802b18d203246568e6f19860102004c05f146e009452186cd146a175c5e682691972091c355858f1b0e001c0be8d73147e004418f814918d203243e2862d042a0aac20d8a590276009c1878491005a39bc10080e9156e37f404e8d73004a361c52c80351af60e8c0ca8ca300be28d4355800702fa002400d88e911d613b424c8602804f00942c78d73146a28dc2eb8bcd04d232e4123800702fa017c5218a3f002208d41b18905015e052406487c50c5a0aac10a841b1b0e296409d851b072e0f3404688ef10da2f8c6fe83f308da08ac1148201194609946bd803519ca0e8c0ca801b1c7a248c35e8465095e160c13a8dcf03322744013401b8a3611b40be86990052371473780de8023290c51f805f146e00943668a350a36175c5e682691972091c355858f1b0e001c0be8d73147a38ec0088601072e1aac088809f115e2ac4559822b045200bc404826501a5004663480c90f8a18b410a82ab0836296409d822b0452080465182651af600d467283a3032a39bc00d811b01d20a646fe8be30d7a00244a881230b0609d46e78010803728d4012805f146e18047378ca30a360e5c01d8dfd0012017443683f308da24f40584009800e28d402f8a43146e1b343008e6f19ca146c1cb86990bae32e46b98bcd115e2ac421d8ab31b8a00bc388870b101200246e684850aa2058c00d8c57055900be11a86ab02fa0e5c457843b112e1264104870b0e2e07fc28e86af069200ba03fca3500be1aac222407d830a060c173406394820c7c08c8315061e23ba013ca3f1c9e0fac37e8a6b1bb2009a02fc0071472290c5208183030a1aba01dc887113a0394276869c80671d2c07240299392072a012c2251481006e0cc819513a20d0c727819b166e00a200bc729021d003e51982450d7222743a58117054a0e5c5a483e915761ca41d781df018204dc34140098baa17344044007948628d4003800f0012006c0128a41110e21bc5368a3b086a0ccc1d88a33021a27bc2fd80170c220e6a012ca35001e002400d8a411cde146c2e685fd1bfa01ac03789ad0d562f345378a3b1b8624dc6ec843511220ccc2e78e3d004a28fc72682251006022a012ca6f14760dfc138835506a60e6c3088158802f005c2fd401b947a28d449b8009001e146c33980ad147d006644386ab147610d419987870bee1efc0778a33090600ec2c3831f026208243c84009946a003c00c86ab14da28ec21a88910666009400d807f147e01f400c8007004a37645368a3b112228d421a800f0d5611f4344867d0d1e37f4004800f08de001c344807d146a290400c807f147e1cbc4b2802514da28ec21a86ab0e9e00ac169833700be28cc05281310e3500260198e6f0011006e0778a7b0076018c00d82430842211c3a0407f804a003c52080190e9e03b203ec2251481006e054801a80670f8430984b701b60daa012ca35000e003c00c8a6d1476173c1998891086a370c0128e3d0d5635cc5e68269146e32e42eb82470d9a00cc6c3858f01c60fcc1b383e10baa058c0778447096e2f8c34a868f1bfa036c03e8ce50f8a0f4430a86e9166210741e1807f147e393c1f58dd9025501fe29d89650b7900ce1128a40804b006451a8a6d126d006e03480711501006651e8a35126e08d400c801b00661304373874f179a09a4651816700f63764003838d103e32ec249800f147e1cbc51a89370d5635cc04282d300e210bc2b9813102660414012846d02e629f42898a5b1b8a1d9434685251bfa0aac62b82dd1cde0c92019c019147a28d449b8235071a28fc00d800f08ea0cf406787b508da02140388173001e28f451a8937046a0e3440f8cbb147e11d423c873b067a1f346e284cf1c76163c6c38007001e1a546728d73179a09a412383d10dd2107423e8dfd046a0e347268e6f194601ec3b28b3107863764010401b844a290200cca3d146e207c04780b9046a0254737800f146a28dc2f28a3d14821aac04c891d03421b341e680af00fe17ec20b836106f6006420b837b072e0f340d0823501321aac4608959013e1d3c45780e51566042406988088033006c48e874f0b1e361c6b98cb9179a09a451a8a370bae091c651807b0c2a0aac37480c9195a117452c813b001e001c3498ce50b9635ec01a83a3032a156408d8dd90bca02bc51e8e3b0d5600640198595131500665f181230b0609d46e781991bbe0be400c80110b3637f40538dc480371364479811903c603ec3a7801b01ca04d2069cab707e6167c43640c790e621ac428408f946e28f440f80950b1e361c65c8bcd04d228d451b85d7048e35cc003800f0d2a33941e886e908de2f8c518847d1bfa1a3c33e80b9046a39bc2f28e3b147a29042b8891d0fde0e5c03f8dd91c9e328c03d86151662296409d808f08f211d42f286ab1182027c3a7843b02e21c2c4e78716811f032465685cb1af600d41d181950d7a004404780d301aa1fc401040b9946a)))) (q (q (ReplayFast.packedGroup 6 0xde4015889d113622a46fe80050486197c138866d01520b14151835f1c9a328c1be87d9164601c42198173041600441608e3d061215540608695074205aa002ca3714820104521801b00ae28ec51980970c6e00546e18c6918aa095c2e38821016610a46b982ab1b0e163c3748dd90b9e097c4018be316d20a841e181b30e9e00ac44e8dfd115a17f44b2872f05a60de4115822914b232ec06b8a3103d605ec041809d04820e244bb80e719462c8c0028071103a14b40b98e3d06da0d4c16082c706fe22ec0688e4d00be016400f40059462079419b800507fa2bda04ec0a905461082015c9650e5e0b4c2fe817b005604cc6fe402b947628cc31b8803146207ac354817b07ce11641f9802b04861f04138834d01522944726833d0a3238f409089ad013100ae51d85fd08b20fcc1bc872f12ca28cc3548559013e0e9441b888f11120ffc4e989e500561d8431440978442290202bc96514661aa42ac8a3702f60a440848af5046a28f429287af0e5e277422c85810276286200dca37148605ec5208a3f003619cc1c68a3b0f8e090411f822b01fe1e4c51e401b948208945218a37147e0dfc0bd8a4100ae28ec1a9804114661aa42ac838d0f8e090411f89770bfa14b41cb874f04561abc42e80f10f5e0eb42e285c1119610841bc870f0e46223c444863507d224fc0a68a3101a207ac00d4057946e28fc5218041146620d451e86a9016e28ca020ca41044a290c673801518d228dc5208083089e315412b8a330b8e20840598b31024624946c3805300ae1f3c5188be116d204c45c482211ae622ec52082211ae6037c51b8a4302f61ddc51f8e4f0eae0e3451d8dc31bb20a0c2e78041018637f40d98ddf13a226cc1a1809d012b007438080bb0129015e51b8a4302f62904041844f146604bc09683890cb2124c51f81410e9e1abc054872f0eee0b4c51880e50392015c5c180ef012e028c143815101890506520812f146e290c0bd812d0cb228fc114877700ee28c209dc3870cd9011609680450d5d04e65188489034501de03b807312ee0f2a09bca33129617142ba40918122077a09ac89d157904ce51d87bf10fe027a098ccbb146e31a45198c5501ae2da42f140ef81de28ea095c1ef0e59048e65d8122824f07b403f8087099e393c45a412399461fb2088ce4d103e38f404c410f9466147c506410d947621fc3a8803f0d421c544a881f709ad03d651983e30b860d2c07a8a328213290c0bd867281a706340694107946e110c05789df15d504164a88a3b139221fc38a84b881cb297407240fb946e14bc3c486db0896061c02140f78b22093410240f587c61b82077c87f0d0103b6011820481cb17f403b81eb02f60f2c396811b0549038e3ff83d881bf163c3f5409f813e1082069c4110381030620d80d280bf017c3f580c081b7163c58f40d7892e31a45198c550b8e2da458c40d5915a225200ac0151485001e5208221000d034e12f845b0181032649484fa8187361c2f188bb0185007614a801c812b01ec04a82f28143361c5c480a08187163c58f40c183660262042c6bd13a2021205dc0f71c7902e612e82368163233411b408b81162332042ca6b051a0212056c7070565029e44f8930814b227421f40a18b1e018a020c5cf0081027e5308352810b01fc04280c2813b37f45a98b3681332744046c3430dfa01ec04682f2803b01fc042801c812b07b445a808680cf3764033408f9946209a046ca6b00fe07b2045c4970c96041a043ce690a290216733820280ff399c28a407b9cde085a033c6ed04c5019620e826280c704ec377405f8dda1bba020c6ed0de100ee5928a82806b1ec4031402f81f62902015c161146500a60568a3e804f17940504025817628d2011c06700c90086270805280370164043401980321cf41c540198ba228d4028880b0fc2062c4308664802328ec29e834d0c3100263af84fb03c9001e5218007001205fc0c083d4801328d402f851b146a00240128a3714762244003817d00321cbc4f48965015e00a40128019146a001c0be805f146e1b340a289e9015e157429d89650e5e00446fe8a431cde002449b8e3d147a28ec21583330b9e10d44488dc30bae2f341348cb9048e163c6c38d7300fa006c67280c900fe0f4410a8023135a0de40f286e907861f043878a750c6a10746ec86170042009c1a3402994661d3c16987d8804f240c726401b8e5e290421a8a370d5605f40a4896500561d3c1dd886d11361eb43d387ab0e72051200cc0111bfa00945218e6f146a002449b8e3d147a28ec2e78dc3146e175c5e682691972091c0038d73147e393c1f58019147a28fc1f58e4f1bfa39bc5208e3d0b1e361c6b9826900fa052467280c907a2085437483c3083a3764010401981ea1f1431682150556106c1e1841d1bb20082008ca41146a002449b8a3d00be11f400c40099482017c51b8025148628d42eb8bcd04d232e412380071ae6002407a87c50c5a0854155841b0e9e28cc2ac8a3702fa068451e823506c62414057800f1bfa146c1cb86ab079a1b3447983e51ae608ac114820104ca2694737809d0aba214432186491152226c1518161036a1df2004c74f00be28dc0128a430d9a0f3451a851b0bae2f341348cb9048e163c6c3800702fa35cc004819d0e5e200c4b2814508860fa4169879f17c623bc40b80a108da) (q (ReplayFast.packedGroup 6 0x143ee8a5d0a35006652182350522000c51f86e51482020c0028119001200c451e87dd0e9e076c4ee860116920174114822b006605dc027826516fa0b141ae806103c600ba009c163075d003e03a806b07f6143c283866f134d002652180031482046409e4003802a31a462a82571466171c41088cd000a000c06c8be316d200ec4b2853b148602c46c385d71bb227a439780090bca1b342ac85bf07fe053c2dc884b0c8211b41fc85c500e20b5421c80590036101c6b9830700a629643d388ef00c637f40078a3b1b860de438783c30c6a06cc4998111120614dc1a684570b0e22a42a4400f852208d43a789dd0f4500266ec801518d2315412b8a330b8e20844668005000603645f18b69007628c45218d870bae020c67386fb00562cc4211800f1476370c2e782d100ca06cc31b8019001e28ec51980030c6e163c00a800501b22f8c0158c6918aa095c2e38821119a2da401d8ce71662370c1688dd90b9e06cc37d842300ca361c4bc80131ae622ec58f8ddf08f60d0c00e872f13d22594519889d0e96014404d805b0f4615e4004892f126a010200ecdfd1366024472683eb003a022409f8e3c80330f2c00d8ca3197235cc59188bb0b06036c13a8ddf0126166c1a182b5012239341f5801d011203f471e833f021a37f2009c2211481003e001872f000a27a4519801501b228c45218a4101060a4411a89dd0e9e0f9c00c812f025a1abc007801303e6012c0c2885915fe051c44c81bd108628f200cc459019e27a44b2853b14660f2c08387430192034c51e86c114da0a942cc8410801f000c397800513d228cc00a80d9146225945218a4101060a4411a89dd0e9e08a411587a300ee099402289cd0289000e0018dfd148600546348c5504ae28cc2e38821016223346ec80191476370c2e7801f001e08540ad830700a60f0c12f81b313a204fc046400f802a0014519800f0ab2290c51f80190046015c2df86cd0bca00941218080804b006451d8a33000a005400785bf0ab2290c51f802300ae0de42f2891d04de17ec057836d14ea0792011ca41147e003c00180191476007c2c78d730b9e370c6ec8dfd1466001400a8e4f18d2315412b85c7104202c44668d870bae04bc09681b90cb232e430a82ab0dd2097c09f8a3d1c7a0fac04c8ca303661fb4213401f8442290200cca33000a005400785bf0d5215642f28a43148228fc148823513ba1d3c114822b04ca010c3ab818f015e28f41cb88050c79000e5198005002a003c2df86a90ab217945218a410106227400f80031476149c3df887f003228ec43f87bf0a4e1d2c51985bf0d521564097812d03720e242fd803d06da0fcc1f183ad01c6146438480228033015c09a8379007a03bc2c3818315820062011c98f0ed1000e3a5889d1466001400a800f0b7e15642f28a43147e1d5c0118015148200145198a43147e003c2ac889d0eae00e400f85bf0bca06e40018043015d008e02b8047046a02bc1c58024803f0884520400f802a31a45208c551466171c00f8257104202c46738b31060e014c0028dd900aa28ec6e185cf04be025400a8c6918aa28cc2e3801f04ae20840588ce716620c1c0298dd900aa28ec2e78dc304be290c6c380050bae020c02f8d730786163c3a581b3001e25e42ab8ca30046003c519855b00aa28ec3df800515fe1c24141854705c9008e04b8a3b1392008c0824097811a11ec6ef8b1f1176084c34b80ad076e1fb45b4871f197102566fe8221078606cc4e887bb0119024659b8094801f376402a8a3b0b9e00546348c551466171c00f8ce71662370c02f83c30366163c6b98257104202c4183805304be290c6c380050106025c0488a43148204bc096838900aa28ec00287bf0a8e14b4007409194862904097812d0712001404880a9071602bc007409780ae00f410988bb163e377c23d808d13920242046ce4f147e28f471e83eb011900f651d803d026a1624077409180aa28ec3df80050a5a003a01ec03d1465017e1108a4080ab29045218235045208ac0a381a11479011e42d88ee804b0a444ee8005015e0e1c4f389d506ae28f451985250c8e0094023826b095a048409b86bb00a9000e3a582350522277400183971009011e323810b04d500f6152812b11ad00e611a8a31045a1f7436d83fb089603ec243887510e200e401e80471196079415480dd0a6a02f41f44047909e0e2c461403d8e46065c055403995fe25b43bc4023800a020c27880d280071d2c096812f07120a444ee8979147e28cc47781e5072e0c3c00183e307d208a418886af00461cc42f08047147a0d8c176803d05c600e416540579466015c3af405998d231545b482571466171c4108ca30e0d015e02e80f4808b1cbc00280150a7628cc4bc86a7148204b409780d9146225941488045046613dc3a780af0e861e8c27d892f126a0a9c020c2a50f521b741ce402b98d231545b48ce704ae28cc2e38821194602b2011ca3312a203d40878808803f095c41088cd1946209a00dc221148100165208225003629045218a37000a29744018a30800b29041128004802328cc19e80230121001600a8c6918aa095c51985c7104202cc02086a9003628dc521817b085232ec0418d8712ca015c51d8dc3012e35cc2fe858f0c6e0aac3748dd90b9e1cbc401825f14622f8c06b8b6905420f0c0d9874f05a6) (ReplayFast.packedGroup 6 0x27c200cca3307c616ba009cd73046a175c6ec858f1b0e31a451e8e3b103e044c6518cb90a36097405c876507a22cc437483c300ca1af400c86970fda125c5f1812507f6004a00ccd8714b238ec51e8dd90b1e22ec0118deb1bda09cc23688530fe2033c72780088023007c00c8011147e39341108dd90b9e163c6c38003147200044018be30c96339424b89250dd2005451b8af51b86097c63480b316620f0c0d98dfd13a20d0c6b98cbb126e38f4535810100f60bcc0f6807f010e397c73088b512720c2c4d983451bbe2c7c45d869719461fb2008c019146e0044019811d13de08a408940119976000c51c800119ca28cc62a85fd0ab21aa412b859719461fb4008813100521a5c5f185ef0be218346678cd111560fec3da83ad0cc20eba008ccbb000628e40008a3318aa095c2cb8019002a28dc00f8ca30fda37642e7837f023e370c2c78d8719ca2494374825f18d202cc59883eb1bfa0b440d989d10686004471e802b051a200c03d8be305e62da40f6807f011226cc6ef80c3044235ca008cdc30b9e37642c78d87002a37f40018a39044235cc0078e4f006e0042014ca3314721564672813105322f8a00cc01f146e28f40148a3d003224da014c937147e1cbc0018a3912ca0cf400a8b0f0e9e1d8c45686e700520f9c1a68188804738ec51e8d8705a206cc4e888bb163e377c4d9808901f201ec09382f2803f28dc51d8af50b1e361c0018a39000231a42148ce5002a28ec1108d7307a21ba451b80730d5e2c3c45687630e9e371465d8dd91bfa28f400f811501e6006451f8e4d0052133c40180cf10a2067c5f1807104be125c0b98ca301661fb4598802e803f068451e4019946e01cc3578235133500564df80150032000c2058a368033000c51c8a37022e22743a58a370d9a17943ac872907d2151443e85950b260ef200aca41044a000c51c8001002a04e451f828306fe1d8c3364015800628e400a8035147a181400f8023147600d451e8003147200542b4855900320c7c3df8803128a0ff403c802d05060124549827f0ec60b0c05f866d0296032c066837d009a1fd200cca3f006500560018a390002005400f8023006a28f401882250e5e1d2c44e89650f461eac3d48a39147625141f98019050602a4077853114420aa40b48165007228e44e9896d078a1ab407440398cae00e44ff82190c5100e6397874b113a25943d187ab147228ec4a283f3003200cc4f781fb015203a44b880ef0d5a0f14158839f13a62d62018c035147a007c0018a3f06fe005401989ef006100d60118936806705b411587630cb100c651c86ab0a9a03a2011c003147208943a5889d0062159c2b2803500322514067872f0046164c2be83e9007227fc57a839f147a03dc01980c6807328e401180190b221d2c47b88850ede1db43b5839f15ea28f407b8033101100d651f87630ce500c6112889d0e9608d400a80031472000401a8019014a033c4b2872f07d21e9c3d58023047a27fc4378af5073e28f419e80f70ea20814408871d14a214c451089f904ee13044e980310a7d00d600a8003147228fc1a786ab01d100ce38e89f8806303844164023891e2bd451e833d0409007e00a80031472000451985590d5203a40be85fd113a008c0018a3914661564354801f01d1008e0998283092616d200fc5f10bde2bd41a78a3d01da28fa00ac225000628e436280310e5e25143a5889d07d21ea43d583f3014a1b5400a8a3b10fe1efc58586ab004610d433b8a94802b000c51c80310d8a259439789450b421d2c44e83e90f521eac00a801f147a2bd200fc27b039e286200ac01f000628e401886c50e96227439783e90f521eac0528a3b0f7e00cc4ff80148067000c0118a3a803f000c51c86c50daa00c44b289450b421d2c44e872f07d21ea43d58033007e09ec206801e806728f457a4031850628fc3b1826e805f1a5c007c45b117606cc58f89d11bbe003a015ca3f1c9e0fac00b400f9366003a012c2211481008e44e8a3908fa089c3aa882a803f073c4734019940a029a007c343166e0a5400740178dfa29ac007c07b001d005641981cf0a01003e03f81ed05e500263ef8b1f00ce0664042400580e2009a001ca41044a29040018119133200545188005001e1914004853b03a2020c4f482ff0bca157411585f8802b00140078645001229040018119002a088c00b883c801f00240028a410006046404181d1031a003c00c8a4300fa04f452e874f14de007651d85e512ca14ec4f4872f033a21f40a280af05a6190c32483e90c822c4444d88a9104624b458585490841006600488031461003e0028a3d001e207a00bc17d0d0e099a007ca3d000a002452080030232020c0e8818d007e290c4018a3114ba28f44b2853b13d21cbc4738857124e110c0f2874f05a500260028a410006046400a808303a206340048a43003228ec00e8491002e003c5188a5d0a35005e5208003023228fc521801d063e17cc11582290e9e124403e80191476001400485e5002e008c121824106e60b641a9801e8047290408c8a5d063e17cc194807d064e020c48e8023015e00d416240238232078c33f866c803f28ec296839710da0fcc1bc84210962186200bc003002a00742488009000a28c41fd80170919007600c893714790066521801900fa29ba00cc0191482000c00480311486))) (q (q (ReplayFast.packedGroup 5 0x1a403880af004e0e1c0b78dc304be1af401589d103660f0c59886150252022a006c3d3000628e4002851b00221b3400a800d00360354587401b8e9e0072006c58f1b0e000c51c800118d200442eb80051972002c6728d7307a21ba428d80191c7a28f400485cf0bca376400a8dfd0036000c51c8001000a146c1cb858f1b0e31a400885d71972002c67283d10dd2006471e8a3d0012173c36685e5002a37646fe8b0f046a0d443a788ad1692328c55d825d075e18545988a5900c61af401589d103661fac45d800d13e20f8c2e184950825006e6e1825f0d7a00ac4e881b307862cc430a808b17c622ac1fd86bf086a22440b18211090606441d74005803228f400485cf002237642c78d87002a37f40018a39000231a46728af51b86006c51f8e4d0bd62f8c24b808b000a01ac03785cd0b7e26b41108c571ae62da4651803b015a008459880a1001d00160088009003628fc2f58be30032173c0018a39000200546fe8ce50442007c0348004803f38f46ec8a3d15ea370c2c78d8718d2125c0588d7307a21ba412f86bd011628fc4b289e90e5e14ec3198e4d003e1bf403d82f303da01fc53589d103660f0c5988ca3104d007e3a780ea8037006451e80031472006c2fe8033023a27bc11481128037000c51c800118d2006451e8015194602e412e8af51b8638f400485cf002237642c78d871bfa339400d8d7307a21ba412f86bd003e01a40388027005627440d983c31662023c0948496803f006c0018a39000231a400c8a3d002a328c12e8af51b8600242e780111bb237f4672801f13a206cc1e18b31011e125c5f1816300d9007e00a8dfd003238f46ec80090b9e28f457a8dc30b1e361c0018a39000231a465180b919ca006c6b983d10dd2097c35e83eb00220a34015807b12ca0bcc0f6807f011226cc6ef8b1f1176007c0018a39000215643af806c803f28cc006803313de09ba00cc0031472004400483a7126e000c51c8011001200541108b0f115a18043a7871516922aec3e583ae80271d8c3394009800628e400080110d9a17942eb80150b1e361c6fe8c6919ca28ec6e28221161e08d46b9874f045208ac456801306a22bd41b18cb90a362414651800b0fde09741e888510c2a1ba451f8e4f16620fac52c80091b8a163c6c38015147608846b9800319ca28e40008c690022175c6fe874f045208ac58788ad00262bd465c800b07a21ba46ec82351946097430a8b310786019428d85e50d9a0d8c48287ef10a228fc1f58b4915760ebc1cb83e91c9e0c3c1a880190ba616144ae820905721c842a5800d0206003c2c6881b1bd9002671e80091176080400684970fee) (ReplayFast.packedGroup 3 0x4400789ef0065005e0028003147228c44018a3f0012004c51d83fb049e120411688ab147a27240078243048214b450e839703ca1d3c35780ab016a07fc39483f4801b097c0d986bd13a20032008c7bb1465003e3b1838c801b28f471d88b9002d002e5188803147e004a004c58f1b0e000c51c8001000a2f8424b864b19ca24943748c6901662cc45188803147e393c6ec80151bfa004c51d8dc30b9e097c00483eb07a635cc00781310066047408a811b0f1e1962004c937147900160018a39000231a400885d7000a32e4005851b003238f451e80090b9e17946ec858f1b0e00546fe8ce507a635cc1e886e9001a)) (q (ReplayFast.packedGroup 2 0x22c6ec858f1b0e00546fe8ce5001200442e685fd0b7e002c0078c571476370c01289ef16d2173c6b9803300760f4471d8b310dd20f0c00640118012000c51c8001000a28c44018a3f18d22f8404584971bb200546fe8ce5002628ec6e185cf002e023c6518b310042097c1e983c3036627441a1802b1c7a) (ReplayFast.packedGroup 1 0xa350e32290c5208007000a00041e68a368003000c51c800118d200145f08497016228c44018e4f147e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000080a000000080002000000004000004084008000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000080a000000080002000000004000004084008000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000080a000000080002000000004000004084008000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 86, 91, 98, 122, 157, 175, 205, 207, 215, 234, 242] 0x404000080a000000080002000000004000004084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
