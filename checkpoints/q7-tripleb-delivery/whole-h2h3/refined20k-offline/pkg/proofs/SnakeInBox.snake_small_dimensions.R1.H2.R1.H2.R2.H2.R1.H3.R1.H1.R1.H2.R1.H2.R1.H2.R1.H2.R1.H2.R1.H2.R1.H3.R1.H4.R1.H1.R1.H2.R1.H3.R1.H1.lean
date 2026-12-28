import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61dc39833) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfcdf23e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc758723e)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130e5a27a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2744888d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x113e2026a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe25bd24e)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xde19c17827)) (.fork (leaf 0xee1cc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xb613425843) (leaf 0x10960b264)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4346)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13b66f4dc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb6d66234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee5d5254)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15269d28e)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439865) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe260)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xced96242)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x136e6627e)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc6a8d3)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13783e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xe75c7250)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14c69128a)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14624c41803) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10e615266)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xdcdb224a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbfd782ee)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x128e4a276)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf5de4258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x159eac556)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 4 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 48 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xca15422843) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xcad8e240)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133e604be)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da394568a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x2b9))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13683c)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe45c1380)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1ec3585b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x133836)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd9dac248)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13e675282)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf1ddc256)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1566a5290)) (leaf 0x2023fc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 4 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbe16c0f81b)) (.fork (leaf 0xf21d42a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x105603262)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd259d338)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x140850)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb2d5e2ba)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1388c0)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea5cd252)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x14ee9628c)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xea1cc32863)) (.fork (leaf 0x1922a444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a432)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdfdb824c)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x144681286)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xc357f2fc)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12ce52278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12e8ac)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x15deb4566)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x120810)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132e5e27c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x19e2444788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114e2226a)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148689288)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1622b41882d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10a60d264)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd7da8248)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1418d2)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb8d6a236)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12363f272)) (leaf 0x3a43c86d0d41a630849052))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12b8a6)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 25 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 11 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 32 7 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x103e00260)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd0d9a244)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x137e6827e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb0d5a2b2)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b62f26e)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x129822)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xea1cc2a853)) (.fork (leaf 0x15224444809) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10fe18268)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x12681c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11e80c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13c848)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14a8e4)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1308b0)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x121892)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x134e624c2)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x15e27c4780f) (leaf 0x63e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11762744c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe65c5250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1458da)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xda19426845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213425845) (leaf 0x10d613266)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb024a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1428d4)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbdd742e6)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x126e46274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xf3de0258)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x149862)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x106e06262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd45a1246)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a66d4d8)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xb4d62234)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11f637270)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12a8a4)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15069928c)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023f44087d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x111e1c436)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x145683504)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11f80e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13d8ca)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfbdf025c)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15eeb656a)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 49 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12f8ae)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc7d8830e)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13e84c)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3544e895)) (.fork (leaf 0x13e2444788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11462126a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xe2dbe37a)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c264)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x124818)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13be704de)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xb7d68236)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12263d272)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xeedd63aa)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15369f28e)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xea1541a815)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1035ff260)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x122814)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13766727e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac728e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11a62d26e)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xe7dc8250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c2884f)) (.fork (leaf 0x18628c41803) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x134838)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdd5b324a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc0d7a2f2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x129e4c276)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf75e725a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15aeae292)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1005f93f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xcbd9031e)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe214426849) (leaf 0x116e2626c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1288a0)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x20230440841)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10ce12266)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12589a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f677282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbcd722e2)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x125e44274)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12c828)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1576a7290)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 7 7 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1422741081d)) (.fork (leaf 0xfa1d42a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x105e04406)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x123816)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x139e6c280)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11a804)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xb215429845) (leaf 0x11e635270)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xeb5cf252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x14f69752c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c440871)) (.fork (leaf 0x13623445883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe05b924c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x144e82502)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc4581300)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12de54278)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15e6b5568)) (leaf 0x6b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 49 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc9d8c240)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13365f4bc)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11562326a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe3dc037e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a288)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ae0e264)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd8daa248)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13de74282)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13a8c4)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf0dda256)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1488e0)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xba16c0e81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x131832)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd1d9c244)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13866927e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb1d5c2b6)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xe95cb252)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x14685c)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x20238440861)) (.fork (leaf 0x15226444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619430)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdf5b724c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x143856)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12be50278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf95eb25a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x15d6b3564)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21d439865) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xcdd94242)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13f8ce)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac678cb)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe6dc6250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14be9028a)) (leaf 0x1f23d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xa213c2684b)) (.fork (leaf 0x14622c41803) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10de14266)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xdc5b124a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x14167b284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11d88a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf4de2258)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1596ab292)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15a29416825)) (.fork (leaf 0xf21dc39867) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1328b4)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd55a3246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ae6e4da)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb5d64234)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xed5d3254)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14785e)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15a2444688b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1358ba)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12781e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x145e84506)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc658523e)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12fe5827a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1606b9296)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 50 3 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31833) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12f82e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc758730c)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13165b27a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c5788f)) (.fork (leaf 0x15a2744680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x113e2043e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe24e)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10960b414)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd65a5348)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13be70280)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x11b806)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xee5d53a8)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x152e9e28e)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d439855) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcf597242)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x136e664ca)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc6b8d3)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1378be)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe75c738c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14c691520)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x18624c41803) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10e615428)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdcdb2362)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c4f6)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc05792f0)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12964b276)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15a6ad292)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 48 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19222424809)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf83ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xcb58f240)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1368bc)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x128820)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14968b514)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc1c837)) (.fork (leaf 0xf61cc3585b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10c611266)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12581a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ee76282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbc5712e0)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x125643484)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xf25dd256)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x156ea6290)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfa1d432835) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x105e04262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd2d9e33a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1408d0)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb355f2bc)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11de34270)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xeadce252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14f69728c)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xee1cc33863)) (.fork (leaf 0x11e23445883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b268)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdfdb836e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x144e82286)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc3d802fe)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d653278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfadee25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x15e6b5294)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 7 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31833) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x120890)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13365f27c)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e27c4888f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e22442)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe3dc024e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148689510)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1622bc1882f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x151872))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d418)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd85a9248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13d673282)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xb956b236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13a844)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf05d9256)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x148860)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd212423809) (leaf 0x103e003fe)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x10815f) (leaf 0x137e684ce)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb155b2b4)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1298a2)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14d693524)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xf61cc2d853)) (.fork (leaf 0x19224444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619268)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdedb624c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13c8c8)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf8dea25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x15ceb2294)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 49 3 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xda1341680d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xcd593242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13f84e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c678c7)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x117e2826c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe65c5388)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14b68f28a)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xde19c27847)) (.fork (leaf 0x12622c41803) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10d613424)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea19431845) (leaf 0x140e7a284)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11d80a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13b846)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf45e1258)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1498e2)) (leaf 0x2023c460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 3 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xda19416825)) (.fork (leaf 0x1ea1d432835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x107607262)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd4da2246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13ae6e280)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb5563234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11fe38270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xecdd2254)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x150e9a28c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a2444688b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13583a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe0dba372)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x145e84286)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11f88e)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f65727a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xfbdf03de)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14b8e6)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfe5f525e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc8589310)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e8cc)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2444788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114621440)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe35bf24e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x147e88288)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124898)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x141852)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb8569236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12b826)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x153ea028e)) (leaf 0x2023e47b8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x7e0dc0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x168eca592))) (.fork (.fork (leaf 0x107147) (leaf 0x1035ff3fc)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x122894)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1376674cc)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728e3)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11ae2e26e)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe7dc838e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14ce92522)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xba16c2a853)) (.fork (leaf 0x13224444809) (leaf 0x154878))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1348b8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdd5b3364)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc157b2f4)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a64d276)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x15b6af292)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 48 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca15424845) (leaf 0x130830)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x121812)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e6227c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11762726c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe5dc4250)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xba15426845)) (.fork (leaf 0x1021fc3b86f) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ce12422)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x142854)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbd5732e4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12c8a8)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x157ea8290)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14227c1081f)) (.fork (leaf 0xea1942a835) (leaf 0x14f86e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x106605262)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123896)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a66d280)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb4561234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11ee36270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12a824)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14fe9828c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023e440879)) (.fork (leaf 0x13623c45883) (leaf 0x185703604))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x111e1c268)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe05b9370)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x145683286)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc4d82302)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13d84a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfb5ef3dc)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x15eeb6294)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xca58d240)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x115623444)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe45c124e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148e8a512)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xea1cc1a833)) (.fork (leaf 0xfe1ec3985b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xd95ab248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13de744e6)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xba56d236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124e42274)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf15db256)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x155ea4290)) (leaf 0x2023fc7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0xf21d432835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1318b2)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd1d9c336)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1386694d0)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb255d2b8)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x138840)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe9dcc252)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1468dc)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xd219c32863)) (.fork (leaf 0x19226444809) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdf5b736c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1438d6)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xc357f23c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c651278)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12e82c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15deb4294)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf21d439835) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xce595242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13666527e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a8d3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe6dc638a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14be9051e)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xba16c2684b)) (.fork (leaf 0x18622c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10de14426)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xdc5b1360)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x14167b4f4)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbf57723a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128649276)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf55e3258)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x159eac292)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 48 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xea1941a825)) (.fork (leaf 0xfe1dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x108e0a264)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd5da4246)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13b66f280)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xeddd4254)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1478de)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2744688b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11361f26a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12789e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xc6d8623e)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13065927a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x160eba572)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc2f04e4782460dfa722cd950a9e1522721c1670fd539063d387ab057938fe220840e9c7b1c8439388029c6b1bb471a4e3b8e2a1c444014e3986120bbc71bc2af05623622714ce290dae38d63788d8e9c67090c6c44e318882110c2f34e2f81be03846c64e2d8d5a1ac46c54e2b8d3e1fc2714c7f30da635cc36b4e27854e0a8c6c44e25848a3782711c2ad05563622710c287051a363270fcc89193137666ec8ac89c3b37645634e1b9bb22b1270ccdd91585385e6ec8ac09b6336c44f04e159b62277a709cdb113b938466d889da9c1f36c44ec4dbd9b7a274a706cdbd13a1382e6de89ce9c1336f44e64e079b7a272a6d7cdaf136938166d789b29c0736bc4d84e019b5e26ba6ffcdaf135937f66e989a49bf736ec4a74df99b7625326fbcdbb129537d66dd89489be7371c4964dc19b8224726f8cdc11235370e6e1890e9b6f370c4864dcd91fe37346db88f09bdf37344764ded8fca197a6f5c7e10ca137a63f2849e9bcf1f8c1124de58f4e130c2e04de38d5e1fd26f0c30105dd377e3f5858f110616326eec5910aaa15f26edc0d50fcd376655e8d97157d375e0b187ea9bab1cfc3a08d8a99831fbc1358cc104e534d63f4857d10fa15ea6d9c925124e36b626280890fe536be4d48d95135536f64e389c91b73159c09287ea9b6b26dc41e89b89b6327546ce89d69b7f13bc3f64dd1932a264c41a89689b9725f4060897e9ba7374c4c7897d12fe37146e98dc91b76263c6e5893f129e25846e98dbb1b8e263c6e5899112ea25dc4b4895d129a374449e4dc592a620cc4aa4dcb92fe25f449a8829126d374e6e98dcb1b7625446e489431b8a24cc6e089231b7e36c46da8db91b7a36bc6d68c97192a22ca6d6cdad118136be6d788ce9b7b36f446c4db99b72239a6dacdb511ed36c66d889069b7f36fc48a4dcb9b7637246e38dc11b8625944b3895312aa253c49f8941126a24dc497891d121e372c6db8db311de23c447588df1a6a23726e5c8ff11f223ec0648dca9ba736ec6e48dc712f225ec4b48dcf12c2253c4a08dd1925a249441189269b9f25a44a9882f12a937366e688db1b2223726e6cdb311bd372e28f87e69b7725146cd89469b93371c6e289309b8f371c6e48dbb1b6e36cc480890311f623bc47888eb11be34cc46e4dc99b8624426e3cdc1123d37166e28dc31b7e244a6e2cdc11241370e4848d991215370648b8d93123136fe6d88dbb120936c66da8db111e936d66dc8db511c936e66de8db911ad36f66de8dbf192a324c4584dbf9b5a22fa6decdaf119936ee6d88db711e536c66da8db111c536d66dc8db511a936e66dc8dbb192632444574dbb9b5a22f26dccdaf119536de6d88db311c136c66da8db111a536d66da8db71922323c4564db79b5a22ea6dacdaf119136ce6d888d11b6636d46468c8b115136d66d688b69b6736bc4624db19b6236cc6478c8d115536ce6d688b89b63231c6d7c7e3118536b63ef88b49b57002443d800a9b53002443c800a9b4f002443b800a9b4b002443a800a9b470024436800a9b43002442a800a9b3f001440980069b3b001440880069b37001440780069b33001440680069b2f000440580029b2b000440480029b27000440380029b23000440280029b1f1f943f087fe9b1b1f8c3ef87fc9b171f843f287fa9b131f7c3f187f89b0f002c3ee80089b0b002c3ed80089b07002c3ec80089b03002c3eb80089aff1f4c0054d7d8fa2002a6bdc7cf001535e63e3800a9aef1cd40054d758cd6001a6b9c669000d35c633380069adf19940034d6d8cc6001a6b5c649000535a632380029acf19140014d658c86000a6b1c56f000d35862b680069abf15ac0034d5d8ad2001a6adc547000535662a280029aaf150c0014d558a82000a6a9c4df000d354626e80069a9f136c0034d4d89b2001a6a5c4d7000d352625a80029a8f12c40034d45895e001a6a1c4ad000d350625580069a7f12a40034d3d894e001a69dc4a5000d34e625180069a6f11dc0014d3588ea000a699c473000534c60038471000934be003846f000934b6003846d000934ae003846b000934a600384690009349e00384670009349600184650001348e00184630001348600184610001347e001845f00013476001845d0001346e001845b0001346622b80089a2f0fdc0044d1586620022689c32f0011344619680089a1f08d40024d0d84660012685c2310009342611780049a0f08b40024d0584560012681c22900093406103800099ff08140004cfd8406000267dc1ff001133e609b800499ef04d40024cf582660012679c131000933c6097800499df04b40024ced82560012675c129000933a6093800499cf03fc0004ce581460012671c0a10009338604f800499bf02740024cdd8136001266dc0990009336604b800499af02540024cd581260012669c091000933460398000999f01c40004ccd80de0002665c06d000133260358000998f019c0024cc580ca0012661c063000933060308004997f017c0024cbd80ba001265dc05b000932e60158000996f00a40004cb5804e0002659c025000132c60028023000d32be0028021000d32b6002801f000d32ae002801d000d32a6002801b000d329e0028019000d329600080170005328e00080150005328600080130005327e000801100053276000800f0005326e000800d0005) (q (ReplayFast.packedGroup 6 0x37c46db8f471bde23a440c88ea9b8b25a44b68dc51e913e7e4a980ad12a93e765c18ec117093e6e30487ec9f33054c3f44f97816a02cc6c44f958b4238d27c9ca170b3228627c8c3411b113e3e06b87e69e8f3d1c47e4dc19b82261a739ce7318b93e367398c5a9f1737044c44db39b6624a2797cf2f12713e263f7803b198e09b2776c1cd03961fbc6c682151dda09ca7a6c245049208ec7a6875c9f0f30dc1f88c389f0b06dc41f81ba9f07043c67c81b89f032cc41478b329e57364c1538f2a9eff29942fa8a669efb2e0c3798b849ef729942fc8a669ef31fbc1358d0704d93dde713830505e93dd62ce81911b1e3dce6cf8d8c9ee32a8c6e38aa09edf29cc532885314cd3db6176882d05ed3dae13787ee9ed318dc3034f6789ea181a7b2c61b0c113d8e09183869ec31fbc139881704dd3d7e765849b0fcd3d763b88f229eb705ac3f54f599b8e18c431987eb0fce0fbc0298dd69eaf047c31887ea9eab1e9c3d587f304320d927a9c2f310be0bb27a8c7f104760c747834f4f8f023ba43ae4f4d8f021fc27a5c219086e0d926e6c6ef0dd6200a6fec6af0d6638fe71f87f69b9708541c883689b9f086421383649b771e4c35787f29b930fa409f83b89b8f1fb46e381fd0c721faa6e3c63b0fcd374e18e831f0fce37e626985249cff39fc3fb4dfb85a21bcc3f94daf892e12646dec27f0fe136c619e83c106c936d66c884789e8b3d146da8db11b7a38144e28daf1bf637e46e98dc71b9236ec4d28993134e254c6e78dcb12aa265427d89269b9724b44a08dcb12aa254c4ca8993126a24dc05f851d0fcd372e4a7893d129a258c4ba8dcb131537e66fc895d1bfa37444b84dfb9bfa37446fd8975131a374c4d34db593c627b27a2ca0113fe3d144f78db513e13d1670289c11c1a38546e1c9e313d538167028dc31b8226347a28dfb12ed370e4d18dc1130e25f44bf89a1132a20dc4c94dc19e8a25cc4b88dcf1e9337dc4ac4f459bee37e44af4df79bee3d147a48dc11b863d1c6e64f499b6624aa7a2cf2f12753d1e7a38f450fce23e424d88fa9e8f1fc47a38f450fce23ec24c88f89e8f1fac47d805911f13d1647c8ecb11f53d0e5578da115613d065748d9f15d53cfe3f78af704922be279ecf3d0fce2ef41918bbe9e7b2ef47428bbe9e7730b47688c2e9ce739cc62c842b18ad39ce73987f69be731e46d48c7a9e7332046d58c829bf737e44b18dfb1e5e372449f4df99bf23ce46d98df29e733cbc49e4f378fea3cdc56e822315b53cde3f88adb0cba2b7279ac3351c993cce08c817102d5390e3f58175008a390a798ca6503c6299a797c9351ca624da796c993132a14ec29c8d8e9e57020403a4f299b1e366c6c64f27890215fa792cd970482083c1044f238eca22743af4f2189c611fc23c4f1f853e1fba6a3c7eb0b1235746a38d8e9e3b1b443f94d5d8fd63b3c6ae85889e370a8414b8d8c9e331fac31e85651d9d3c5e3f783d919813c560c881509e271fdc3c788a10f293c466698cd703693c3e6728cdf03693c3620a87f69e171f9c27a8f098c6e1492783c7f11c4236340238e569e0b1ce439d8d8a9e0715e43f44f018fce14a46a58eff8a6a363a776c7ef0392072c0e78d8d05263bb44004efd832606546c44efb8fde09cc660836d06ca34346798d8c9df3188c0f687e89def340c6c64ef5904a06e2779c1cb021606ea778c0bd0c3e00f43f44eef9c5e363401c80bc9ddb1fbc1de829504e53bae0ca80749dd319c433b8d8a9dcf02ac3f34ecb9d9601543f54ee587860cfc1b24ee386ce3b861c883931b193b7e1aa83531b113b763f986d711321b626a5c7e70a52352c2924edb9c4209b276cc6d30fe53b5e0e68d8c9dab1bfc3808d8e9da706d441081b89da30f543f74ecf8b0e1faa766c393021a0daa765c057093a1fc2764c53d0a7e200a763c7ed0b76182275fc7ed0c3e3afa739cc5718b239cc3d487f29d8b17ec2fb88029d87187c3044ec18df61bdc6c74ebf8fda139431b860a9d7b10dc15e4ebb805e1fba75cc6e30fe93ade13e87f09d6b28745194eb394ca07445334eb1910214ba757c0d90fcd3ab630887ec9d571b6c3f94e81866e3a02754c6e911121b9a753c7eb1cc221047214ea58aa21522751cc411b4a310a750c33d08313a7e3f38e9d83ee036a74dc0db0fcd3a6630f87ec9d2f1f9c41380d49d2b0bc443382ec9d272d545b44e919796368c5e64e8798c63a1a747c869082d3a3619e84109d170fd41134e898fe20fa413e4e719ce231b2743ce7118d53a1639987f49d070cdc72d4e81884e106273fc419109e103a6aacd6b1aa939f6295887f0a5939ee32b86e69cf310b420a4e5b8fee110472d4e778b26165c4014e75981a0e546074e7398ae10e462c4e7198ce369c6344e6f90d60bd2735ce6b0fcd39b62de85bb1b15398e3628e629c931fd435e8e490f7e35c42f38d5f1b1d39ae292888b0a4d39a62dc85b71b15399e3f6861f0c6e13943054e658aca362a731c6c31b1539860b687ea9aa335446c74e5f8aee1fa26aacd551b15396e3fb81971cb5397630787ec9c5338a43f94e5b8852105a72cc6370c15395e3f88e5710b609f272bc2810fe139562d987f69ca713543fa4e5188261fda727c23f04723622726c36506da33cc1c88d8c9c971fac09183e51bad38ce1258e329ae31b7c6b886e49c93) (ReplayFast.packedGroup 6 0x419c6d9906d1769419e833906b173d419e83390691715419e831906716e9418e831906516bd418e7b89063169d3dc679b8f7116713cde79f8f3716453cfe79f8e191c26385c5694f3f9e7e2c3270cd05f1c32418454c505fa0ba417c541505da0b64174536505ba0ae416c52b5057a0ae416452150579bfe415c51a4dff9c0e37fc50f4e07a0aa381c50550559c1e41544fb4f658fda04fc7b287e89c9f327464d8d91009a393c0164df39d0a0ca2794c2a10d461aa414b8f289eeb166c0c58f749d4b365439e85bb1d493cee3e286ca9bef1f2c3304e059c0a37da797ce0513063cbc79d899a9c1f38147078df313093a8e7518e72a0ef41dc739507b9d4641ea856d07720f542ae6058c1ca153302460e50a79816306a852cc091835428e5f38bf8a1432f9c5fb509f975236da84ecb81172d426e5bf8b96a1332e045ca509796fe2e5284acb5516d5424e5968b42a1232cbc5a1508f965e2d12846ce01162d37665468dd8a1172a3c6ec508994c629da843ca6114ed42165318a78a10728ec5264f459e8a28aa840cf45145137de4c18e0e9c0b38146fb895a9c0b255c4b74e1f98e2387a701cc6f1c3d38366388c749c2b31bc63a507fa0fe284a6e1d07f14213d1683f8f451429384670889f8a0ff41fc6e18e151c1a380c70289c2a0ff38444fe507d9c2227ea70fcc731c3d39c66328e709ce73154739507b98a639ca7c6cc511f1941e66278f8c9d4730ac751507798523a8a7a3cc271e8d41d66128f469bdf308c6f75073984237ba838cbeb1e7b41bc5ee4db7977636da6f8cbb91be13a465db8e911e7a2f12748ce9117a541be836906f17623cf45e0506f9d222f3a836cb9b20d72e1c834cb7120cf2d6c832cb4b20c72cd47b8cb1f1e6f3cfc5844e0195b23802704cad71c11382e56a8e0a9e832b447094f3f9c2e3cfc7a08acf1e6e2b7a7a0cf4115d93cfe79f8afa9bb32a7c6ec4e1d953a387270dca9b1c353d0e54b8e189c2f418470b8f43152a3dc45524f439e862aca830ca7f20bf29a482eca5320b728fc82cca3120af286c6ffca071c0f41544f94e0f93323cba82acf3b20aa383c70389bb132e37fa82ac9e313c93cee4c08df392ae25aa6fac8eb1be93ce64748df49c3f387c79c8df318fd3ce679c8c869c3f387c79d8df318f93cee79c8c849d473a8c61f8f3b18693a8e7518c489e8f3d1c61e8f3b18653d1e7518c469bdf37bc61d8f3b186137be7518c449b6f36dc79e8bc89b6f3a445eb4df19be23cf45e34df19d222f526d9cdb31e7a2f0a6d9ce9117a138067008db31e6e2b9a6d9cf4115e9380679f8b029c1338247008f3715c938067a08af29c133cfc5804e0b9c16382479b8ae29c133d045784e0b9e7e2bfa709ce131c163cdc5704e0b9e822bba709cf3f15f937666ec8e131ee22ab2709cf431575387670e8e131ee22aaa709cf431571386e70d8e131ee22aa2709cf43156d386670c8e131ee22a9a709cf43156938467088e131c0626fc7054e1193c627a2797cf2f1c22382470089bc9e5f278c4f34df59bea3cbc6d98df11b6e37bc7a350538e7a154c2d68fda9d0b3a143f383270fe21cc43fa4ef79b2e1fbc1398cc11dee0822790cee91b16124c7904dbb885210ec21b8dba9dd7364c0478eeaa0a336540a2811d0201413e6c9807d00e941363f686371ecd412e6ca833b020e0402793c7e90b2a3c9a824cd93014e023c03a4ef38fd21dc42af857c9eab1e947aa4ef58396042c77a8ef29d431fdc2138ea0a08f36447904f158fd200ec78a50459b2a3a92821cd97041e0ce410450418e4a1cc43978ee705e940fe02587eb009a013c3f887810b0d36ae6d587d49a1b114c3b04ddd9bba1fa26d2c3dd1b4a0e5c14883f89a0f341c6868368a07b36741c9811902e2043409c503b8fd2055441c8156a0731fdc20b886b08253a5e74b8eae9ae335c43fa50378c161fb281acd9b014940ce2c487eaa063163c3f5502f882e1fda816c40f0fed40ae20c87f6a053368432050278b161faa812c58d0fd5408e2bf87e8a0430af43f9501f9b2e192a6d3cda70f9140766cf866ca0371a6c3f84da99b52115280cc60d0fd9405e30487eca02b366c27050138db21fca808c6e10fe9403e37487f4a01b1b543f9500b9b2e0822804cd990965401e35087f0a00b1a743f850039b2a0402800c2bb0fe53ffe15f87f29ffb0b043f94ffb858a1fca7fccda306653fde16187f29feb364c03a4ff384d61fba7f8cd9100593fbe0b487ea9fdb09a43f74feb9b3e08da7f4cd9d02713f9e0b287ea9fcb05543f44fe39b3201a27f0c1510fd13f7e0ab87e89fbb05643f44fdb9b2a15227eccda104013f5e13d87f09fab09cc3f74fd384e21fba7e8c26d0fdd3f3e2bd87e89f9b15f43f44fcb8aee1fa27e4cda90f993f1e14187f09f8b09e43f84fc38dca1fd27e0c6df0fe93efe3ca87f69f7b36ac3ea4fbb8f1e1fda7dcc60f0fd93ede3cb87f69f6b1e4c3fb4fb38f221fda7d8c0d30fcd3ebe06887e69f5b10443fb4fab8a561f9a7d4cd93096d3e9e29787e69f4b14943f34fa38a4e1f9a7d0c6110fd93e7e30587ec9b8b181c3f64dc19b5611627a4c397073620027c5c03f0fdd380e7018f8b133a37444c98995133e14dc4bf898312da3d244a98dbf12a93e2e7c58dc112fe25f46e28dc112fa3e2c7cf8f4912de255c6fa8f2f1b66))) (q (q (ReplayFast.packedGroup 6 0x423689e908c9b87456c6e151e7a2b6384282ad1a122b6415283fd15b20fd418e8d0913d22b6418c5b94f37a2b644f48d08f369c33456c8d08e18a0b7456c8d0905a9ee346848ad913d1ee22d32836d1a122b641b282fd15b2342417a8f2d1a122b641745404dffa2b646846ff4e07a2b646847034e0fa2b646847074e05a2b646847025057a2b6468482b8a5aa107420484150ad9f0e42b2751cf871d4541ee7c3907a9e8f3e1c7a350759f0e41d2851d1212145428689090a09be3467c6f84db7a33e2eac6db51e3a2422f8a8f0d12117c9477e27484eb1b15477622283e1064207e42288dc0a3b713a42758dd4a3b3048480151d79b1a3b8410b8366997f3e6465f8fdc9ed33da43f651d59b1a3b8410a8366a3a71dac3b78802a3931f9c695848b1e013c9e3f48f27090216548e451d18c0618046c751cf8d6e1ae46c551cd87ca047c6eb51cb8fd2408c8e4c8911e0539867f388471cc1471e3f4803d03d2433a794cb311e522cca8e2c7ef0066439a8e1ca6503c2299a8e0c5b31cb946fe12082471b1146f63f98087086e40028ddc7f70b661efc7dd51b9899a3ae28dbc9950a6e264a8dac7ed0b661fb43198606a3671fa423f86271f9546c68d0915b1c0e3ad46ff8f93140946be144828b100146b6392870ea357388410f8fc6a35342e415c8dad1db145568aa87f4a34f121423e8db4a34b020c0e681baa34704448d15169886e45a28d1c03d07a6056a7a2cb1d0fe22cfc5a08f81164a466e5828b0e9e732cec59e8f81160a4182855cf87180e45ac855907b20ea467673890791d0e4672840d15b21023ce45018df523363d1279ccdc31e8937d68ae89eea2432f648778bda9f0f3e1c3f88c39224245fa8d0d1a11bea120c79c51a18fd21fbc79c80411be9467e5d791771759467663b8e1ea337384483f519987c60ee28cbcf9313e146563f585630b3640928c9c3f307ca1d828c8c30505f135b639b87989ae735cc6b6900ea31f1fa46c5854f1a8546360188ff0a3173eac69d8fa4a3131fdc3df8fb4a30f221475551858fce363c2468f00a3071f9c29984c91f553aee75d80431fe146061f283b8a2ff1e043f5517d842245e28bdc7f10f02125c80d51798442402a8bbd17706221fba8bbc71f0fe545d601a8ff09cd71f9c2698e6aa2e71fac2c88563206145c63f585910ac6377a8b7c441083544c60469130a2db0eec4004dab8f7a36aa6a6c5911b1d35d67e08d75201e35346c7516b9cea305a8b4c0872299459e6008c12a2cb285c0c18a189e5f29942fe8a669ba33e4c502906e9c0b38146e88f2ea2c72cec8b0cb0f1649457e50b859f1431457650b81791431354e6a987f4a2b726e408a89b6a2b30e0c42d8386a2af1fa42aa859f1f99455637884cb1f85454e5f78c00a2a3020c0eb8f84a29f28f4522514d822206ca8a5c4290835452653285ff14cd3b565c18ed51709451e088836a9abf179c6af85e09b571df46d5514587e61faa8a1c253049a36228a0ca170b36286289fcbfb1cea42946028c17223d445688a87f4a27b2b2c85c8acc9aa713347e18d530bcd44761c7911ca277403c6a68fc0a273152c7ed51358bda44d289bc4970fcd44d62f98802a2672dec5c8513180ee3fd2897cb911749351e6958d271a7e351a7d1c31d0fcd436e02890da9a83350469c8fa29aeb1fc43fa8657201e35d48035115a22a44b671a8fc2a22b1fd444484cd222944ae18282ee9a873f2c6a18fcca2531db43b98802a00b40143f85127980a305a892c31d1ed9448e6fd8d8ca24330dc1f98c38a23f42b483a8e7120f238547438e02a23b0e34400511b8be2363a88cc2f310c20bba715ca4514b14016802889b0fe2123c3c08e2aa00b1fc42478781200935463fa87e709a63f0c6b88d511f55445e1c683df070d444e3f3872f222544563fa8e351b1e195c80751138fce134c24b8fa4a22312e47d4510f8ac617bc2f4510d885a3eb2885c3c31b91442630f8612a20f083c6c451058d4e1a944015103815e02c46c451018ef21dac3b350ff9b6a362a87ec77d1f7943ee6da8dd4a1f303f407d8800a1ef066c0cc90bca1eb13242998530a1e705046c44d6fa03640146b78d46a1e30cec19c8d88a1d7362477e90eaa1df1d0c1a887f6a1db041408f9002a1d7041409d9002a1d31e043ae50e79fa221647e94f1799823c5c3bb87e8a1cb04fc76187e8a1c71fa40ba803b2075438612280b1217d3e4619f8f90a1bf04441e982191e9621bc1b150dd841a402a86dc031016204f47f84e819d021fda86cc7f7085a066c78650d78fe610b40409020a1ab1fdc21481991f59434e08e9002a1a30d3c1a68d88a19f1fa41e98111219b3f844228f98a19705c40ba8d8ca193021c81050c78fde08641e98ff2a18b1fa401d81751fbd430e3f481e9020a3e62860c7f70f461cdc7d950bf8066051c7f850bd84aa095c6c450bb8cb2407a85cc21b0fdd42de3f6861b1f7142d63f684f91b8942ce14787ee9b672f7c5d98db2a1632e245ce50af96ba2de2739cb5d16e5416659b8b4ca0c32c2c5904f4196162c9a7a1cf431e81385e5358a809c2729ac5434e19a0ae2952832ca4114a941a65208a5a9bff37fc5195055a0aa283a835c9f5141d41b682a8a08a0df27d45045071a0ce30448388bfca0cf3cf48388bfe9e7b3cf4833906f17c13cf679e8beca0cf) (ReplayFast.packedGroup 6 0x288c8ae8a0320dd4bee11d92faa62718cc2728faaa62318cc2728612a61f18cc986c4e50c254c2e3c08768a5ff1fa424092fea6131fa42c885571f994c1e3948ecb9d0a0bc27afcf5f1d961f9a8f9d1f30fe94bde97b8db4a60b021c0d953038d8e1fd2980c64f230d4bfe69e91caa5fb0c1c40052fb86020bda735c7e70e5e39aa97cca6503ba299a7fbc7f31fee20947fd52f780821fba734c6790cf639a2842c6331b894226844908514ca299c52e885314a14bd633d875ea5e710ec3d1925a9c1713c42798dd4a3c336fc80b509fa13e47826dbcdb723c142866db90a09c37386c7054dc39b862892851d07f144d47868f090a29c0347845fa4e919d222e245d14e099c1244f47008b18a5e3382458a51e39c122c4a748ce9123c537c65d38df0a5df1f0c3fa514587e21fc43c19144a5db07b431587e8a5a33c14968528b9a464a2a975cd250e7e3ba485c901ea2fb0934151917ca45f1abc91750c98fe610dc86452038882480a8f4c7ed0c6e47a28e0d1c10fd9472669491c8a34707a48d151cd828a4732974c33922f94b9e1e08ed11e4543b609d90eca17f092c85f4f6388823d8a96bc24f25ad4ac602592b0a4a30d3492851ef8d463c6c35491ee9cc339843f54dab8e5a36aa873d0e70fdd37ae85c8deaa0d741f483552cd9da24b3295dc5a725754b9633d86791b154b8e3d38fb4a5c31efc7da52df86920d2c6c452dd8b563eca96dd00b1b113b7e3fb8edf1f594b660288fc4a21318c42d991089d533aa43fa52d7869245e2946d28d17e54b565d28df09f6f111c7db52d3892e3b3a968cd8b0aca169496152cf8fee19ec6ea8fbaa59b0e341b652cb8fee1abc3d385a923114b263fa86af0f7e3f0a960c6af25814b1e35787f6a58b1fa423f91faa587154c7ed50278b2a409a960cdd5245d49161b3836d248a3b447e5522f8f4e16a491752bf86860d146c452bd88f636d295dc4bd24a94ae618e82f89f1f1f9c7c7881d1d5d4ade84f90a0a56b2c1c58752b38fda18c433d92a0a56302a409e918ca55f381c6ff8eb522ba280a94dd29b0fea3df43f94f5f9ebe12643f552ad8e2e1fca955ccd319ae06da954cb8d254f478c5d08e90a54b1fb47cf8897202d4a8e30f9290a5434a746e2529f942e061450c4ce199be33940db4cdb99b633840db4d4d8b2a35327caca171432457c7ca529d8b6216bc6c5529b97060b5c5c25299932a264c07391b70fcd4a5e77f8530a507336c94152958c661f9a949c7b11f913be63f68ef925233e7c44b9016a51f134c3fa528da3c244be5bd912f1be13c7e5988f1f16654a2e782864d203d4a265998b3105361fba6d9cb3110ca2cca858d0b11b654a1e3f686311f714a1636087f4a50733840da52818fda18b430c9018a4ff1f9c3958fa4a4fb1c5c387527b86021fca93cc7ed1b8a22347dc52778bce224c2f252758726046c8ac51118b4e1344888527384921fba938d11d01ea03e4770526f9a163632936c1b319ba06e2935ca511efe49a652c8a6e9e673ccc3f5526799aa432a932c03702ea056a931c7250fe93b5e0e58ed6a4c30a94216841a9a0b0dfc6828386a4bf1fac2c88563204949763bd877f1b99496e3fb8441032e40e292cd18b1abe354292bc6bb0d7e362a92ac6bf09a23ea2929cf571eb14946155820d047245e2927c0331fe53cd621b82171e693d2607180e51e9238ba8b6c3bf22d93dbe53a8f6f14a2296273ece7d0fcd493623f8db4a4973cbc8a48d8ea49304140ad4e599cb21fb28e8ca6523a2299a923c7ef1ed6215c7e84edb8fde0f0476d4eed9dda0f043f75245822615743f45243814e02a46c44f899ef23e246c652419722305c5d28c051be248fe8f08bf2a47b1fa40a09224a477215c7fe5239897e363a91bc3e5070d48d627c84f71b153ec67d7882b1f6148ce7298fc0a46316cc917c7bf0f3148b625d864d1b1548ae76187eca447488c3f652298c661782776ceed0fdd489e0238e96a44b1fa41e4921ea16b42d43f64eeda1ce00e477652238c36405a910c5ab0f4e1e6290fc03d1f313b6e3f7823d1db548763f782191df5486e3d287989eb71fac7f7881d1eb54866082921783d206ca90ac10906c9484e32d837ea3ff0c3c8ff521183e206ca907c7ed1b8e16cc6e250b7a16e1fb2906c1f71bad42d631890b4a16f18c485b520b821a0e4c1b75209810a3ff266acddb19aa3eba903c4531c49481658d8b3d160e4182901c7f7088e1fd435e8fb4a403285c50c818b0322363277fc5331dfd47fe3f7821907823fca7f2cf9919de3f92678c1b319e206da8fec0e301ca2002687cd0f1b1947ee3f4855b0ee23f2a746c7f7084e3a327afc0591ebe1fc28fcc3c11e9547de1c8821506c543666708cdb036147d63fb91f506aa436476f51f58fee10b4817902b0332388a86cce2321b147ce32e82230fe145be214916ea3e310b48104e5989ea39628f7cd9d1b1d47b66df8fa0a30f1fcc8c3900ca3d71fb42768f9aa3d313947d04e11a2b628143f587e913e245747088a0d144144fe7c3913ea23f3e1c88f50779f0e41da833d19f2242468489e915b20cd427e8cf909e9b6744848cf8db2a0e73e1c8394f3da2b644848cf91a1227a3cf46014e91a33e3a4283ed15b20f93d0e89e8f429e7f456c89e91a11e7e2c9a705d13d1c1541768ad91a120ba2a1a704d13d1c11)) (q (ReplayFast.packedGroup 6 0x41e47434d179a2e4bf44008d1305e14e8620e842110014f861d183a927c204449d08f9b1bc6476c95787990f7e1fd2957c5b327c14e8621d87a306c93e6e7cd861d27c216ac80b4f9ba7c23e6c35787f4a77b4ef49d05391a77a4e4495753c3a7864f146ec50aba78a42aa8d8d3bd272246c289fd3c5227d447e9e2911ea0ff4ef49c893c320fe419a7c3d3c3277a4e4483f8f8722b644848cf913d234241c46f74f3da7864ef49c8907f1e7941669e190589e7f4ef49c8907f1e7d41769c893bd20b942569e190949d274f0c7495055a7224152831d3c327224ef483f90629c334e449de8e18a0b74e449de905aa0db4e44836505fa7224ef482f51e5a7224ef48f24dffa7224ef46ff4e07a722381a702d3911c093ad69de8eb4a0af4ef49c89056a1074ef48415081a77a420451d8a4e9ce34f147384e87a78a3a1a9fbd3c316a146269de8a38a1834ef451b4cbfa7862d4a7cdd3e102220e8c1d78f9b25da187c7cc83a9075a1fbc01a8cbf0b664f8265fccbf218210ec21491890fe932fe9f0811107460ebc65f83a927ee1cdc9ef8365087646243fa50c186ca0dbc860840d033606646c4837520154fde9fa836f24da3b829fac43b08523eca97bd2f71f314fce0f281731fb93e6e9f085b31f354fbe6898800a35b19cc8d653f1822210a41b753ed9d623eaa9f0c7f727c20acc1d483a307561fdc08884291cfe0dcc1b753e1a7c21fbc3fb83a907460ebc1d5811108520dbc9f6837327e239fc81792ed0c3e06649f78f98a7e31fdc1d483ad075e0eac1f283730fd639fc8178631033238dc7d091e9006a36fc8ef87e7207e3fc29f7c0351c6d40fe2b2903ea7db4ee41b99038a7d71fdc81588511f594fa63f3831d05d94f9e177883105ed4f861d183a9075e0eac1d693e123321fc288dc5ef22354f9601a80b51c9d4f8e01a9372a7c319c468f87f707520e8c3fa865925164f7e088842906c945ee397917a9ee33e5c17651ad8e2e13b48d64f37a77a4f0c9c88f3720b24f1c7b8519da78a41ec8ce53dd9d6629426d0cda110014f6e5388a3d20c94f663b8875ea43f1fbc7688771243e1fa29ebc7f70d6a43029eac1d910014f4e3f584970f0240ca709ce131c354f363f4803d27994f462dd874126754f3e3bd8760a79b1fa40838cc387a63e6265dccbb19863a9a662cce3198a49ba9e5ce2121cd4f263f783d31fd94d8e0889362a78f2c6c6d98b1ca78b317c9778c60a7872d1c9e18b470fea1acc5a453c38fe60aa45a44f6f94be3dba9e0c7e71dc2335418c8321223937b68f98d691bd93a566df84e51f463a529dfc1e103ba3632869c10721a54ef651693b9145d4eee3fb8427054a3eb29dcc5b50fd93a363fb8453054a3a329dbc36d107e0da29dac30927294ece7cb87e6a76300ec1469246a75f48fc60253ad8cde19d46c553ab861e493a879c14321e54ea638b86dc9c2f385c7a14edb8fde363401c8edaa74b08649d253a7890601043f453a5884e0db29d1c21906c54e869c88f930fd2480494c92aea73f10a40dc539b82224e6a9cec33d0852451a9cdc1e923494e6617a886305e54e5e18e80ab05e14e5618e80ab05e94e4e15982eca4f74c0c35e86af24f60bd2828c10920a1383e707939192a636fc4aa538fa3c62ca28a3c3c3228d4e3671081d7235d383e7078e05236e25fa806cdad010e4032916c7f3230e48b476e538b828a051c71b53898286050471b538781d60a647fc5385842a372c41f836ca5fb0bf497e53839b1a085c72653818fda18747cd4f1b96623c6c599537f9c3629bc54251ef966247bc5995319866e373a70ec10706c9337e8108cdf1ff5386e83f8e1a9bb341fc8448a5f1bb229cc8468a892126387474991e3212e2ca495b8b3f214a2d4c98c911e9e8741fc7a1537da0fe3872845d07f21154dee83f8dd89e6f41fc79b4f71a0fe3dc29bcc43702220d8c4378364a6ef1efc2d48fbaa6eb18dc8195373816a012c7f85371884636a29b7c7f70d7a3eea9b6c4e50c3a184a9b5c7eb092e3b3a961c73b25854da6087839306d54d9e7be8b6ea29f29cc7b78f7f229d4d9639d8f5ca6c710dc0d953619da21d148778364a04f1fac2479026a6bf285c2d08a18a6bb1fd432b86ed1d514d6e3f584970c6e35729accb310d522cca8e5c5030a02472a889d1130c7a1f9a9abc4251b514d562d190b6a06340c48128f5f07ce3f129a9c6170c42200a9a8c48f0b2a40ca91cd2390fe54d3e6cf8d8ea69b020c05e534b837206d49768dad0a354d26679836ca47348e471453478fda16cc99553018fe61bb498053458e7a41129a1c1cf039220029a0cca5193e38da7e3c7f11f8e207c6de50058fe20fbc0298fc49a8f351c802533fa28a0e8c3b2533d87de391a99dc7f726063eea83fca9325da2a42851d0a320fe4ce4506507fa0fe289299cca17143228144258a02a66f114c99ac2a5225533ee0d98cfb036947660c9834b23b14cce42681b0a663134c92c532f8cb2124c6c5532d89a6462a995c7ed0c623712994c21d20154c9e3f4861b23f5391e2208e46a64b13c42798d8aa6471fc4029831d1f894c860bb817310014c7e39b8e6d0f314c7625d8fa8a06b1fd47e0889f20214aae6c68ed7010a336e66d8ce1255640d298dc7ef06020864660531996ca305c98bcb7b180a2e4496a923ea62b27c483587e91442) (ReplayFast.packedGroup 6 0x4d569aa87eca2fb0ce48be51cda39a1faa6f3d1f31bcd489e3f380e1244d412603e9048a9870a941829118a52b02ac94a9018a453134c91454c188523eb2a5fce2f1bb54afe95f93e3848e4f8a775c0811dd552f60ce819f237d52ee319918aa97302cca15c08b28554a4e38e92929e8704f409d8d88a3cb47947a153b584760c249da94b790d64e5a9f1c13d27c552d61d0839f1b194afe15892bea96718c42d186129cdf0c2c7378deea57f38dc95f90d2a96329bc70954af854a5252a56c74f0e9a461aa2bd4571dad386e5b68b76a3931f9c69591c89bc30a946f0505da0ba386a666cccd036552ae95f8fac9e032d8c5b68b76a55738f43874ef59dea10b49554dd98fce3bfc6ec8f00a29b10a48a654a9a57e4f7aa53c6f120253f7e75a9068a5f70a9497d53c58e2e139c9e24fdd9fba20547ef4e119c22430298ad315218152967dc888f202d4fde59e93f6a94713943198eb0a79b36fc8818fa119ce4f32a50cdc71f71527e3189278a27f48fc89f549da1de0cdc96e549b89ee4b92a4ccf7f14dd525e1848274a92b0c0417a5493a37e45d29b5c7eb0c7a4daa743c99501da264a7c6cea320e639c47c68e0d1d0e387aa48c36d10760d9aa47c3d108420c340f98da8a91b18748ef9016a10b4c94842548b89da3ac2a11c99301de508a98ed31d1b15434e09d90d2a91319cca3153cda5da4f327b3c6331ecd521e7008c04a90b041c6c44de99ebe37a2a41cb310d4a2cca9dec36910e20d8aa30c96913e2518475a8d9f2779520695f8f24a8ff2c1c3f787f1163a3e0482c4d1396622ccc9ac8d12a8fb08ec3f8520593e21fa43f58a0522ba51526d9d3f71b664812a3dcb2528b1517ea3187611da2517aa3cd47901564a52a3ccdbf1b894f6e9ed8eb314dd51de6df8dc4a6d715949b54ceb99d64562661c7e9007a330aa3ac0f724e151ce0ee8fe8a8e32a249be4eb18b46187480c5183a3063bfc758541f88960c1ca0f546fa53a18cc93c546da1a2496a9f8c3371dc24fc29cfc111273d51ae318929d24f14ace33c870d256551a67828764a8cf331c937546594424302a31c761114a1d72a30c96913e21fa475a939122823cb2a2fc33727bd51767ba8a18a8b70f4c9f8545996764fdaa2bc293268551568378eb4a8a706640cd8d88a8a32d845bb4feb850e3faaa27c5b324f151360da8839036d512e75a8a46a6c34d843b054498c6e4b4aa23ceb520c93e9e2648fa6a88b41cca21cf8d1d0d51065888b24a87f2cec9fb8b609e733ce49fb543d806a40eaa1dd0671b3e492a9edca4727b550e69dc94378fda50d63189278a867367c7965425a47e3134a1254319c36291c54293db94a249ac52c93daa85f2ddc954542d950a386aa15c0791fe950a63f7803b051a3daaa13c9690fce25f48db8e18a84b301460b90752339508e07888009fa73f4c3f7542188662002a0fc1eb26ad458e8b193f69fa73f5440d8fd2a83b10a408883d3257e0d9282fd05f1e85447e1e993dea24f429491f9127223d3bce3f5863122e14d469a887eaa813012c05490bea81b4c946c584931b69434e0ce90d29c9f00cc7274ff180663fc27cdc1ef062a4d5a90ac429242934663d987af1005397e7c08b04a7fb0c346d44e99883e40ba82cd06120b14f863f783091fe53ec67d887e6a5bb1fdc3d392dca54b04546a1541ba8361fdc9528dbf27c21fa41d483a3075a0eac3f684eb09d21fd474c82b31c5a4fa473f87f107ca0dcc3f593b70aca4ff478285511fb53a661d583ad075e0ea41d18e9923021faa74cd3e10fd23a6472f93b9250d397e72f843b07560eb49528dbf28361fb427684e50fce1fd49f087e9075e3a641d483a3221a40bc68c87c307c60f6c7cd87f1281a3c9c88a94091de5397e9f087e91d32397c9dc92869cbf0eaca0d87ed07520e8c8868f9b27c21fa48a292a509d613a478287710ed23a64793940d0fea467c1f185071cbe1fc42a88ee8a8374f843f483e50fd61fb430f94198fda16cc94354178fda16ac80b54158212400aa09c79d1f6944165989105166550467908d8aa62316cc9884f219b223c82a07c5b70aca3f6aa06c7e90ee24c22952d2a527c21fa430f87eca8173a143948f6ca43b0c0490e54099d0a37ba8dcc7f50de246e2a00c5b128013e6e3fb84291f3640ba779c7e90fea1fdc3b893091e4e38d476e8dad098612fc6c787ef26ba4c0474287230e5a10ec3d687b1205e3eb421e837d055e3bcc8018cfb28113bce73b8ef2a8133e5c97e82f0a49f0c249275185940646143f55163963a1fc43f78b071f02458aa03c5652585501638b851aa80700d48ba815f1fbd40fe81f8d8aa803134498e5185a0da46129ffce35097e3b729f4c4e509da4fa29fec4eb0b5e38b49fc53fb892a36d29fcc5af0b623ba494e8f05217537be8bb871705e142ee32690baa0e33d1c8ce51a182163fa289ecce31b19461675a919727213ce658e87f116222c9479c51ad8d5646b28c1d1832309467e9809238a243193476c515b8b3616746c751d9820a47627d3cd2f1a5a3bfc7d388812305419e53293bf14cd472677f91c9091637664438fa6a78b4b94957c7290e1d4af624492bd1b15351608290029a7734ec6a29032a21b1fdc152910c9b37366c6c74de382363fa27cdc37306d9344e3518d8ea7c34f843f6502b8fee107421e902aa0f3)))) (q (q (q (ReplayFast.packedGroup 6 0x5302ab0d29d2451557e10f8d8ca36746cc6c54cdb9dae336c6c650519b123bf4828555d8c3e5562986c61f26194b863fb85b325c148de0919236aab7070c0e08ed2aab3477c80b555782fa36327fcc3171ff155560248eb6aaa73e5c17a52e38fee16ac9715551a6664842aa7d10305e95536a508faeaa97187c2729036aa93363471080490509392e0fb8e4aa57713dc95d516797f639d48b355478b4618cc7d0552f828e54baaa2cdb90b02375aaa1c1df03b6363274cc3471d3155060cc90ec9ba337446fa9464aa7f4d4ca9ec62d1f7154ee0cd904ea24b09448925539a5ca1c3aa9bd3b91f4154d618d82f0a10b4a748424cdb8106336aa99c1e7017949a65229269285937261e48dc89f370f147cd4dd1a0d651946e890c09bf318cc6fc5415828a066408f9414aa6304641c99158aa5b072ca964f71863a3dc2a97c1451b1154b60878ed2a1c30144870552b8e6e48c2a94c17b02fe3632a93c5ab0c36548aa92c6af0fe9548e80b888f1f71548630e951f89da405aa8eca6f26f94b0e2fe934f277d535e3da855329ae4b0aa8dd03d1b1952d64ca899301da52d2a8cd0ef0eb9545e70294a312fd52d694c94b528454f568f193d49fd307547f455159a521564a71551389ca531aa88c4d30bcd543e59f8cbea84f25a43f3897d284e46dca86ce171efe4792a85d1e51c323dfc70b5361a6c21d72a84d1492a0f470ca2e550586124f9aa81d1df298d540617f831905e553fe2698fc2a8f71fc458e8f8128f549fe25f8e089eeb389c7ba4fbd8e4e1f0431f8fbca2f309348bc5137a26e49faa7ecb25287d51863f3897f28c153ee9258d9920cd4ff621993fc9c1b383470f54f98aca48d2a7bcfc311363ae29efc7ed0c3a13b4a6f510f8c62168c88754db8fd2536c19e83c327bd3c663f587e7092e444c78c9324a9eb502471c54dba836536a930c19724c1508ea118994a9e73dfc7094d4b892e352aa4bc03d292d53c60559112a39334a48e44df1971a37c2797cf2f1e594ae605592b8a9df4bc459454ed971e37c2a75c1f326e1443e2b185ef221d53a644485eaa9cf3e5c95c54a7897e529aa30ca51147a280c4f889691c1e41bca3087eaa9a326547648992a3b305048ec5461a8c24194a6854e59fca3632a71c5a322361702701c7250e1d385670a8e02a9c31fb42d5861d23d5537e3f685a30c623e82a6ed1891e522cfa69dcd3b1b1d443e2f58889221d49ae935942ca5b7226c8dc54038982133480a4e79a21a21cc73c531f90e63eb2a56c23b2571534670b8f2f238653444ca89931e5a03b46cf9066a1771ce485d53f9a37e0bba6a3cd470fd551a6702906ea7ab2ca48c1cb3f231153565b68e72a52f0a947bac30127cd38fe71b8e3ea283285c50c9141240225fc7ba8d9f092e1cbc26584e50c6e4a5a73cc2a51cf1517e3da919ea99f1fac774868d299d3a6621e8e98a9b7536c39b87ed0fea1e8c91854db8fd21fb4a6d87f5228a517c1f787eb28721fbca6a87e8a8bf1fc43f3872f09ca5004a2f863309a64d74774918323a71cec2d7854d0ac23f6a9b6c5a326d94746a2c93f726b241848e88e169cd71f9c24b863d1cd5536e3f494db0fea1fb48e987f1235a1fbc8a2940127aa517c3f592730cee3ba49f1946927f236543b7876b24f238dc316863527ce373418094aca3a71fa41f787eb0fde50e4a6a54db8756536a9edca3d148a41a49ed54cd96fa2e427c6cc131f19496e19b842924b5479651e905b1c2e4f748f254358b4650d287ec7c121f9534e21e841f2071536e3f694db29a618746df85a3202d515e9a1829928ad534e43591450fd2517c93987ef29a61fb4a6d8dbf0fea5004a6686770ce23ba49fc8f0528de51a46ca947725021f9c3b7876b0c6a3e5c6e6834d201647cc754872323a61eb43dd8eb90baa17247ed87491b4d53363f494db1b7e3be48a2945f24e61fc41f787eb287253329c6d38d03aa46ba91ccd2d1a4e48e2a6dc7ed0fea21ac3f791450fd2534ca6d93d50fd6517c93986770ce24c7c3f4833707a6516c08894d506ea500c0cd819925b5536e3f487ed0fde1fc41f787eb0c6250e493c85b329a953662a992c324f2535e2e385c0a80313a4a00531f8f461efc98f53d58c62517c93c867727f13cc65328a671e624f52a6ac33728b610a41b99038a99b1fbc1e994292999534e19b911ea9a327c43f48e1723ca4524a2ed45d142d533e2b28ecea99b0444214926d27e135b63df8d6ca2b7285c8ad8a18a997122c8195179855e45e2704cd8f1c6a40529e6d3b92799500e3f4813d28054af62758d1b257939be38b8e6e9f4f3e9c3f353118c3e4c42845d08b1c114dee9bd8e08a11b422c8465095a6f64232706ce711c1938567388e14997f32fc84a54c9997e2d9a8c4ccbf16c9370e6e19188a147428c8c4537d95164df2860ca232181460e8c187e6a063377c8185245a9224912842d0850fd951aea3587eca917522c3f653e99b7e4fa2778d2ed1de13ac675887ec9ecf3d9c3f654c79d621fb285dc6ad21754ec69d887ee9d2b13b474a53d1a7a21fda9d5d3ab0fdd4fce9f987e8a2f745ec3f85375a6ea1faa989d3130fcd4a2e68f928aa5d7348c9754f35995e32ac79a54c5866a04fc1e19180a947528c3f650d3868a434aa47c44b291d507e1eb941ea80f1694a034e4f8152393a99fced1267d) (ReplayFast.packedGroup 6 0x392c3f5516583364592acec61f2b39549ea9387ecaa3f547c3f64e999d321fda6fccdf90fcd552eaa587ecaa4354843f65415869e50526e4c23d1b9153ae18994ea9cf339e43fb54a7a94e1fca9b6c63326d950d6a1a87eca9a7534c3fb52399a5e48e2747c7f71d1e40b291dc7f71f7e228c7d950438472410aa74d4e90bd1567e6e3959ea5234a443f650db84a6436a949c62925254b0e2ff92c2aa47548c3f65049832a412292dd25b0fed45e61a69178a8031ac4a005123a2462e0a670cce1010a48eab05c453048a4a5ab04ccab194e4802b03ccb1195a48029d1c43b0f4e3d543f9886f274544fe5f4913eac0b0444b0255ff8fde00ecaff560587a63d2a866d0cd0fd133061e08cc0ac07187c9845475a8ea1fcaacdd59b0fed58066b98d8eabff0a3487355fd9b3a3e72a2ac7ad0f62200a8c2d18528a957ee3f982191d7957e63fb945322194e063f685ab2701526618e9498abef0e244218384abeb42f499b52f7867a442a8e6c30305f64c82a48c21729214d8e0e5903ca667044421b933326c54986229844124c1448e5c2929b224557b6228831b05ed3c263f3849109e63c22712c7f304324322721c0c7017951d61069020abe71fc412895f2a4e349c4a3a80f31dc13cce3f4862723f5513ea2787ecabe70fa49914ea58fde1fb42d98ea50fd248ac8ed8dbf2be61af435787f311464c0c60f8301240e3efc21d821920413a963578ea51e66390c3f74f358fce0c740298cd49c871fcc10c93789e671cdc60f87ed0b6649e431987e72be61af435787f311464c0c3f78301048a4f9c2298fbf087608648104ea58786307aaf9c6c50d86307caf986bd0d5e1fcc9818ea51e660f0c7214ea58fda16cc93c86330fce307c3f4922b2aba36fc6ca88250102021485e8ea51e6a0ed471287ee9e6702143f94e438102307c3f583e5027e1fb42d992791b8e18cc3f38e432b7a3cccaf68d95239a494c0828d8b2aba477c7af87f10cee3be497b55ed983e42f43f7830127c63dd41098d8907623bda752cdbf183e0e9c71287ee9e6b1fa430f8c1f0fd60f9479a87710aa23a9469a8fcb1b721fbc2418f5b060256c47bc95ec9e6b307c79a833526d24c6c6c64da9889a36a2af9c7ed0b66527aaf8c7f3060a01fc81051398ac244e2af7c173030234d2af6cd8d2196060c69a52098fe610c41699208abd73d7c7e255d58fe610b41529020aa27544c3f65553863a554aa7ecb0f29fa5752af4cf9f112a3712af3d5452bcb21147f355e39b7e13b417a55e1860a4e52aedd5db0fed3f5e3f883ef00a63f5c80253d98e6e4f626e8cdd12629577e66f94671ff53c9e3f4861f1e4d57763fb86bd2bb74b8445391baa087088482155d9843e4cf2aebce21271a0214a2655d596fa427495b90a5215a383483c9075182e301491f92d51c362e4aae9c43b085a3efaae8cdc70fda16cc93c545594061fac3f489ef1f265152730c3db07c247f2ae0d5c1036233d46768e60ab9f1bd437c88029e5f542c7978e16ab2338bc7a49590ab9b1fc41f182211f89564eac98d8cab97082c9944e4d9b1a085472655c98fea1c9475455c7a38648026d8c20f1b6157160f381d9036d570e5c792a6a43716ac90d55c199d233bc730545783960734a2b8295053a3632adfcd8d1c42087c7e355b3810a56cca26530583d24c12adec7eb2196363408c8f5aab77048c0fb81c6ab73337c77d532ba6561faaadbc1e50371336e0f48ed719b6042c7694ee582223b92acad5950fed3ffe082938d03713f5e42e8fd6a4771fcc91d8ffeab671fcc672923b2b65374683e87eb140a28346e855b5948a297c8a755b399ca33747ff55b18b3205f43f555af9b7e0bb2ad6c219058d52663f38d891f2e013466a4de39dc2363476b8de2a81b3ba4a065345a68a557282bce0f20fa2834a328a4720ae526475a519da0ea4672ad5c4531e2556a618292b8ab4f1dc43af55a58fee10a419b8faca9e7416ca794fdd9fba1fa2828c07d242d4dce6c490bd26e5451e19a8ee1228d3e467c89050aaaf168c6e251659936388c0408ff4a9ff1fd439494fea403285c50c92010fd23e4c3f591652aad568e37987f4ab4306fc0de8faeab3f394c2908faeab3b1fa497681111f31566e2d98fbaa3ff47fc3f74e13854a4cea9eec7e71dc2447402281f501d2376a82ec2511d294f6e9dc92869d6b383c83e8a0d28ca41bc75a93db147a416c82e93dd1c2556666538ca919563d4281bcdbf206d565e87983c9077144b63fa8d5f225956261289588ab2b110472855939dc2564610f8388ab1f043c1c98366ab13562430f9290ab1b54b466d53fd877e11340f793fca42f044490b5589ab121fdc2d991db1e261efc3fa558ba2ee4f9aac4c33d07d2114cac484530c3e4e2c9f49290ab130ee41e087eeab0f114c892558582123b4a957c6ab255d4d269a48364ab073624a299243285556062aa94e2a9431f9c02994a11bb555fe75b8d031f8955f610f838aaaf70d74769551f8c3e547aabcc4ed21c955166e39544aaef38dc7b855758e52462a986c6330b664c32ab9ce93212d4a4e3ba9292aae30a2c7b04f9b88923e6a9c6c287051a4e32ab7c1fb1b81354610f82870509462e8c58d50aadb440c177556ba2be4d7c6c755698c36156c7e6538daa864e32ab3c4c129c555963168dccaaa34bb4aa85563a8a6)) (q (ReplayFast.packedGroup 6 0x3e3e0838fdc99f333e47694f11a5063c447c74f3d9e7a41fc60a4e9f808a3a7aa6dc7e929b6565ab49d0cf0fd557960cb914aa9771f9c99294baa41b1fac1f78123241a07dc02995e4a9cb1fa410983c929c9406e7c5803d1f9534fe69f901aa02b13042f886f120295a463f684e5236936ce8ae87eaa8f751ec6d99458a55b4c0c3fb55958fee10a419b81972b294a163399285054a4ab43874ff58e7e3c8a830c42d08a60d1c20d53f7a8b24fdc9e39060a5730c2495c4dc1864a0fac6e05649ac921fca6c0d60926be50ea712c7f3061e38926c1c7f32c92514a906c7eb00a60fbc906533d84424cf2950c7ed1d7e56243f54d1b9a46346c69087ed246a4a82a0ecca3283936160cd9453283b083ca0e4d879b0e36146c18d810b264d4c8145233816648cc7fa568f89a6404275ec7f301023af2b46cec10fe95a2e16782c9264136a621a81eb060636a2b44c7ed253a3d9ab43c24508a60ee2adec13f196232b465483e52b7935161aa8d44a5471fb427692a2a04f1fb42dd8f68a6a34d444499026a3df26544c992990a7247bab42cb830dfa2e12b41d14507ca518a971c7f70d5e4b8a6ebd5e51bad5a060408d889cbf2c743f8908f2126397c8f1567f842a3632b24c30f2c913c8639f8f20acfb038401b80bc9e4337543a08f20acf7125c31e9204a863125ca1855118f7e5442744c30904764e5aa09c7b92825340e39b8f22a00b1fc418e9004a69b037c9a655f38fe257cc128831d00a6340c74456798fde00f41e48309048a3de2b3bc7eb14063e4cb345675ab6a51c2b39c26704ca0d92a02c4ed280955961af836127c15126a2487eaa9d353a431a9564ace30f6c1f08800a30b4614832505f94a2417aafed5fd22455916b228b82abef087c1c895f6a1af1fcc15690d6aa830d3caa0547382e2042ca39566f860a55b2848c429066e40ba847d08f21224f1c59455618aca5582837ce0f20dd43d63f887eb092e18f487a8d6ea40b134ca18c72f0a61545630e84c30f6a5452a81c44b089e2002a03c631280e540a7d8c053063a3ec2758c4ed1d6159b63f6966d1c2250c49028e0512fe18cc9dc9278acdb18c49dc9278aca74bbcb294e81854a3a02906c7eb02464832b35d0bd1ed949f6355927ca4cf05749335669941a5192b33d1bf061255b2b32ca7b28e150c60cb8a7b2861402e121900aacc71fbc12593aaa26b18d489a5661995e32c465584272921597e3f38f491f1d330666087ee9d571fcc3558eaaacbb1fb43199018acb71c9432c8fc0ac7f08f4b1f50098b2a4022b2cca5d14e5595e3a9875510055956743943aab4f3c14ad34d9ba6be366ab23d0e32875590e50287eb0fd227c4b214fbf8b663efa839c7710ec94276024817502dd3d1658e92f11652423c7a28e9323122dec84e92b7214a2e4496a923f180a305c83a8ea31c2a510c8398c1318022fbc9538b8d2c8e2dda6d0cb83170a0b346d095cea00b1fc41109004aca736e40e29228a00f1c4c4014d3f9a7e401aabac7e70c66134caba56518a22143476e4d5f8c66134c6af564f8fd6047c1f78dd69c7f38fc3fb5603ac061fa2b26cb83059a2e12aaac7f11c420fbcaaa91aaac97388410f8dbcabdf57bc9908801030a34d2b24c7f3010e10b4a3a4fc98ede189438c879f1f91591e5879646ac4358843fb5647a8f62d82b22d5cf1709590e8ae8eb4ac831fa40888cc2a5a74b4c3f5563f87824662b1ed2992c77457ca199200a3030f048c056398876109c91d56378fde0c3c01e90c6a6270f041f483b8a8370f04a0d83b89f334bbc3df902ea74f11fc9d38f98a51f1f9c742928f2625358e1a396229e933d241cc839d23f934ee14b87eea6b74d6c69d51378fce18dc27a91369ac335846b185c0aaf355e43f65635822a373a761cec30fd958ce59291d1a8b247445995631aa2e4812b17c7ed09ea46d2772c20f1dc9392e3f581470096392ab16c109194a514c214926cac571f9c3978df8a54318c49505629866e44741b55403a23638d4a018d8e9f571f9c26987290c6613d47d54d9ba2be366c9005535847654d2b10c7372c41589e3fa8657206953dea7b87f4ac4b3e746cc9122aab355643f655c98fea38d432b86ab2b91588e1e496229d1f4bbc3df8e8eac4708f48cc56218f4a48eab0fc07b01163fd2b0ec2452b2d4ac612b92b0ac370f247199390a7330c6417d9398ac3305c4086815aa4eb110419b9274a35746ac6c65617ab1237243f45615ac0e3ca2b09d3b92c254746a2c91d10d462cc2a6ad2a729aa2e3ab09c40b1f753c3622982512b514b6e3fa84cd0de21efc35792db259142ee33890baa63f1fdc98f8f0ca9230cdc6c68ee1292158466dc81230bc1369e7628da6a767327c64e8f5f092e4ecc8ba560fab121fa2ad4c2a52b5158369d387eea2d307a48b4502d8fee473c96e5391827e46028c2ce0f230946c68d893910fd149fe9b488592b1d5306a6087f69a5b34bc6938d2d24fd36ee2148dbb0fed370e6e18a172146479c4f889ef1092286282bc7f70fe60a9436454d78b4a535aaabc6332aad53cea798eb4a78b1aac9e2530f8b664c3a8b7c19722dd5266a4c87e6a4c30d1c9304dff9bfe415a9b9d52f26e5527ea4f87ecaac7558c3fb555daaba1fb2a81d5030fd954566989514a99f1a2ca674d6d8d7a35b294acdbf25294af668f92bc9c97) (ReplayFast.packedGroup 6 0xf8c3ae56d19dc25b42a2bca030fd659d48369456adeb5a7c3cc54ad854a0c04a565241a14a2dec920919c9d673acc9bf56f3947a5b32b78c43f087a2002b77d47b0fdd5bb65b190aeadd73df45b78b76a7074da49c151f1810e47c2b74c17500923f8a80fd6ad147a56d276cd18324d6380e5879630a7b71fdca298e78a9b74ee473c5265827e4992685d0bd2989506e3f787f1283608643f9969f0fea19649754cc18cb24baaa0dd41b0fe6109c15283011ff6337c1e08245068e3f546608d0b1dc23634087836ea8371fb4122834708a6506cb4f8d970b66536c2d987f1068e4f6cb4f824508a6365c65082b122964bbc3fa86591c0641243f393e71f2e3d4c7428ea9246636b476c92ef1aca1b343cc4ed99db21e1c338901ea9b7536ca97861f250e1faa9edc2451b2e066c229941b0fda5a7ca6d952f0c3e4f6c3f54e038cde1c5c2768e02adcf41bca238e1716361fc482c91ef1e6d5a5e3f787f3084e0c04b4b4ed9a2ee0c0476c56e596223d02b71c24b028e4602719ce3323015b7e12283092dbd5b861c0887307095b7e229956cadbb1f9c39484f52db718cc9964d5187de014c18e8d50adb332bc65887f104760c74aaa53299b12389c9944ead9d5a1fb293bc5e724ee579c2f25505848a5412871c7e9027e0f2487156d787925a1a689cd130fde3e043f84f1b9e361fba6acd50f1c8e32fa872c4e521ca1fac31b8dc4a39b1fcc99091cd05963ff2b3bce0f2cee27c2b67c3092d9d4eae10c824727553e966c490f102123d2a790d469288d59d65019674a313460c8c48e47a78e2c92913c7e7063a489a74ec7e7011e014c71780a71d393d863f782871ec13dae3f791af1ed5515ea25919720d5348e0228dd69a43348469185bd2ab93bb677694570fdd40163f88ca51946450c8025421885e5082b68c335276d5b4e0d48fd8a6734ee46e38dc49c1f383ca3290c1267241ba874ce85208221ac17850498fea134cb61504f9d9a3932a5ec2450fda090488182471c6e46fc11d87f1297a49cc82790490fea394c3f3872f21d21fb4b6987e9237e1fd411d87f1048e38dc82487e70e5e52f41209103209e394c6c996d1066e496c723824504761fc493991451e421d72723ce4723e6187c81a878b294943a63f5878121d218dc24b917b25a63e9432c8d5926495b4e8df823b0fe2091c71b90490fce52f41209103209e394c03e87ed061200f40f486332da5375e6eb87eaadab091c71b916ead175a2c86556d38fce02f4272853727d942de2d190b6ada31fcc10c84272be15b3e01c90e6ad9b3f7c9bf942d2d973accb5f56c98fce25f48db906cad8f51946fa8e04ad8b511c6fa90649d5b187c7565569aad21fa2830c441032e4182b61c7f50e5e40d2b60d06f288d5afe5289446ad7b18c42f04feb842a3faab5dc36b10b20d9ab5cc5b31b89343e9d293491a1d3816702946521824ce4a344ce193de51a2b3ad6b5141a4304b3b89f128d136ce835944b13e23e4c6d989eea107420cb3a56b7a0d253cc84496ad2d6d57a63f98dc51f3e57a49dc92ed19c14156b5a9054a3132d048c454c99682532265fcb41197d423e59f94c8a5e34bc48475355a5e22caa8f1d1e3211d58c68f18b2aa6fb29c49be542d94e250b26e1cdc314915aae6e18a4aa103370c84050a3a1462922a79d0a3149541a68519080a36346c48345065a3624192835d1b1148d383e707906aa0fb383c83e4e059c0a41aaabad5750fe946ae8d587f0ad1f3a14b475407a80e1fb2933c16124cd460619a9180a767091c9d94dff9bfe53ca911d2230fd933f631786170c2533fe67f8cfd06ee0db29a8d3510fd5504ea0987f6a57308ec95c4d4582823512b2dc6bb2cb53ec67d887e69d633ac43f65091a1221fda947c31d251d572669895c8a2df0cdc8b752bd9a3a4af2825c13b2095505ea0b87ec9dd702cc77553eda7da1f9a80ac4cd202956f6ade87eaa83b327ca0e5613a1de584ab16cc9d2c59453e39492570e1d37463fa86ed0caa3aa29bdcb072d5d53d6122845329e9488e2759222aa2f13944bf508794f628146e18a51210e545c9bd8dd1229d38465028dc31c225aac53d937b28e258c49aa51118d8a4442b3ad0892ce95adea38937aaceb59d49bd514fa29e51c2823c677208d5ad6702907cad671fcc7138e24ad633c147ae53559496291c7b753158e6e3d72823c493208d5abe53d90952d5e4204b559089149228f498a87ed0c66544a98ac97f1c0a4c549aa8dd0ad5f1fb48518dc323ce41f450289f11c0a25fc31b84e50c3e3e7ab56ca511efe59627b0c2151ec15aae8408a4b211158661e996189cc7398c8dd514f949629748a756a99c5e02f2b53c2f11ba7374c3fa56a58fda5a8e3199512a10f2944840908721123dfc51e8a48ad431fcc1528e24ad3f1abc3fa569da28a0f94767504b823e412aa86cdbf2455416e82d950ca27f2fa484c92b7225e44fa73dce7b0fe9505e30d94169dd70a9c775516599424592af3c7eb1b8e36e4af3569b8c62513aa57c23b295d5a661e190f307714c4e11e952f2625361e3178d869aeb3a14384960f86120914178510ba216583a69fcd3f1ae94866043842d24315a5e3f787f304320a94adc52198332486290ac34524295a5617a840705e13bde1078ef6a0ff091471c50519946326ca2990509ee74a647438f731e59))) (q (q (ReplayFast.packedGroup 6 0x1a0c34c93d4a5ff565480f57018d465c027d1cb0f2b2a49aaa57c31d295d5296a25963d142e2864b048969030214249e09244a05b18cc3f387ef0b0a371c7af87f104760c7480283ef205a52943f787f1047656bc30e87e91f464bfaa52c7f10c661f9c18e87ef047616146e38f5f294a40141f7902d9bae047c08c8f971e6a5552a52cbe9163a1fbc3f88f81160e1614502908120065ad450696c72d564224ad78a7b212a424c319823b2302307c5b687f51b8e18743f489ef294a4a8ca3491e106020c245cc8f350fe62d5c4b48f7d205a3a4cb1d8c4d212e3dbc95b9471271e460c5bd8b9125aa48fc8558bef254e2e345bb8b6122c654ac93551b38fd246cc2748ec2a6371fbc18082192af23fec98d926f1fa554ae19b861d0fe249d4aec91e12a461f9c79a8f509f470c04a52c86b1d8652947d195e2a04758f47128968ab5f1fbc3fa85851b8e18747af95af2a4218cc3f390230fe6130c97f952b2176535c8ef9016a5ff1fcc26187f50c3a1fa43b8855b29ae4bfc8fd92c51a6a38b4a2f552b8fe20fbc11d900527c6375c08f9576a0471fbca9086330fce4a5c123824127b64604ad795210fde18cc3f3929704761fc481192730fea161430e8f5f0f4a54ac36196832bce414caac50238c3a46cc27492909adb1e946b6556f887e0c84ab751b38fd21dc42ad8f5d26ca1ce48d955798432109c66f55af866e1fbcad787f32af20a9418090210c661f9c94b8247048249cc81195f92c6b476cb7d81af1b9d408e30e9290a9cf0c0411d94e6aaf3187427690169a731fcc187807f204134f669e8d392af2408c76896349eff2e0c16a8b84a0e3457c79655afab5e41c43198f7f0fce1fc43f7813b027a548411d90052aed3dfe19b8585140a400c4f794690fd218cc3f38f7f0fde41c43f88f81163a1fd47be8be92302307c5838b6d2d6a2834b6396ab21022fec73a940525462e6474482a512d22d5c53d902d189a4f0aa02d0710fe21fa431987e70fea50043f79405208634cc96092a3047643547b85071866e56bc838813d0fde04ec71b942321c941c619b8585140a400c4f794690fd218cc3f387f50c6a18b48d69181183e2c1c84096b5141a5b1cb5590890c3a41c415982a516ae29ec84a902d189a1fa45cc87f51efa2c1c5b68de52d5a51c48f18e932e0644fc58d93c723061a4c34b96311d522c3c7ca8f56a0e31614502900313de51a43f49181160e4204b5a8a0d2d8e5aac844916f2d5a42348384f57a89649aa816d40124464b026f2c7e90fea17342ed85dd29ee1bbc37591292af238d42aa8de524b558eea25963b20d5562e5879706a80b1f9c261861d04764ae49f494052b16146a872cd85298156bead786330fce1fbc9f190e52a8238da872d5af0c661f9c3f793e328463614ad254238fea187491787410e7e5562ad7c3372b5e1fd48d6942305620abc1598585140a420480196b5141a5b1cb559089160e18743f4862d0c6a4394b56908d280227bca349181183e2db481692c1081a36447ab502da05a18cc3f38f7d163629ecb8153c3a78658f6a25963d20d556bead787ef0fe218cc3f38dc71eb2494c08c823b063a401415894992aa956be3f886330fce1fbc30e95212b5d40b63fa868d0d321a4c34b97050ec23aa43b98dcca8471614502908120065ad450696c72d564224583861d0fd218b431a90e52d5a42344f79469230241c28e8d0431ee15c0e5838c4d17321fbc69d8b5727764a5c120824728a541c63fa91ad2802130c3f7861d20e21fd43d386af25821efc244950d1ea63a14b8150718fea46b47be8c1f16da18743f786330fce56bc5cc8b0720e22d5c9dd92970482091ca295071989a2c6c53d8d3aab5f08ec18e95ae9a7751c48f1938f1d2644fc8c49183161e2cc4599926b1a761a8c6cd944aae0744549ae9580a1cb1fa43fa8dc71ebe176c2ee916f056653dc37786eb225255e471a91571d4d5b56b6a8e38a303114c8c055799a7a34e478151818fde1fd480185850c3a460409f83b7076655e48728f650fd229ec9118b990fce36fc274938b2c1654149f38f5327d21fcc4b4830706421fc426197030ab61dc485d94d723655c0e3fa87f31efa4fa458d87f116ae13a45b68a0517d24b046268b0721025ad450696c72d56422484a89ef28d21f9c5fd8e75205645bc52896ad28e2478c9c78e932e06425c5bd92b71722429496a923f180a305c838916717de4a9c5c68b7716c247445928b0f24d6512c8358a1714320614a1151818fde09148c0568b8fe608642138ffb19be5a2a6b0d44b1fbd517e3f9945f09861ed42888d612602500a8e7cf4127ed517e3f9945f09861ed46b0545fa8be1fca801c97f0a4625f27abd0f11b123d5c08490029c8b1e9c30e84eb09d2476cb7a92e70b96175c6f28e45022a55748e78ee9205a52749fa845306ca1d7434792eaab5f56bc80b5707a6aa4622b82c7790eda1d828e8cb070fde25fc4f787e928b247445988b3323de386414b86a31b355c0e58387ef12fe38148c49183161e47bc835926aae033464a7152858d1a4f565998b1b27a938761a28e1c9ff71fcc10c84271ff540863f98219084e4082a36d46d0fed346631a862d1a313a7e6558ca90fce38bc0558e9ea4c7498c94256ffa1de0ecc3ae56fda1de0e947688f22adf70f04768875eadf310dcad656f7a28a) (ReplayFast.packedGroup 6 0x1fba80dd3e7266a0aa4aed51898fde09143fa95dd07ca46243f487710c36156c80d91ff0fe5559e69795669b8310fc0fd8dc09eb336e47ac52f78fea4bdcb10530f8c3a4c3a888d1db222237526d5c6351b55525611d94949997123429a9204a4171fdc3f4920b04821fcc3f483d304320c043fb82a50fd2109c19b93bb204255e466591bf1e86041c862836ea63738f4a9c520b854a0f4c2138219066e482c98d534f8c3a130ca6bd0bb202e49e4a6b91deac1b0fbc3f38053286a1fd4b06823b063a1fcc26187b528024d3c6df84eb1cde3c147ec85531fb6579c93c4fd9a3be38b48905057a8b247bc832546d8fee3bac216946cac1b1f9c18082a50c3a08ec18e95e3202d4d3e30e9290acc71fbc10c9662a6bf51ec5b0515fa2be4d7c9a74fa3961e391e8478e4729915a5e4ca853b132553f63c094629e43385c4be8f20a743074c9d0563584824f82920c4292be23932722d1ef1c315aaeb5593daa7c300f41e9820f27c15a368ed95cf8e823754774924ca023042c866547b96222c94a3d5485885249faaf8c42926d154f630a953c9fbb1fcc3f483d327c608641208fdd2be25212862d0c51dc1408e53385fd14c934a66588caf1e35349e6938d291a2534c66978d311a2558c66538ca91e3552966e391c09e772c1cac556218fee16acb10534fa69e48026c1c7f30332388c6c154eb87ae53aa893d2d5189a449ab0dc3472c355b6eb6d87e69e8b49ac7a24de98fde00f418782192c6e21749e44ec987ca46261a396d6ae03168c94a4d379a6e184ab6bc13f2dad56066948d312b014d6619b938b2b3f0f941e096869d2b08ec74a53d5a7c638da942ce3722dd3b667ef8eb29a7b4fdc5b056c7941a5b1ab67c7ef04760a34b6751b3a3de516297bc25108a64bda816c5a320594826042920923995a2eb4587f2a30313ac2748f04ad170c04b4555afa6e61f9a667c7e7063a450c0598ccead57329465191bf1ee94dbea2c94c8999f333c7d753d19b7e405a816c7f50c3a40b43fb93d10fe61e9c91d91db202d4f463fa902d27a21fdc3df87ef0602588410c861d2522476c91d92e71c2639040d793a2a7a340b43f787f50c3a4b2c3f993d1205a1fd43fb87bf0c3a4dbc3a0873f2ab14f4618087f10c661f9c18e823b0fee1efc8f0927b05ea3eec9e8873f2ab13556a989592a05b1fd48168d552d561fcc2c295af230240b46aa91b30fea5aac3198dc70c3a3d7c69e56ab8c3a130c85d9003a9ae523269ec7ef07a60cdc10c842724160c04227844b10d65a2c810931b1d4e0bac17082411e863324aa64d558fea56bc6aa8d3d0fe650047be8b570b0a54845cc915d1cea2fa45fd8b07140a420480196b5141a5b1cb55908914f6425443586330fce460460f8b6d0c3a4a4427592c1189a4bfca3891e31d26425c95b90a5233a305c602923f25aa2e445bd8ed923022c1c81695af1aaa34f45ab8a7b2006161450296b5141a5b1cb55886b0fe61fd4a00861d252213ac96092ff28e22db47be952117322fa45fd8e75189a307c8409089212a478c7499097256e42948ce8c17180a48fc96a8b9116f64a149ea876123c2130c31a86330fde5c142b985750ee6567c58d938f23062cc4599948326b25c0276cc9f128d2512c76c8b1b271e4624587959524d53b6658387ef1f02483476c559f8fce1fd47af86930d2e08ec18e93b52b3e528473790350a321eec7644d3d8fde0cdcb024d559cea2fa45fd8b070b0a281484090032d6a2834b6396ab211256bc53d909510d640b431a862d0c66460460f87ef16da1fd430e87e913de3b0c91192a323c213a45cc8d552b5e1fa49518b991d8618748f08585140a400c4f79469244639d419b8be917f62c1c84096b5141a5b1cb55908914f64254225886b205a18cc3f39181183e1fbc5b687f51b8e3d7c10c84271a7a37a42508f3b294a3dbca3896312b5e29ec2c28a0520065ad450696c72d563d7c30e8dc70c66112c19b87e913de3b0ca3491e10fde086421394a51ede51c469e830117f62c1c8409089212a21ac81686350c5a46043fa91450ef21a54341868f0d322ccc58d9093271e543c81185db0bba048c81a90111fce3fecae7968d0ee6455a811c69916361a0c599830125462e647618e75066e2fa453d886b183e2db43fa926b20462c3c7be8e45164a425c6269459256e532492050238d322c6c3418b330d122fa460f900316b2408481191832c6a49ac62694fcac63478ca578b1b271e58c42618f7d1c8a3134b4b8c4d1cea2fa433e8b332a1e425c95b90a5233a305c602923f25aa2e445bd908f28b23e8c5925697a6c25c1408a959524d62c3c6ac8b25212e4adc852919d182e301491f92d517222deca64945916622ccca419700ac63109c3f78219060221ac81096310fde0c0443590211ff618743f48d3d1d8613a495192730d0a19c43438ee92bc65a5c2a783191da24b9c1e58fcb23b6583482b90e71d525a3416a8d9d22ae540c66281ad03563f62b18c1af26c135563f98b5709863df47228c4d25fe51c48f18e93212e4adc852919d182e301491f92d517222dec9ea92850eba1d84b8287731b9a35548018585140a5ad450696c72d564bfca3894690fce371c7c093b51e6a460c4b496312c763e8a6aacb1b271e460c5988b3329064d64340867f0d4634647548d5529c54a1633e9284a7ab)) (q (ReplayFast.packedGroup 6 0x44bc8884f35a266528695b92d5222147ae3f3937b23d652840558f351b8e3ac2888cbe917f639d488854a1aa264dec3fa91ad0fe156b621395aca3d71fd4a8992cb23d61f9c9bd87f52a261aaca4e94a103ee048c2208fb107de4cf493a95d92b263a747a1909c9f634deca8987f5235a1fc2a50c7f52a261f9c8f5937b0d5652742d194a10fe202ac7d88dc729153ec63f383ef2ade0c74029948f1f62376c72980e101c60394ac892ef087a5bc493b9321079a17d46d2951aa9431fd4a8991ad26f5413e1e9904eac23371c7dc51eba3d64dec3fa95130d565274b0892752bb23634913c7e70156489ab08d61126f61fa430d87e723d6014c2d187f527a2544c355949d063a5284aa680e11ca6355497787ef1fae47cc81a8709252158463f487e723d60c749bd86732e0a1fd4392861b0b464f441f795130d5652743f38053294255340708e531aaa3b849778fc11f8647cc34886eb070a1d846dc96110ee644d4a7451ebaa264dec3fa91ad0fe1544e9bd951309ea555aa89d5130b564dec30e91eaaa271fdca8987e90fe646243f790c7241545ae8778337237539c684c94cd214239c2853d0ad214d387e70f916b20ea4a9c7518e0c9beb37d4b3456d5a54e383295fd2a71c29434e5b69425a1362ddc95b908128494956a4d925525c94e565bb8d27287d41567028df520a9509685292d52849544e951937aa24f425c89992b7224d488ea218c1724463852888d23f2849488e83a92a69d473a8c73a923ea6f32c1c8f14e71a14a4b5485693af214f383460b907520f13a465c68e90a18328348604e019c02429a91fd23f214d387e91f8c06a1032df45c9509b96f6426a844cb7b172541a68349088a15b312c8565079989641e2a21cc4d215941ee626907aa54f313483c4fa99b5a3ea27c3cf871b86479c506906f218229147b79471271e460c5bd8b9125aa48fc6028a5926fe2c3c592945916c22ddc5c692a717de300460c8f4728864204844908d23c63a4c84b92b721523a8c70f8e7118ed57a6af487eca1cb43943fb54939936524a931c4ed24c5398e73187f6a037406c3f5553d8b4654f2740ce810fed55e6abc87f2ac7b3814b1e4d6d8b5235b2ab7c44f2add47c68f887f29a4334843f64d5184763542b1fc3352c7d4e8e3d293a2a49b13ac92650b7a16e1fb2b4dd69b0fd946c683591b09b530f1c6d44d4583323512b2dd65b0fe94af633b92bca0d7383c83550c9a37e4ca29bdc7f526f64b2c3f991890fde086486483d326f1432696587f30fde08643fb87e90fe60c143df85ab2192488c8888e12a54b366472691d51da24a929bdd37b0c66544a665c63309ca332a9bdd1890fce02ac3f7830926f64e54869803d07a64f8c95f96d5297a3de422793e105ea067c047913106323a7c6c68117066e1104add8ecd222e4e829cad39526f6496c3f787e90fce4ed491787f09c3b476c973537b8fde1f9c9bd93e323120f4c01e830901560cdc0f481112a825074af8934d1b963624777c07d1ddd431e227886b066e1fbc1e9803d291e0c243f380ab084e08648638e1d274a3fb4170807f2cbe56b40458d1527b94dee9ca87e70fde4ed43f887e9245e3134261897f2d6a27bc70294f32d5a186c2d18b1b26f62c1c3fa8f7d173246245f48bfb066e39d4214956708a6112c435844f202e3ee460f8a7b09fe1424a38901523c64e3cb06861b16622ccca418d130d4e3464ac0560daa1e58344bf96b51c0a53ccb568a7b28e24e3c9bd91e32a1e462473a830917322fa410c8087248a56b45b690e9212e4bdc95b926b214a2c3c8ce8b25182e51646028e47251958365ab918321324adc852919d182e301491f92d517222db45bd5567a3120cdc214927f189a5ad470294f32d5a4ed458d87f126f62e643fa95672c1a2db460f8b5714f651c469d91e3271e51a47498a05227e443ca6e50e98722285c50c920103020b2c88e522f8fea500430d85a3245e4b04b46902d1a6d58360559335269f091cb5556d581564f8cb6a5567a6b25412a62d4c504aa5504ab352f7a5ee512a6aac3ef1aa94bdea34943514094e56b5087ee9c3b1fbc10c84272c6e0f4c70e5625a0465892a32cfdb23bd387670e91bea7c31fbc86993e11b11415682a9464a96f52dc9ca5189a3124bdc3fa96210b46528c9a787f12c1a1fbaac8cf4907de564408c9158ad473a4c84c5189a312168ca9051898b46462439d873929194cf61a6933ca3134624b5187e6a31346243fa96210fe602aca5787eea3131fd48c4962125ee43a4225844f0fe23d743f787f3054a58dc1e98d392d1609048df8f431f1d43a6874930f0fea588487487ef0fe60c14152970105e644ac97b94eb06423f72987c7e7261e1fbc90587f29fbb09043f982a5084e34e4b458f431fb95c0630e9700a1d346247ae87f0a03704ec08f8f5aa5ef1fa4993861b0a124a42ab3ce372ac546263fa918908a658828c4d1892ace562497b87e8aacf1fd48c492e32ace3b243f755678fea4624971956720354b8e3fb87bf25c5559eab38ec90fdd559e3f887e90ab6186c1f280ab23121ed43fa87ef061209143b895691a86559c874861b0ab61ed4ab395c92a2a363a874d50521d253d4359938b023e4d746c78d4d22ae3d6a8c4d18929461f9a80dc7e70c66168c3f4861b1f7146263fa87f3060a02ac8c4901b048a) (ReplayFast.packedGroup 6 0x29647be907d214656d48348b07211a351c3f78f810fd629eca3891e31d26449c8c1958b271e54249bf942d163a187c779914925961e049a88d8f2caa195c4bf90492892173c8f4502fa84e3a0e74187f6ab23437c5825427ad361faa965ca0325961faa95dc96925755b264b496c8a1bf10dc86f5509947a59dc5228a030fd61fa44f8906f2a11466ea878d591f02466a797ca3d12d241bca238f2e9a8f351c3f653ffa7fe363a6a3c7ef1a8e509c3fb95910fe21fac3fa9401205e1fa49b5845329fa4d94774536b92d241f451e90a32cee56d483487eb205e1fa47c98a0313de41bc5228fdf2d96422c9bc87f11de6351c79387f51cd65644a0086311efa509c3fb91ad26d64d3c4bf8b5716da3a4c84b9631068e37f45289447160e465c689563192d241f451e90a32cee56d483487eb205e1fa47c98a0313de41bc5228fdf2d96422c3f88d470fea509c7359591235a4d3c5ab940126d625fc5cc8f271efa307c58396311bfe3a1ca1d94b122ea511ab18d3791d262db484b8b1b0fe228f49118b0f28f62c94a2c963123de496c82f4d1396da4d3c5ab897f17323df479d913325aa36dc53d8b1b161e2c945fd896920de28f45289447267a5b9c6898b63215e4aa4a4390a92c2937f671a87eb032e37f49799301233e363c38d871d099a53dc3dd87c10bbe377a8bad25b14a1417ea1d905ea05f351c3f887f52b22509c3f5902f22ea0f243fb834708a656948489389207e3b8cb435175a8721faab0ad2a916361fc473a8c171e8e459c5f890b11ce65b9cb0a9058a07f39aca008631217609149c482af1c6e3e5c6c8903f22e940be3fa8d472b221fc43f590bb273b53f433b946aacab28f44b49677148a294452c8a032caa1faa87aca3d12d259dc5228a5920fa428cada951d26fa5a5c8c2536b8fd61fc43c084e50e5e4dac87a52bb8fce25f48db91849d3b3a4c74e4d479a8e1fba72dd3512229351e3f89591284e1fdc3fa8d4708a62db43f58e6b067a3df42148be9163628f44b49677148a41f485195b520d2280c8d68b992c1639d472d927f16ae294452c8bfb2576509c3fb8d4708a60cf43f583c108524e74a1c902ea5771fa44f78f931de641bcb658f29288e422c9bc8e93212e4adc85292bb1e7644cc96a93af182e3d1c8b38bef25522ddc5b09459164a2c1c58752bb94f650b2817c7f7205e4c7c1b993892d0d351e3f787f10fea56448d68b990fd61e0460f942717d22c6c51e89692cee291483e90a32b6a280c31894011cd62db492d8e7514a2296453d9279210651c42d793791dd22fec6a392bb0fee10a419b927f1efa2fa486f8b571d26425c95b911125aa44cc5839360a5771fa44f78f931cce41bcb668b0712fe511ca7791eb2dce4cf4a3d92b525754d8658d87f128e24e3c79d918326fe408c79456cbaa3a5b2c9be4d5b92fe5b3484e899513264a6429c945ca5971fa44f78f932d813cf679e8b63215e4b2aa13d69b0fd5492e9259426acab5424836937f2d2f5a5cb2a56d187824a64743967f2da134ae94c8e872481344e58d87f128f651648f7905aadcf25a48378a51147a511c58d96e72046452468990591e5f3cbc695933ca84f280ca1387ea9d3b3cec8935591ab221fc43f58e9d29fa19dc338946aa69f1fdc9a792969dc70df46a24e9d8fd61fcc74e87f708a650e473c4e9dad361faa76cd51d23863b628cbcdff2caa52c276cd51d26fa4524a2e9446a863132c2999430aa0f16cca4f5427a84e541c70b524ba292385a6efce771bbd5146a2892a89a4f51eca2c8e171a4e34c492550a79d0e5a5cafe5451a8f65142700ce01214d4276a84909d1db2465c8d8548b960e3cda87acee921e93cb67969064ab231fcc21b959121be1fbaac8c7ed2b22522c74e87f329164ee4ac88e8c9d3b1fac9dc87f71d3a0cdc3f987f10fd21fbc10c87f7054a0c043c084371dc6356c68685b11dd134363f982190602564c15284371a1a4d849719321821246fa926c49524995646a4585b30fd9522ea1b87eaa13b3acca844e9d8fe610dc3fb82a5263d564e3f982a71d795766b66937f20da49d67439066a67b28f470b965520b53ec670d8f8caa13294452c937f2a125b32b3bd07d2ced4dde3fb86bd26ed3ac63fb87bf0d5e3ed296cd4ef23d5450e19d83ef21e2450c96c53aba7561fbaa62d5130fd93b8e7918f4d25c53e767ce8d9917064a6c15a8ee2ac731fcc791963925c54ac683c8e0ca6f7285c50c929f240206049bd4f8781c646ba7c6d3af182e41d484c92a9256e2fbc7008c011f194cb6394932c9e7b3cf47c3549d96c2528673a8be917f650945b78f7d21325334a5050a197d242646f890a1222137d66fa8e0eaaaf307c83a52bfaa261fb288cc309223152ae21394aaadc34474b704f479e8e4afa965ce9117dd4afe83d92bea4472fec5b68f3b22664b546db8b6116ee488a9afd35f28493d9614c8fe29cf71fd43768e7aa5772d8ca1252b5a56a391a8f5d2b51ab1488e95494871cea488a9bdc2c9059e2002971c7711da256e2911d0a52445544ea8987f525c64dec8f592bb09ea0cf42d18f649c3f2fa470f52bbaa264dec3fa92bb2596168caab87e923d61aaca4e87e72562114c7b284f925825312aabc7f52a264dec8f59589235a1fc287ec63521f93d967b2959f0fdd47ae9bd91eb09ea555a897d2b71c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1efca7f4ed9ad321fc47d187ed1db24e0c800917d0fe94e0e4b4907d147a56445828fa30fe65a643f68ed914f642543fb833709ca10dc5ac8b1d21463b849c19001228e5244b3083cd183e4be408c903d28e64d8c0ea954314a218ccb2c94711cbe4e3c74987f516da134c71895031a1a4a24b2689f12306383c8998a4514b24dfc5878b2528b22d845bb90a0a2fb18cc272917d19f64ee46e2517d8fe61fdc152917d010a0cdc21b83ef2bf256949b88e812056014409e93b9287210fcb2991cd1fdd33ee3fb844f08961fcc1528111010a0cdc21b94d31e1e33ec7fe82fb2a060f34b144e318fee0a94ad28e81277238c2800c4e50fd2187c3198f9e9db31fb4b4c8633289d5a663f984370fe23e8c3f380532d321fdc3f7821921be1fa43f68301063a3b64042900119c6336479e8eae9db33e8c3f996990fde1fb43f887e7063a08ec8028d510fea1fdc21b8d8d24fe0cec7cb927b22d556feadf87f0a59f047cb4d8dd6ad331f9c3f98fa30fe20fbc19b96990fdd55f6770957d1b195a6611d8301063a0a94b4c555f8fe21f9c0298fd719aa557a734ce69259d34c651e89ef1c1e29143f491b11c0e34c2a18d38d289959ee3f6863309ca4ee46e24d9b84764f8cabb502f9b0a00d481755b7a71a56da817c3d309ca3614817813d2b3934c69bf91c3147a5b349bf914922bd34a6a2c96ef1a5234c46cd91e4a6e307ac1e8830326e140be9dc965ca4eb41f451e90a32b6a596493a90549a1b187c948569780763be4867537d947a25fc7028a4514a229644b4907d214656d43f3951d26fa5a5c8324f2d947a25fc7028a4514b21f9c4b48f2d26fe50b46cf90671d0e4192ad8d5b11fcd352682a8a44ad9728f47ef96ca9e5b3814522896914b24dfca1690231e5952c69dc8ec299a70c74a4a4cd7a1b23abc66b8cd303613e0e7c1967e9e7b16cc6df8ec2a0c7418c79e4f83821e3e0cb5d4fa39f461fdc19b84290fde1faca588d4921be1fcc686902f0c7a40e43f692ef09ca1fd43c090492cf650c432b935aa05f40bc3f78fa32962352486f8b570fe60f4c3fb8337160e25a483e8a3d2b22428cb3b95b5211a291450187eb17d21f9c4bf8d2b20da496c2298a510fda29ec60f8a591db2356c3fa8b6d23c6562c8d68f7d1d26426c5cc8f349a1b50e43f54d498fd61fa47338b0712d241f451e9591214659dcada908d0fd61fa47c98a0313de41bc5228fdf2d96478ca588fa30fee0cdc8178d470fde3e043f3897f0fda18c430f925b08a63e7c5288a7b24f24a8c60f8d491b7e3cbcb668b990f02533ca578b111e8234345ab935528b232fca64949ca9633e8c3fb8337205e10a46a387ef0fd650e4a58811107a60dac1c6838f19ba1fb473384e51df249b4827803b1fc20634aff4cdd8fea1fac8178fa30fee114c60f943929621fbc3f387ed21be1fcc7be925b2b3229ec66e8b6d1732466aaffc7ef0476113c97e95fea9631fac3f48e671f4652c492d8a50a9631fd46a387ef1f022c745838a3d12d241f485196772b6a1fac3f48f93140627bc8378a451fbe5b2c9c794472962458c84787ed0fce564484690932a1e40bc7d187f708a6307c214833724fe387c30f86310fee1fbc11d886b063a0c04af18f9e9c3f2d5c5b08a7b25462e645b6897f0fce2fa484d8b77256e420496a8e1f17de4aa4b129426a96325fc3f3896929625a5c75a4fa3ad361faa90ed21d0fdd56468519068a1eb1fbc1e0823d042a0a1c7ea557f9ebe55fa8cdc96920fa28f48519677210656d4a388e5f163a25fc3f38be91a8e4b2ca77919b212e4adc88892d522663cec87a959116ad43d64bf87e714a243d458e938f25963e8ab4cc7f3086e49fcacc821919be46aa7d1d1631f45573606595cca0bb0c04ac952cb947a25a4b3b8a4514a22964965542792d24aa4ae190a720c540be81794271a8e1fac82e969b0fd541763f686310fee0cd41f1905d04a239e48be93b903363ab4b4c87e8a05f40bc3f594ab0c7a509c6a387ed09ca54dc1e187f7067a09448cc8143271243943f755378fd2187c7cf54aba9561fba9f4d31f27d254daa55d4ab25461fac8178d4716da1fcc3fa8f7d16ae3a0c4bf87e714a243d44b4907d147a428cb3b95b520d2422c5228a03284e1fdc214833d24fe5b4483694ab1f2629ecb6692f11d26425cb1f823d1cea2fa45cc92b717f642948e88ee513de3cbc588970722664b549d78c171e8e459c5f792a916ee2d84b778b071e81474686a91d0a957509c8178d470fd61fa41e187f7067a09448cc943927125692666d62906d603ac7704f038eae3c0a965d42d2caa4b2a772c111029e3b948798cd1199940beb4d87eaa84f1fb4a1387ef205e52ac8178d470fde1faca1394aca9571f9c27287eb0c621fdc15287f70852437c98f87e90c3e54daa56c7f7054a52b405a80b3287252aa817d02f0fea1fcc3f787eb284e1fdc77991ad2872566466e502f947a25a4b3b8a45205e294452c87f50fe650047be8b5720fa428cada9069160e42346a387ef1f021fac31894270fee10a460f8be90fce39ac95d84d309ca2c7473a833726fa47248498b6d271e3a4c8c18bfb224e2e6435594390e524f147cc85af2259337619b84ed08524a8c77c87e9229a4e7c66e904e9de740bc3fa87f316ae509c60f8be917322fec73a8b6d147a25a4b3b8a4514a2) (q (ReplayFast.packedGroup 6 0x4df4229886b183e1fb453d92a31a1a51c45cc8dbf211650947be91eb16ae2c1c8f18e93212e4adc88892d52266562c79689ef02220f4caa0941d27c65aec69591f71b120dcc1bb90552856291452c936104760c74aa451eba84a3df4ac987f71f461fbc9be87ed2d22343492d8a5124ea25a483e8a3d2b2229eca38908b1b7e4a8c5cc8453183e25fc3f38b6d17d2437ca5789ef16364de479694ef23d6425c95b911125aa44cc95a8b07161e415aa12d5930fee3e8c3f7937d0fda34345fd925b14a249d44b4907d147a564453d9471211636fc9518b9908a6307c43587e708520cdc5b6927f1cea2fa43f98b5921be0c04a5789ef2af22c6c9bc8f2d1e363cec749942516c251645928b07161d4df67d196910fde564c92d8a5124ea1f9c3fb8b6d1cea2fa44b4907d147a564473c95a50fe62d5c9ac87ed27aa3df460f91ad13de2e649be8a7b21163cb49788e9317f63cec89353d5aa824f5282bcb2520ad34fe742831d1a7d564eac996990fd956e63f98301043210dc82e95b926423d2aac9d59322be1fbc3f690df0fe60cdc87785b31e261efc3fa55938fea457c3f7960516ae25a483e8a3d2b222c1c7d187ed2d221fcc3578a7b212a428cac989f11c1e56d4a3891e31d2629148d68b9907a604446e58e751efa45744bf8be90b661efcb4d8dab1b76281493f83652d7641bc10796cd161e562c9c88c1f1d623e8c3f787ed22be58143f996910fce564c08885b30f7e36ecb5d83d306ca083c9c88c1f14f625a483e8a3d214627c470795b528e22d5c583915d148a5a6c502906f2d9a562c5879591212a478c74991ad173239d47be897f17d234ac82d8f412dde2d84a6692d517f63ec2758ceb12376504c5fd87a123b639c4b4b928116c23634882929928b2416c7a05391a8021efc2d983d302221f9c09f83e5048a4e4487195ab27e61134ae891db0eb6375477c93a721f63d7caa593c0ab273e8c3f787ed22be5a44b0287f30d5e16cc3df95931a1a36aca278ec923b618b479192310ee61db42b9879d10063734391900ea2bf1fd43f6915f0d5e45ac8af87ed2d2257c48d68b990fce1fbc3f48c1f1efa1abc73a8b0712d241f451e9591214627bc70795b5211a29eca3891e30c3e25fc5f485b3250e1efc68691c11b56564c5028bfb23b618b483792e71e4648c48388d2b0ee61db43ce8b0f100637349aa8d590e464b6c8ed92e70f7e16cc7a58115201d4b6e5ab958b13de1fa44bf8a3d16da4b6ca7b935d226617242ed956b25aa299c5288f3f1e6e3e348d996eca01f53dc80785d50cb25192af8d15f0fda5a448d68b990fd23e8cac48b1b0fde09141e08f7d0d5e29ec30f89ef12fe1f9c5838be9147a25a42d992870f7e34348e08dab2b264f445028dbb17f6476c31695f108a6506cb0593591a560bb43cc8b6d25b6477c5ab916f1a623a143d0879d22722944587935d220a44548328b252ad64a9469396e72386418a8afcfa32d221fbc3f687e70fe610dc10c905d060257448af90ef066e0cec43790f12dfa46fc1b18d9100963fcc7ea8115021e32cc731515f8fd21fb47d187ef2d22457c3f9830120ba08642d987bf1a1a476c9738e131e964c84b1c515f8fe60c0410c84370fce0f0419a915f048a4874adc81092ba20a8c7138f972dc6012c66a4e638fe616cc3df8e63281e384caef8ea6a0af415c6934d29ab9636228d9c9ef0fd225fc8d98d28a0bb1fcc10c905ca2bf0cd48fc4d2f8602389c17a507192d241c266accd505b6337a838cd31253228f44b489ef1c1e29143f496cd20e234bc8af5071947a25a44f78e0f148a1fa469890712d993e9e27286331f4d46c62dd9016a7d7114c19e93eaa86750cc836551da0fa28f485189ef1c1e56d452287e92d9654748af9299236149d64bf87e712d241f451e90a32b6a596493a90552867408ca1956919f461fc43f796910fee10a419b8ed90fda13947a88111283e5aec1c6838f205e113cb3d8d0d2d2e413c787928324da079488e91af25fa3fe2817c7f708520cdc08896bb2a8250741e987f1205e569484882b11c6e0ddc7a1805129260b747e24f519db21fb42728d0d0fd13b663f796910fee10a419b927f0fe23e8c3f38ed902220f4ca0e95411b964f8c18e8f971ea236147884ed9ad221fdc19b8fa30fde3b643f887ed14f61f9c3fa8f7d12fe10a493f8f81163a25a483e8a3d21461fa44f795891c1e307cada908328e2424c92d823b2b32354418e8a512aaa419c796929929de4194a878e171e722c4472392a317325752b48cfa30fde5a4466b92ce9f8b1fc411d83ef1f8a450c028910706c9335eb4c87eca59f1fc411d87ed07a604441f787e700a656649f19005063a3adc3fa954b24f64b3c6c487bf22d616cc6dd904f06ca335c788825f25da334417a84ed202d5a463fa96911db21abc3f687e91f461fbcae895930fe21f9c18e959908520cdc93f8f3d2abd564e3f68d0d23b646ea654cca719525552aeacbe921324adc88892d516da44caaa5cf97259f574496755b1823256c276cced90fde1fcc86f87e92b321f9caa586330fd936f63f88221047236f2b4cc633289d3b663f98fa31db20864b4c87f7066e0c04aea9593010a592ab4cc7f31db25a643f690df26221fa2b25c7f10476086421b83ef24fe47546c6964b02120144864564b8fe2592c6c653838d7a) (ReplayFast.packedGroup 6 0x5a44a8387f6ad2339147d187ef06021fb43fa87eb2d223af43f8900504760c74af687eb00a61fdc39b87bf0b66577499d955302765744b2755ed8fd21fdc2d995ed2bb53af67228fa30fee1fb475e8d030e6e1fd42d9874d24755a463f396910fd93af675e8e451b52351c58d87ef048a25a483e8a3d21463e8c3f687f517f628146fa95b5148a3d6480d897f14f6420ca38937926fa048c7258eeb25be438c9be8e451f461fb49a287f4a1c71fa44f890e322ba56f48ec90eb20de3f7caec91231c4e572c5b692d929de425cb45929920b62c44a3d8e472266576caee8b990fee1abc7528b59223d4d163fb85b32bb61b0c9a285d924f14df66d48e451a8e25a483e8a051bea28f48518a7b210656d4a389379203625fc7ac8b1b0fde3e8c3f687f517f61fdc52895db2bba1abc7528b9916b23a4c9be8da9163639146a38f59203625fc53d8a510fea1fdc3f68fa32bb63a94aee8b990fde0914180930327ce1abc5ac8451089a1b0c91595e30b6654349cc934524f22db48ef85510b8e299c4b4907d140a37d451e90a3210656d4a3893791d26291452c937f1e7650cc4b4907d1c8a28f48518a051bea56d4a388a4514b24dfc79d8db907ca3e8c5fd87ef0ee20ed4aa28f5b018e57bc4c98f7f20da5b148998e1728a238029bec7e913e2438c9be915d2b7a3cec7979123286651ec5b08e1b1c024aa45b68b76a0371fb427287f70b6618cc6e24f598fce1fb427287e70fee16cc3198dc49b533af46d4530b9dd24c2a75ec7ed2a0e1fda6d4c7ef0fd6086496b83011c8a3e8c3f687f50fee16ccaed8da926061abc36187e91d7a49e49a2952f1eb157b6a86927a9b5339147d187f70fea1fbc12287eb0e6e48ec3d1843b1b520f8c96b83010fda1efcaee933b2bda406cb4887eca0371f9c66995531aa2543480d92092d15391672287e90fee1fb42d587f52a4e1fcc35792dd23b63b0aa93c7ed0fee16ac72287e92a4e476c76155278fde0c043fb87ed0b561fd491d9527043218748f087bf26ee4cec6698e410fe24b9c0d793a2aa4f39143f487f72a4e1f9a722c7f70fda18742d587f51c8a588486f87ee9c8b1fcc35792dd23b6405ab10c7ed2c421fd274ace950fdd3dd67ba8eeb237d34c651e87eb12d241f45028df5148a25f4b648d30a82342eca084ddd9ee63b446ee50b3891642ca96bc20d25ad58ceb198e4528b14b4633886770c624b44a678d46a0ab4154b3b568b8fd21facade8d85a1c6363296ccb1b25b1447e5b0942f1c01434e5f48bfb16b22d8486950fd8e5a43f2832cdb72afd5b063f58a052d8158f6837963ca0eb2c3c5929459244555fea4390a92afe41d2925d24b12d21f9c4be91b720c941d6a2190752da934c6b79915d1a6155fe73a8c16ad834574b604dd9ab1650ccb21cb612c8540263fb90091f75380673a8e009dff1f9c31984e51b3e3bfc6ec928f2afd5a46b4c87f6a6fb1fa43f5915d12d227c47078a0520de512c53d96f2a4571fdc2d9922aa013229c7da52d785464b5a859c53521664022700d2d51b6e521c7005593a99638d282cd059215d590e8998b7725aa36dca6ad2a9290e42a4a218e0d254e41d473a8c16a15f42bca6a4e1b9c364202a19cb6d21355b369c491989e5702cc79555d992fe1f9c51e89692bb25b34a19937ea13b27c48358a3d213a590a9c1d3830fe93e8e7d187ef2b261fdc9be87e907a65074b4887ed09ca447c9dc819b1b0a3d0c01a959d2cb9447e7d187ef2b264df488f9690a9531fa4a0f941d07a64174a54968b2879447e3fb83370fee1fa43f684e52d2e3be47c1543d9e8650f2b48d5930fee1fbc9be87e91f461f9cacf96909f070444214926d1f06447ab48cfa30fde564c3fb937d0fce1fa4a0e83d3022210a4a0f93e32d2221ac22783372a8247dcb5d8d891f2e50ac82790cb0076011486781e5223a33347b254a987a61fcc82e821929515a463f795930fee4df43f48fa30fce4f54ad2537d8fea4df43f6861f27724d84ac987f726fa1fb47d187ef2d22066c0cc861f14f6065c52893b912d241f451e95910fce25fc93a947121164744229886b089e112c20191e1250e5844a8f8c1f140a2e645fd96051efa567c4f78f2d25e22c1c58793551ab252845cc87e70fee2fa4a578b1b16da2c9484b91b3225d52865ab958b29422d848d98b251e822c6c7978d5120865262b02d5930fee10a43f7927f1cea4df43f68fa32772547c5cc81970c3e4a1c5028a5124ea25a483e8a3d2b2229eca38908b12fe1f9c5f487f316b208641809605295e4084abc8ff713de2c6c9bc8b6d0346475c952937b1e5a3cec7498e871c324cf49af51d1a6fa4ee4a8f91d0a6c31394b2e559fa7c636128e8d5930fde1f9c9a787f31efa2d5c5cc8fa30fee4df45b68e75032e294493a896920fa28f4ac88a7b28e2422c5f491d126b24f5460f89ef1e5a4bc47498bfb1e76449aa4cd49924014746ac987f726fa065c3f787e7269e1fcc7be8b5717323e8cb48833716da10a493f8e7514a249d44b4907d147a564453d9471211625fc0cd8199237e2fa473f91d116364de47498bfb160e4e3cacf8c1f224e4d848c18a5923de3522acfc3370782567ca97820f19fe402a9bec7f526fa50963f684e51a194df6ac987f708520cdc81c8b6d1f461fbc92d8a5124fe2fa44b4907d147a56443f3897f24ea))) (q (q (ReplayFast.packedGroup 6 0x496c9659162a6131fa479387712526343430f930909d636fc8ef8e351e0a569c7168e6f0c9a359c76e922d1d5241cc9ff91cb0a021eb46be8e771f9635dc3a5901ca6470d341a78f970fe208ec18e80532db24c8c9f192671cae0dec1b890d1271a52e48d09554a1db1fc411d831d00a643b49f18e571b124e348d794b903ca07d4aaa8faf021633240dd50118fe208ec18e805321da40149f18e571b12554c8d794b904c609840f290112aa954e63f984530c62500438b86ab09da4b947cf95392d22518c31287210e4e1dec92e94551c7a3b74755922d0f76145432690ff090e467cb2b8da6ac87391419b87f30fea3df45b68b5729ae2c743f787f11f0228f44b4907d214629ec3f58a051bea420c8498e93212e56d4a388e450fda3e8c9188bfb2c861fcc3fa94d70fe239143f68fa324624a8c18e8fd70336391421487e929ae1fc43f580531c8a1fbc225844f0476534c72b91af022256dab21cb9908a6112c227886b183e50ac3f489ef1a1a41bc272897f20e2458c79d9642a8571fc43f58053063a08ec72b90052db20fbcaa093e31f2e554c6c494532856097c131826129a655548658f6b023207d47f34fd7a9ae4a8c3f587e90fe21fbc18e8fd704423914aa08f4327ca3622965ca7b0fd625a4a8492cb1cce25faa6bd4d70fd94ffe9ff87f2a1cb3e8cb52897f14f6496c73a8be917321fcc7be861f16ae39145fd896920fa1fbc87289ef1c1e53cc80f96b728e259cc9ac8c1f1bba49ac9788e93224e2c1cac55673a4b625a483e87ef1c8a43944f78e0f29e6407ca388fa32d6e10a419b8e7517d22e645fd94c121aa39fc0cd81a5087e46fcb5d93e7071a0ddc1839673296a3c949b98b0720d6307c8f1926b1d3937764f787ef1c8a0cdc214927f1f4625a4b1e906b1bba2812872c33727c64f5487253278b461fcc261861f0f6a156c2e095150ee2500499392c5231e3c146c5911b1c6a41143278f1d0b8e141ca6350478c3e1394823929d2cb9535e3f987f52802535c30f96b12d3e16cc91887bf1f464884960968d296640b469b56b19c8a5ac421483371f461fbca1a87eb210e307c22996e307824d64ab18cff1cfd421e53d87f30fea46b4b58925b12d241f47d194350fd628146fa94f3203e51c42d194d724f2371c843936d12fe187c9e887ef1c8a39d45f48b991efa2db45ab8bfb23a6496c4b4907d0fd628146fa94f3203e51c44bf8e4508520cdc7d187ef10d6350c935963d13de567c81c87eb08520cdcaa093e3283a04446c496bb28560dcc1bc8d23209d350e5f492f11d26425c95b911125aa3cec89951d3a3a64f544f7963d24d64bc47498f3b224d474e92d896920fa37d4a79901f28e239d47d18be9173239145fd87ef2b4a567c9bc89ef1d2658f48e99126a05b40b43f551d3a4d63ceab1ec9692c795ac63f994d70fea42ec3b891ad2802187c72287ef1a1a13ac6df91df1e0a5ac4a35929d23a615448228453048a1fac93c85c70baa3b242eb8d431f9638d428084fd29ee38249c98e852c4d4e76a7e86712739535e4b4907d13e2383ca7987e916ae1fcc7228bfb0fde1fd45b68f7d29ae28f47d195b5148a42ec3f68a7b280246b48419471173248c49ad845310d6307c968915d27c64e74502906f2de64bc47499097258648346a88a512d822c1c587958b22664b5419b8429208636dca6a945316ee39445b092ef239e3cbc70b897f22b653ea961c7f31efa2d5c4b4907d13e2383ca798a3d2b6a29eca389083148a1fa48ae8a0520de5bcc9788e93212e1fbc3f68bfb16363cec89992d51b6e53545bb8b6128f6496c52896c11e5e385c4bf8a6514ce1394665969725854d6e72287f30fea535c7d187ed24621fa43f7935b27aa4f8c82552d18fd64b44a7e515b8cae41229adce450fe61fd4a6b8fa30fda48c43f487ef1a8e4d6c6b193890286412a9adc7ed0fd21fd4a6b8fa31a8e1fcc8d6831d0fde50043f592d10f0239149188a7b26b602d48ad93010566412a980c7ed29ae29ec3fa87f3235a3e8c85d94011c8a48c43f5878125a2351c18e935b1b7e02d43f7823b0c622e645b69301247245dc9f38e371b2a362c95e849527f63b3c6ae85110a2e363c7d084cd0b8634b29adc7f50fe63e8c3f78d4704762e645b68e451bde4e4c91c915b8e9a1d1c3b152398fe63df45ab896913e2383c83e94f3147a420cada94711f461fac58391e31d26425c60f8a0320de18c45228bfb260248e48ad96f3161e562c89992d51b6e55fc9548b7716c2473c741946109ca125c9ad9204a4635a7c39b87a32461535e3fa87f31c8a1fbc26187ed0b46187468f94d710d650d46eb54d7a9ae1fd26ebcdd721761ed4a6c948c9baf1fa43f593e32a82567ca0e83370852044481c8f971b125aeca15837306f23b8402296111bad412e19b95631cfe083c792837728b5535e3f98d1f0fda46b430e85a314f6130c7be896920fa27c470794f30fd22d5c7228bfb0fde50d43f58a051c224574837944b1ede51c4a6b959f1d92307c9f18b99066e39d45f4904b1c7e2db493592f11d263cec8934d1f8fda500430e85a32582347468f9558aca31fcc71a87b526025944a0154b38c3a476ca594cff99fe3c9298ece2d23be4c726eece45066e1fbc6ee8d2aad2318bc30c8f9e9c8b39147d187ed0fea1fdcb4887f30f461abc97056918fda) (ReplayFast.packedGroup 6 0x27c4b60942d25b253bca068b591e7650cc72893b928a651d40d08a651c2e49e4a3d86330c5a2d844bf8b771c36366c5cc92d51b6e55fca6a90af214e522a728c9f11c8a584421682a51ca2534c4b4907d147a428c3f58a051bea56d453d947121064de452287ef27c651b45288a592d8250b496c8bfb0fea45742298b6d163653bca068b591e7650cc3f690fd183e113c22595411f463684977896920fa28f485187eb140a37d4ada8e4514f651c48419379148a58443f793e328da294452c96c1285a4b645fd87f522ba114c5b68b1b29de50345ac8f3b28661fb487e8c1f06020a94aa0842d1f4613b4a4492910ef21864312964522663ea45838b0f164a349c5b08b771be236dcabf8e911ce65b9c4bf84d32cb651ba6d0cb991b425844a19946d14a2391422982a50fea2fec3f78f2f1b2646fc6c4820d21ba0ddca2d4f2f8fda3e8c39c873b23be4a44312861921fa29ec60f87ef28de3ba44bf94631e5e1de4a3d964516c244cc5bb92d5255241926d0cf230ede1dac5838b0f164a349c5b08dd91c3659146d092d51ef63c7c6db957f1c2e4162802c7f1200a0fbc029831d0476514c6c48eb7010250c28c0c7ed1a1a46047ae4d9b947a1fac4b4907d140a37d45228a5114b229ecb60942d214656d4a388b591e761fbc58d8e1728f62d8470d8b7721064de496c94330fda43f460f915d1f462fec276948925221de431296451be236dcabf8e911ce62c1cb734fa99b26134435f85b11b123ea4a3a540d9636294453d87ed183e3e8c3f790bb1efa50048d69097173251bc4bf8f2f28f64ad489992d51b6e53545bb8b63160e5b9aa37c7ed0e5e18cc26984e528de3e7c68e8493281a143c2985611ac221fcc6cd8d1f0fe9366e3f68d9b2c22168c3fa8a7b2d4a54844bf951529ae1fd4b088d9b2a2a1fa42d195212c862db487254d78fd6280c5fd8e7517322fa43f987f51efa2db45ab94d712d241f46cd89ef1c1e53cc3f4963d1ede41a4a38908b1cbe3a4c84b92b7214a3e4c72283372c22590c3f784291d0649fc528926b221e3dcca858f3b1e7251fc8998e731e024b5474890b1275e459aa8ac7e90fe65454799932709021ab4b284d9b8fe61fd4b088d1f0fda1fbcb088d9b0fd61fcca6b87f11e8e08ec18e96430b4618c430e91ed1bde39149c9912107a60cdc73a8be92d4a25fc53d896920fa59dca799179183e2e643fa8f7d16da2d5c5fd925b1a565ab4b5b9457160e51c47a251218fe6130c89094069b373914b218f470fde535c3f890052a82366a890c7f30f6a44827a3d6110b4654828b3cbfb17e2300460c91671e8d5846b088fa32c861fcc3fa87ef29ae1fc43f694370b5e0c7411d8f270fe61fb43fa9611286e16bca00969b14f625a483e8a3d21463e8cb218f7d16da1fbca6b87f11f022c745ab8e45283e280cb3b8a452b6a420ca3890931d26425c6e08b9922f2307c9118d0d2526139427591df12fe569c7828e2d1ace41cc583877f0ef641d46ad965520da17442e994d10dde3ae2911c7ef1c8a535cb2187f30fea58446e09179183e2e64a0f969b1efa2d5c9118dc11732507c3f794d70fe21fcc3fa961104760c74b4d8a7b2c863df47c08b1d16ae39144b48b0727aa307c1a3962302864e240a08f532b9a55da911cb6d14f625a483e8a3d214659dcada9471163a291450189f120de356c3f787f11f02420c8498e93212e488c79c925b28c13c9e3f48f271a1a1dc430f84eb1b7e580c7168def233e38d476e85010ea23f2a8bcc7f104760d1c1f1962302864e240a093e72aee08848bc825f1f8d4f5683e8a3d214659dcada947116da420c8498e93212e41d492d95089b83535c3f687f52c2218c4b4d9643256613b477c8f9f0fde1fc47228dc1068e588c0a193892095370631286190fe61aac38b8e4528723e8ca31925d1dba36b48a6541f8fe61fb43fa9611286e16bc3f78e45283e5004b4d94392c86535c3f88dc107de4014aa093d51b363e5c98f93c5083e4c8c876561192d241f451e90a30fd628146fa95b529ae1fc47d196430fe61fd47be8b6d0fde3e0458e8b571c8a1fb453d9231210651c48498e93212e584460f90710fd639143f98fa30fea1fb491896430fde4f549f1904aa0e31fa44f78d0d254641bc2728b9912fe41c45839074ac230d1cb0b56439c8a535c3f887ef0fda590ca1a96a50b4618743f583ef00a6566418e823b10d6395cb088e450fe61fd4b2187ef29ae50d4435844f0896347c9848337285558463f48d0d2c224f44af1955f04be098408c95b11fce33dc67793bd0ee255a2984c7ed0b465482b21c7f50fe61fb4a008e4529ae1fc43f78fa32c8650dc2d78453063a08ec9848e45066e39143fa87ed1f46590ca1b85af2a722e643f98453183e21ac227844b287248c44b4907d147a56448518a7b1efa2db43f794d70fe23e0458e8b5717f6534c8088d0d1cce36fc8ef8d97160e42548498e93212e43b4b3b95b528e24e3c8c1913325aa36dca6a8b7716c2458c92d92caa02339143f987ed0fea3e8c9189643286e16bca1c94d32a7221ac227844b0fde535c80889f112d21fcc3fa8f7d16da2d5ca6b8b1d0fde1fc47c08a3d20fa428c53d8e0f2106424c74990972b6a51c472287ed1f46590ca1b85af2a722e642298c1f24622fec7379183160e4e3a737d13325aa36dca6a8b7716c2)) (q (ReplayFast.packedGroup 6 0x351c7e487f50fde39148109611252e49cc152960b0fe21fb468f921b2302505c8ed83372df656e290dcd471f921fbcb0887e921be4eecb4d87eb0fda18742d487f50f7e1fbc72290212c224a5c123824124e60a9439b921b0d865564a27968327a236548298f5320de579ca2980cd1e55351e9dd8fc90fea1fbc72290212c221fc47d18d470fda4a5c123824128a610b43df927306020a94b0585b324624c543f495412b6641bc7cb8f7501023cac86b8f53289a394c06680c50426097412c90cb1fc64efcb4192769f933f249dd87f52c2235b43f792a321be1fa27e4d3bb1f461cdc6a387f10ce639143f787ed254613b47e485b30fd24a043fa86bd2d0236ac3928ec90e1e440480356818f361edc3cc4fbd8efe3ef2810d0210fe24eec72296110fde5a04a7093811b7e52bab40d3bb2d361fac9dd87ed0b6640843f880530fda584472287ef24a24eec204840707f6112c2278301063a08ecaf18e571d864e343f4944d2a824f8cb405021a042540c9dd8e45080e58443f787ed0b561874180831d0476578c80b5021a77640843f79503277639142298fa3262a1fa43fa823b063a584418092510812101c9f195410f7e3e5c6c4955324f602043398725291a48ca810d69b0fd552363489462aa07540ca1a87eb1c8a4eec3fa95031a3e5844a4687ef0602101c81087ed089e1014a5481af1a1a38746e7548daa0639149dd87f51a3e1fb430e87ef2c220c043df85a9080e1cdc3d2921b0d865234a2785531fb6171c2e08dad2bf5540e9dd8e4508a63e8c6a387ef0fda46043f495410fea48c4a81905d237d540e3f796110fea0c04a81820d1c8a4eec20383fb1f46114c3f6923119be46043f48d031da23c5c9f855039a8e39149dd84531f4646043f487ed0fde55043fa923127c641746c453bba776540c7d193b92c2240143f79521269d41be8df9296a77758448028e45066e4eeaa81d5030fe241bcb0887ed0c3a401474a85a3202d540ea81906f200a58443f793df269d540eb088e450fde540c83787ef2c221fac80293e31b365aaaa81c7e92546582c8c04d9b8fda168ca90506fac223914152906ea8eb43cc6b1506f8fda58443f79005269e13b4722842d263e4ee4a1c8ec30fd61fa483787ef1c8a4014b08842d263e1fb49a784ed28721fac9dc8ec30fd251d492893e328a551d63f696110fde40149a787f5235a13b4722842d263e4ee40cb92811d8627c43f494390fd60c0476493e327b63d9ca3a8b6d12fe06845328d9aa0df1fc492893e328a54016802943520de540c92d906f200a5a944bf8a050fda3914b0882a50fd61fd42d1861d23c2112c22787ef2546582c8c0946d13de58f44b494af20fa37d4a7992ff20d229eca38908b26f239d45f48b1b183e0c045cc8a5124d64b647fd8a7b12d241f43f58a051bea53cc7229611054a41bc3f792a32c16460497f94710fda401430e85a323c252bc834908b26f25a944bf87f528da27bcb1e926b25b22c6ca778a5117d2307c1808b991efa55e45b69299010a425cad692b705a60b2c88892d522664ad4a3d929f2a1555e67be8e45066e58442138be9183e1fbc93f8b6d1e36425c95b911125aa44cc95a9459164a2c1c5874ffb96b23fecabc8f3b26f650cc86992b728f64444a8592d5214e2db489955038fe21fb4b088e450fde0a94180831d0476578c686529f942e286494f81812a0551b6b0890df0fdd41be802906f0fda1fc42d196111c8a1fbc30e82a506020c7411d95e3202d41be72284530fd21fac72295412c221fbc3f690050b460a94180906f24a208eca909552a0df29ec4b4907d0fd628146fa87e922ba27c4837944b200a58443f793e328da49ac5288b6d21be29ec4b4907d0fd628146fa94f30fd245744f8906f28963dbca3890051c224bc496c8b1b183e5a944bf87ed0fea43f42d1861d17f61fbca90953d202e3ee45cc84eb09d23c14791876f0ed659145838b0f164a58cc2d1861d2176130c801563396b258cc6ec542984320f4ca1493f0a00b1fb472290052c221fbcb6087f124a250e43fa842d054a114c225844f0602566418e823b2bc63434b488ef90fd2516c3f787f104760c74b088e45085a50e43f682a50602578c77c8d0d0fd2587c58e8f8114f625a483e8a3d214627c47079083212656d4a3892910c4a307cacc94370b6216bc3188fa317f64acca3191450efe1decb228ef50fe208ec18e9251085a4f8c02995411b123adc0408cf12bad3bd6501906f1f8e47cc10f8b6d20ce3bd4528950929de543c84b95e928c61dec72b8f5f0c4a1aac38b925d25164c6c7e990ff0f5a42e428a93a8abd32d64af48f3b240244cca238e171e722d845bb8df11b6e55fc748947f1ce5516eaa9834f020a49b410c8ee128b5587e9c695d7021606e2b60ce45200a3e8c229939ca00b40143f48fa31c8a58443f782a508a60c043f691810fe20c7411d95e31a1940163f58e452a82584421687ef0896113c9f190052c221fac3f793e31c8a1fb4180844f08960a94aa0842d2d82494418e823b1aa2514c7cb8d892bc64594b0f80811df2513467881b3271a36349d8803b2dd205340618cbaad8339147d1845323020cdc4b4907d147a428c3f58a051bea56d47228a7b28e2420c9bc8b1b148a58443f793e328da294452c8b6d0fda114c60f8301054a45743fa842d17f6) (ReplayFast.packedGroup 6 0x1f9c3958d4aa99b5334b759080ad1f3b04b474f6f963653bc7b74d81a6fe36046b0503b8fd200ec0c8903a9ac33584759ceb32d7e50b270dd1331c363df4b084db7a5aa36da89dd13b2c0136de6db96d49edf2c6c7b78b0722c1510658d944127ed5a6695b92d5247d543e9b7950f2d324adc5ac90a51efa520269ed6e51a79426684c9367197d48fe9d7923f215a555c95853f7960e4fdab4cd36f287e536c70d907aac232d64a1f5023a0465844b4c87e6a047408cb5296110fce1fb431984e51c8a50443f795a52772066c75687e91ac651d49c4822119455696b0895a50fda1f9c2728d0cab4b1fbca0890232d4a39143f48d6327125692a6dcb6d197d5a96b5290232c221f9ca6d96110fce1fb427294111c8a408cb5287ef24a23d9c73c93b92cba4f6c11d8de1196e1fa401a83d32b393d9e3f38e7927723d9ab52d6110fce5a9427287ecad4b3434b0887e72d4a13943f656a5ac221f9cb528a7b147a58443f387f30fea39148458b6d055e0ac49e28b992d9218f48e4896920fa46dc4be905529e627c48358e070fd239ac58e8f7d16ae408c3f794111f022feca38909d2106397cab9935507a6496c52896c52496385c7a19646a1173914b08941120465b243fa87ef0fce1fcc11d93c516da2e6431e896920fa46dc4be905529e627c48358e070fd239ac58e8f7d16ae3e048348bfb0fda29ecb529471147a42748458e5f2ae64d541e9842924b6044482593e914a200d497690cd24954f16b0887e70fe64f143fa5355a6aa460c89992d51b6e5104a1f8b772552521c85494432d123852b64d6110fce5b24a1287e8ad93584450296c912d21f9c8db897d20aa41f4a7987eb22ba512c3f9946f0fea3df45cc941116ae1fbc7c0906917f61fb453d94a309ca51c46988d0d21164bc44f891e526aa460cb518b6d22664b546db96d525522ddca1f8b072dc951be3f996110fce4f143fa5023a046114c722507ba56e4b5483d5023ac22408c3f38e4529461fb42728d0d28de1fbc84f82a5085a1fa4a1c95b3282208eca145023a8de2d64722844f08961fbca08823b16da1fd453d896920fa58443f391b712fa4154a7994a3147a56d4a3890830fda139468689f11c0e427497887e90c663e045fd87eb140a47948ae935523063a4c81196110fce528c3f684e528221fd47d1962b0d321a34a315023963a408ca20943f1c362ddca768e732916496c52854eda9da36dcb6a95c31d222e64172932d195257f2a37d09f282258443f38e4529461fbca379439085a112c22787ed09ca34343f48ef92c3e0c0411d82191fa551be3f794111f021fd47be8b6d14f625a483e96110fce46dc4be905529e63914a518a3d2b6a51c484187ed09ca34344f88e07213a4bc47d1946f163a53bc84b93c51732113c22587e917f61fac50291e522ba51049b7913325aa36dcb6a92a916ee5164811948b24b62942811c3ef0fde08ecb0887e714ca408c97c91c3271a3bfcaaa8d8d21964a3c024803b0a6e3f8a84fce4508a62d5c3f987ef28223e044b4907d2c221f9c8db897d20aa53cc5fd87f516da3df43f68a7b2946139451e8fa31a1a56d4841946f13e251c458e8e071cbe4274ab98f3b22664f145cc92d5213e5b549548b77287e2c1c8b051e58fd628148f256d5a90e42a4a218e0d2d134a9c73a9556a78b1fb4a0093c51a3a3494b445481a266510c96a94811c1947968ae91e4a0f74ebc91f907b2aae5b52a37c7ed217651baa08c7f12c22504473587f4a8233914a08937908a61fbcb0887e70fd63b243f494db8fda18cc272861f29b63e82a08c7f12c22504473587f4a8231fac3f987ef26f2391476487e90fe258443f387ed0c66139430f8fa10b5e168c2d88fa328221fd29bcc7f12c224de473587f4a9034ebcaab92a6a16712048594ca3993e328ca4056c7acea5ad4b63507b982e41eaaabcc172aad4d565889354a88b307ca225443983e510a856cc1f215941de60f9076aa1f543c84d4cbf997e426a749ce932135425ea8790969edf32fc84b5099997e4262835d06b1edd512ea258f6ea7ef4fdca645459a8b22d8a76dd2ed202d427684e87e8a6973b4c9a550f5a1ea3b6a9f5d3eb0fed343668687eca30b18c43f65699ad321fb2996d32d0fcd5b16b629184a36346c43f65635ac6a1fbaab7c3ed2add4de69bc87ed2c225a643f35379ac221f9cb5296110fce46dc9bc8a7b1a614de6b0887f526f225a483e897d0fce46dc82a94f3140a41b46d98f6f1f56599496c4fab9c8a3eac8a782a50fea3e8c51e8b9912d241f4b08897d0fce46dc82a94f3140a41b46d98f6f0fd6307c58d87f10fde46043f68a7b0fd227c4665947122ba53bc8f2947b256a50ccabf8b5921765472abfd6110fce1fac3f4915d09ca27c450291b712fa2fec3f7896916c2386c96a8db72afe42bcaca969714a250eca455379947a25a483e897d0fce46dc82a94f3140a41b46d98f6f0fd61fc4834960926f229f46658fa72d95453eb0887e70fe21fd43f98fa3217654763f6946fa80251ba9bcd08b26f15826a38908326f15b2eb65960922ba50eca8e4fabac221f9c3f887ed09ce19cc3fa962b1f56124c3f684e725223d9c28985af229d58463f78e452c2240846a392fb1c8a584415293bb2d361fac6a392a30fd239143f796112a82494481094e6a5f70c7497d4d47a776)))) (q (q (q (ReplayFast.packedGroup 6 0xee4b4c92371a0a3b5c214957aa0ff408c64d8ca1015e41fa6a2c7eb1a8a49246dc8e92a21b1fdc3f98d832219464693e92a30fd155d63f38d5f2ae939b6a0d8e6c9a9739b43fb5585832656126c2c4ed0fd949f63f69137a26e1fdc2d9939b0fd649f482687e6aacb50d4ab2958ca26f4e6c3f5927d0fce18dc27a91371b0a1fc46a591910f021fac3f884970e5618dc27a8d6f25a64eb46ab8dc49b0b114c6c283c308520cf48b293b90b663eb49c49198a2cb4e6c3f5927d209a1f9a8c8c4cf0fe949f689b8e531b0a408c055949f0fee114c0f4927d0fe60c141529191085a021c8b28e431dbe360c3f74e43828600c4721918ca4fb1fd43f79023293e1fdc27692b90fe219cc3f8872524f94ae622992b92712358aa4fd39b0fd616cca4f5137a26e1fdc2d9939b0fd618c47e087091b893f0689b87f70fea1af4a528fe91f8235a49cd87eb0b661d0491a9528a26f44dc0a0814327361fac811943508a641448798d9729824d1c91a92851aa5530689b9023286a41448798d97067a4e249cd87eb0c62114ca6093eb1cfe4ee49778dc529f25af26a9c5651aa544de3fa91372c5e1fbc6619023286a07a40558309007a4d341e4939b0fd618c42298d85054a021c90c919109da59f405e8ead018e03147f294e5068e5b74a9d93291c5d330e3f984531ac646b43f84db188a60f0c19e83b9228a044421481e90fd636c48d18cc30b3240cc8128f5f1b725b746a28d88ac5f58bc3fa8453277256bc2298d630fdd56be3f88e79235a1fca89bc45327361fac89b87f11ac61fbab17d39b2d361faa6a9c5b31fd25af2b6ec143016246326c2c2450fdd4e6e9cd87f4ad3302c4b4c539ba7361fdc76487eea7374e6c2d98fe91b0a1f9cb6e87290c66354a6c2c7ef20460c2401e85b303d202ac9a68d8509da3b0a9cdd0232736064c0ca81970fee1fbcb179635007a56ba9cdd39b204607a48f881110786432c9328de29b0b07a409f87ef1b0a042c9124d858fde59e46c2539ba046544c9cd51f1acf2408ab7fc7f70e6e5292683c7f509a638d496456498fe6388cb2456079f261fa408887ef007a59041848f930fd21fbc1e99607142e48047c4821524e64f2442e8d070fe21e04b7f4d099a1247c2ab0c3ef2bed44b635e87f69d9f158c76285e29ccb1fac31884d11cca3b3a6a9c7f50d7a134c6a9529d8fce1fd426994bb253a44b2692cd252ac13fc6184947c9d971964824547d8e5e51f498354ff8fea134ca7f8ecb1f853bde12083431ded396e97787bf212133ce679810f2d7545c63f5909125de18c48b88e5a9c9f1fb41848e4f1fe21fc4067926305e152963fb8fe92b353efe7df87f6a72b56d4b044fbf9fd23efa85ac7f70b663fa435a90089dab1fb4b05d60b0fd618c42d99278add709447f484530fea134cb754fbba5da4a1ab05c3ef0b66582ca898fbb086e3b543f3902300a642d49ca92ed1db6529408c8fe719ee3754a0c8ceea72b3b543f380532c16544c7dd90b5086e408c043939519d257447f35419881610048ac4dd589ee13e46ea87ef204616cc7f4941899d333a46765419a6763c4c71250b5821e16cc81195130c6239740438fe92a5242d4a0c8d1b1baa574c0d8955103ba17a42b2858329361d72676d51319da10dc0d85513aa26408a7ddd0232c163b543f38053010e3eec21684ed29293eee043960b1daa1f9c2d98fe91f76570421d8fb50d7a1fd2677ccef19ea3b4aae0c0530b66483cae086311b8952562d9920f2b8218c46e255c19db657027ddd60b1f761af43fa4fbb9fd216ccb0584f709f237547dd560b886e582c6df8ed50fce16cc7f494950e6e384c66987eea92b3b54b058dbf0fce1fbc18e85b31fd2525410c8e1321de563ab05ced50fce0c742d98fe9204602acb0593b5292a4c0c7099009086e43bc93f560b8b663b54582960b298a18c46e254c59db6408ca6280870fce014c087843719e206c46768ce72672333a673d023298a33c49ca8ce707de3d6ab05d60b2046531497c8a3d060a3b543f380ab063a2e644bf85b31b3a3fa4af096952606384c3fa8b6d201210dc8778be92a62043cac78f9d2ab60adc5288b592d6a428c8349659211a29eca949471140a478c91f96c724d1582e3f787f51daa1f9c2d98fe92046582c128831d01565024af0927b1a5e384c804810321de47e2b75c2f727ce3a148c54ed58c6616cc72e84370b6618cc8119513010e3b5467881c3021e06c40ee95110fe94e5667793949dab3fa43fa84d32046544c04381190c6616cc72e839322b243bcae99523021e06c4aa881dd0bcd3fa63df87f49cbb4bb472e55298fda18c46e255c7a14656d4b2c95c72cd132b66588cad2a523fa2884d1db22114e5667a81b0ad33095c0a38eba9c3702ac9a6553faa7e1fb267cd2e724814146214905099e733cc67c52bfa57e42dc3f55513aa261fb26f6c33d29814fae21493ea9c931fac3c090bb1e3150d63f69513286a1faa95cc45325714f2e3f78309007a08ec9e555718fde0f2cab8560f9d0a1c94b074d539aa639226fbc6531bee37b2675c10d072633ac7f0523faae6562c95b913325aa2fec73a923ea9b74dbca6d8e1b2d31532e3f58595299541ee9398f60ab271fac31e925f2b253a4e2cc9024a1132d5cac590891d2641ea844cb572b1645845ab87f3226642249ca8ed49a97) (ReplayFast.packedGroup 6 0xc243f684292dea471c30f8ec309ca47848ed87e727f24ed4ab783370fe24c5479192e719e65b649ab8cc110d63bbc6608f0710d65a648118309270e1fb4b7a91c71d86476c27287e7276a1fc49738429262a187c8f093f9066e33cca4f96d924f2371c28596a12d3e327464f8033048e4eac025954f24864d3477d8e9b19f21fd2777ceef1e0e1fb481196f5238e3b0c8ed84e50fce4ed43f892e72d3e48543fa4eef9dde083c1208ef7259a4edc7ea95e322a20e3c9f74eef9dde3622660cf072d32408c18493870fda5bd48e38ec323b613943f393b50fe24b9c21493150c3e47849fc833719e6527cb6c92791b8e142cb50969f0fea48546608c9f0066091c9d5804b24864d34b4a8efb1d3633e667c8e85217246a47298d991cf6529c3c290351b1e196489c955c99830c2471b8e39048246fc777d5831ddd4856b4c93151b2a4854660955ca6af112c9ab53f99e0e408c184840d0336066420493f8adeb5a6c3f5514da8724532b4fd0232d3e5a829c3d023270e5a7cb505387a0464e1c3f692ed2dea5aa483b811526325a6476892e71fea1e343a0955ca6335a6481193152d4210a40f381ef25da0c2419b93192d760d9485c820f2482408c055842903ce07bc3f692ed194e16cc7dd91c1257e548c3f58dc7278255bc025911d28a60c647885241a4823484763833706ca42e498c8f07204602ac18487ed23b6141428590132b4658a4ab783210fd63d34b4a4ec79db63b1c3c4878d1e9e461c3f595a32ade58a2b7ac7e70b66548a9c3c1e90fd1568e18c95a3270d41deb4c96a920ee5aa4b7a87ed0e8216ec7ed969920463c1c3f692ed0b76548c3f393b516362c1c53d9435147a07a44f791e7214625fc70295b528e24e3cb0493151da20cdca428e751cba2fec3a0876d0ee65a840f381ef17d22e647dd86350c5a4cfc89c85c70bb21fac3ce8f2914ce2944ab788031c56368cb42937f223a45849d2936f21322d5c95b943eadeb3484b4c902303d227bc8f39435147a428c583876d0ee63b4478387ed2d524c54b50842903ce07bc5f492ed14f62e647748bfb066e39d4b7a87890f0e1e7472e95231e9e1d746bf87e712fe1fac8a293b52ade381458d95b528e258249c7862d220a200c6d196852c5244740d393a51ec629945ab8a51230638acb51937f256e4584a1f56f5a0465a84b7a873f267d5bd6b7a878d2ab95bd63f690232dea5a8283bcf231fea1e343a0955ca87f4294a1f94cd25aa4ebcaab90771c1a5114609915325522db45bb533f8fda5bd67f485b32de95aa678387ed25da408c3f893b50fce16cca91542f96da3df4a175243a4865aa2b7bd0232dee4cfc83d4f078fda13b478356d9995e32ac67c96d89e0f1fb481185b32a521fac3f792a3238d414682895411b1156feadf8ca719563c1aa4fc0df01c23932b4cd699293e1fb4b29910b08a641fc3f7510ba216530c9c587ed24b21fcc68587e92b121fc4a4f87e71fd254bc82491f319461fba998c7e726621fd2a61d4c32216114ca0a8e330fdd530e229907f0fdd342e885902308a6342a92cd023293e5a643f6965324b21fc43f685b308a651e4a615259810e496421696990fda16cca4f87e71fd2114c99b8df30fda5a64a4f96529be7530c18282a504a21fd46df8ffd1eda357c397962b2db61a4cb4756538b663fa43fa86bd2ae94cde99b949f0fce1fb431985b31b894cde8859513010e4964216949f0fce5a643f686330b66114c6df84f5266e095487b834707ca0c14152841b1ffa342417987f5087e594c6888df32a220cacae28e8b1bce4ff4b705259a93e1f9cb4c87ed0c6616cc7f4969f0fea55d426982a524b25a647f4949f0fda16ccb4f9575054a408c18287e70fea357c3198453298636fcb7552598fe21cbc92c8dbf240e1fba684cd091ff9527ea4f87ee9a17544ca0a90511a15527e811949f2216114c9ac9504a93f49f495187e8aaeb1fd43f384f52ae9442eb4d87eaacdf327464f82572cdd56a63f685b30c623712930d43520455a663f690232d3209441f18441068e114c93095a901560c743f9910b0fd6527c3f48e89286a065c21495e52a5a396491395851c6e013474b80df21e956160909585039a55f2744d0232d32114c9308e890fdd527e3f6902304a20d1c229949f07865b34892526188a65a64128834724c20f0c8cc938922dd4986b4c87e90fce498495087f2a1eb1fbc18490f49cb31fb430f8e589a9f353c9f656998fda5a6481187eb0fe248dc0558dbf0fce18dc8ec90370fd61fb424b878126ea3da481385710f1a16f498551d9a04648dc05884530fd247649425237832e48dc3f6969920461fac3f884532d721f9c24b87ef286a091418482ef07fa59e4b4c96b90fce3afc3f556798fd259e41e493890f024dd481d8cdaad7348dc3f6902308a65ae48ee950106320bfc15882f1217a506c6ca91dea3bb5a6481187ed0fd647740cb87f108820d1c2298e6d0392073c8a593fd22da4d04158911d2ce21e041c38db90242512485e8d89077232d4ad082d91dd939b6b4c9023286a1fac0cb84290fda0d1c220845322960ac49a095851b123644736863124f15ae6b4c96b90fd548deb4c87eb1b0a5ae63f686312d715a662299699193e32949425699a82a114cb4c8c9b25095a66a899023032e048c1f28441068e114ca9790bd1b12)) (q (ReplayFast.packedGroup 6 0x5b7276aced50fed3c367869022ad435a8481150d5868a4e1c86a548fa91e408aa35cd690ce219dca354d699ad24934a354d698fea1e043ae8d690fde46e411d917b1a7e43f481192bf29fa10a43c095190eba1fbc3b08ed11ad235946b58d972d421dccb828631048e514ca428d0d09fe142c2828ca102123e9476990131b9a17e46c354858852514c81c92ef290a345cb5080ab1b12560ca9d8cc91c9a394c9198d9929ee1c8c7678e34a2f745ec3f351b9a87243f481187812a321fbc3ae8d691ad610a4b5087610ee65c14184863120724bbc82491b90fce34fc820903526ba3aa46a686eb0dde37349a9953f2522171427f90289a7f43f43c0875d1aca35ac81192bf08521fbcb5087610ee65c1415882a52872343427f850b0a0a34fc80991bf1b9a04246c385f91da534fe152886b21fa1e043ae8d691aca35ac81187ef2d421d843b9970501560c24a1c91ad1a1a13fc28585051cb60bc48098d3f0dd637347628d86a2ab455415787ed1caa42fc8115155a046455415287ed1caa42fa8aad15520461fb472a90bea2ab0ba481180ab0fea1f9c26987ed0c66440c6ca87f322aa36fc17382dd2a521fbcb61925b2122408c05d8dbf204602ac3f39547021210a405c81b2a1231fa4aa087eb2122537c3f685a31cb6345c2df85e6a1231fa40839023291e0f4c01e8429212207a4769843f2c5a3ffc7f08e57292e32f467a967ead871fd43f384d30fda18cc6ca87f30fe21cbcb1584931cb6345cb61525b8fea1f9cb1584930e5e134c319925b1cb65b0eb6186592539551e3f6861b2a8d4ebe9d790a5a14a510caab90791c19455681193b9217f51e43f64e61833238daa94c2b325595496a9287f509a60f8ca9482b31cc21fa485f95890fd609148aa8d71206a3f0c6a691f32b261a4474c80ab05ba57ac6fc4e99a17e54943fa84d3206a47cc1598d711cc21fa4ac487eb22aa353474c83e32a523e6c3188309048a462c6ce91730ac636bc818828b1c420c7418d80831cfa43e47788f9ea317549412287f509a60acc7e190bf1cc21fa4ac487eb1ae245546a69593206a1a448f983e32a5218c48c58d8f21663f1aa94d5251cc21fa485f95892a52168c2d787f505661fac3188309048a36fc6ba8d850c0a4e5ca9a87e709a64c946e88d410fea1fa4ac487e709a63e6c3f586310b2245cc92f83e3237640d43ab91f31f9a36bc08a938d250d35068dd94ff22aa38d46a68d411e06532a943c4291da554a6a948e610fd242fcac487eb250e185c3108ff12a4a42fc3fa8e610fd256243f58245061254a46c29397250e188430b87e71b7e0acc318925f23764974a7f4ff1aa4a42fc3fa8e610fd256243f58245061236149cb87e71b7e0acc31891bb29fe38d492e94caa377396c3fa5529a17e39843f495890fd618c46e25525a17e3984a928e550fd256243f58dbf2a5154963fa8e55048a42fca928e610fd256243f58631061246ec3ac8ff10fce4e5c6c28dc49fe3497c3fa8ff12996341a85fce610fe60a9415382a905461fb485f8d8906964c4c3f58e5506120914318959b272e36146e2559b9caa3fa43f3959b1c1654a285fc0b1217e1fac31887e90c3e470285fc051217d398673090ef0fea1fb474787f50d6639846808e49056251d2724c7f521de3924acd4e8f8fe60a941548e492b3539863fa8e6107923a3c3598e611b921fac8c2803d079209140f48111254e0abc71b82b12712565c91e91451a894a9e122830924fa4e5c3f38e5b1b921fac3f68e55254e3da2747c7f322d23a3c74682a91c4e41fc0838f551f69398693e8309048a326c64f96dd0162565c13b82f0a54f382cacd4dc3940a1faca898a3d1b8550d6a1a9022a0f341e49c392a69bdb4e1c3fb84531bd93b9e9c38ee69c9f4e1c6f651b5a36a1fdab29d6530fed341e68387f6ac17582c3fb510da70e4432ad4d5a90fed39a673487f69fd33fa43fb5109a2121fda844d387211136de9c38db6a8874e1ca21525ba70e496a8d8d1b10fed4e0e9c187f6a69f4e1c9a755cfab9e1fda9ecd3d90fed340e68187f6a7b74e1c9ed569bad361fda98ad3150fed42469c39090ac27584c3fb531fa70e4c7aae8d5d10fed57e69c395f89c8716cc3fb5563a70e558a986d30d0fed3a669c38e98aa4b54943fb4e79a70e39e2a69d38729a5345e9c3925a9d1b4e1c7465347a68e1fda705ce0b0fed3b7e9c38edea5934b243fb520fa41e1fda8fad38723e947068e087f6a3b7476c3fb4f559eaa1fda73fd3871cfd3a869c38ea0a0734e1c81c4e498f7e1fda819c73f0fed5b7e35c87f6a7671e843fb507f8b521fdab07c5bd0fed3b2635a87f69fa31cdc3fb51378e821fda773c7f708a6091418487ed0fe23b9c89b83c9007a3f441a38ec91cf2534c3fa87eb0fe618c4b0787ed1d921fac318834708a644dc83f81e9007a0f247cd82450612327464f80b102864eccb6f961d05e236c43c090331c920f8468b818f1c86393c73096d302b5583eb0787eb03d24e2471b87811a8a430ab07d5052c1e0bba773c7f50fee114c3f88ee70fd24d643fb8429263d4d663fb82b308a639e43f987ed26b245fc8b84ded9bda1fdab07cdbf22253b9e3978ee72c1d50bea1787f49a9f1f9c2648d4f0bcd4e1e9c387ee9b8f371c31987e7063a02ac02994bea70f1fb42d99023286a4e1c78396992046) (ReplayFast.packedGroup 6 0x2d5c70b82a52b5a4d3ca2382cb05a64a7a86cd46b0fd55566b1a87e92d42187c72a8fe91e2640cc89b9558a42f02ac81150d5866e02c48aa90432ac54ba6152830525d24354ab652e1ac6a50943f44e1ba5de41229d7cbe9275d58d6b1a87e71c361fba8b0d4ef22c14d8630f9360ac6b1fd4b50963508764b842149634a5c34b1c9705635a0461fbc1849023286a07a404187ef007a58d4088921721b24ee405e8633252a187c9e64e1ba04600f40f483091c35374e6e996a722aa3db2a47c7e90222408c0f4948f066e1fbca1a8309238e00f41e987eb1fc24534041932b279608ec0c4818721ce33ac14496f0a657408c3f481e9286a1fbc8e387eb229a020c0438d170fda18c44f891e7147a428c01e811107a63f845018b0726562944214951f173229ec19b8e750fe22c6c3c094fd232a2fa4b03904f1b9659a478a95c71c564e549e9947112fe2db45fd94691d664222995cd1714a21fa4088902303d227c48f3951f173229ec3f696a124e64cac3f78b07286a58dc18491c7007a0f4cb578a3d16ae1fac50190e71fc23de48a69517198e571c04190c120ce51c49008e2b2962478c70194472b16385c69e96e5299a42645fd942e99d71fa41e9803d19d54cae93990230fd204440f484290fde50d499583092c8200f41e993b91fc249b467a939eaa3f4a8c6db951f087e46b43f8926125461fa4a47902303d250e49cf87ef061200f411d938d21cd50e6a1c87eaaa3f408c95187e903d210a419b90390fde58d4a8f51ad8fda5a848d687f4aa3f408c9dc94532872547c01996929b6f408c8e387eea2c34584a6d542fa85e36da9d7ce75275d545ea8b9468a16f544c85b87eaad435a847f4912d0fd2408c3f68d0d1caa476c99d8e250fdd5a86b5087eea62f4c5c8525235a06644dc91a8ef8a25b408c8968de9286a07a43f980870fde0c3c01e81110432468c9e48437036246f467294669bd3408c3f98de90fe61fbc8968fd10fe2042c81181e921be487c6814fd1a25a408c0f487ef007a3f443f596190fe60a94a1a8cb920461fbc6c1819b1fa21fac3f992192c9210b489681e9010e0c3c01e8ffd1a12440c8df80bd1d7644f265cd4350fe645a48114fd1a87250d481191690fe544b681194350fe644b490c87ef1fa232e47118e249fa3408ca1a87f3225a48643f79649085a3f443f581e9010e0c3c01e82a522063ff405e943919e24c14662814d248d44b67e8969b0fd53f4609d87ef027a5acc81154b194f64dfa77ccef929623f44896947920ba408cb7f87f10fde50d4b678ed726663b249a3958d2dfe1fc4a3c912d204650d4b678ed726663b2421d8f8527723fa47da4f85907e4d1cb7f87f1204651e43f79435225a5b3c76b933304763e148d2807d1b1a3b846ce811b22b236b47e8842f086610dc21d8ec920461fbca5894792dfe4bbc2228fb724061fd48198d4b234e38d4714900d0e0635cc89d8df71bd545668ac90f106b60d5c927558dab1a4ee480b8dc50c42185cad480831b1a49fc87796131f661d7c6bd8d790eda38ec95587f4a34f1fc411d91a708fa1f9c6da831d01563d7c74b8f871cad4d1e81187ef238e4d1c3f554b1a96250d4b7f87f1204651e47e887ef225a5b3c33d86791a963b6c38595a90106363493f90ef294952c633d86791a961c2c21d8fe91f6956a68118ed70362043cad453338fe6021c9998f8529621fa27e8d05d1fa24f64b7f9479225a1fc481192ed2ac94f663f493d90ee24bd433c8d4b1d8555963f7803d04765b3cb1b95650fe64ee49eb52eda0ba408c9768edb03d246c4b0787e925ca4f62896d4352dfe1fc489690ef2dee51e4811833921de32bc6588cab0fe21fbc11d8309042a0a1c8d58f612ae2439c8e2831706365bec1ab83cf06b23e2c77e93430e0a4d2a896c7f5225a0e44b7f87f1043e32bc658947920ba408cab095f70fd64514b7b8fd1226e40cc3f793cb04760c241438feb270a439c6fd8ed11f161d8433d870725ca352c7f487e90fea367c6578cb1195636ec7e191d5098e04546a68fceab5356a46e387eaa8f3408c72a932b28f239547f48ec91f6a10ec78990ef216a39a493f87ee9cd351e438b94791cd2408cb2980ab2dfe1fc418e87f51caa3fa47648fb52766504c82e8fbd0fea3fa472a94791e2644dc7648fb527064abc36792549f7b1c3c7de920f0fd53ef63908fbd19fa38f489493ce9cd31fd47f48e551e2644dc7648fb50e0e39a492a84d10d9e4b22907d20f0fe2014c6ed80e12abe1fbaa3cd4792046395499554798fde5bfc3f887f31caa3fa481194791daa0c1471282192ca60b7c99d91bd22121fc411d83ef1aa238bc029920f2b7e336406e5109a2121faa82ed5a90fd61fbc1e096ff0fe2408c93e87e92b121fcc82e960b25ae598c7c84dc79caa371c6e2560badfe1fc493e87e92b121fcc81196531caa582caf98dc71b895bfeb7f87f4a47b1fa40f4810524794cae3f791c726555bfe72a912d2dfe1fbc8d687f321be3b0c3f4568fad1e3ff2a82c45320465024a8293b51cc23b9a650cca1054a10b422981991dbd4f8e811951327c650748285649993e3294b244cf58296052467a8f88a9b7536c9c3950eac0f581c8114ceb99d61fa2823d0470fd95506aa0961a9a3b34746924e699fd239a29b0d3610fd93ede2208fb69dcf3b9c81156dd84ae))) (q (q (ReplayFast.packedGroup 6 0x28f4aac8a7b20461fd471594f10fda1fc49bf94f1066e10a481c87f10fda51ac97787f129e25a846e1897f1d96411a9bfd46b0fd538ae3f489f11b6e59a40f4811123ce1fac5018e2b214618c47be937f229251746b094690fde25fc7c183d31e2a4f4a6e1cdc3140a49cc73a8bfb17d2345c5289435147a29ecb638e2b0fde3df46c093e319c149ce3f694f1066e10a468b87f12d421f9c939903925de444c76587eb208e36da939c7e70fda4ee431992789efb53c4b5087f51efa2db43f8927316ae50d451e87ed2a3e2e6453d93952b6a55cca3892b71e764c5aa78cd170fde53c43f590232c9253c43f584530fda562477391912772066ca8295410fce4d843f456498fe65924152966f0fe24384a298decab13091422987ed20465624b6b87e9247a440c9cd90db1c7153c622987f529e250dc9dc8e5aa9e353c4811940b0fce1fbc95c93b525461fa2a05d40b29e2408c3f684530fea48a49dc87ef22aa0c24a3e9524a45353c48119229209a0c243f7504d84a2408c82694b6a4531fb43fa92291b72357ca0591552a52347426994f104a20f8c22983471e1a408ca7f902306121fbaa7fd4ff260e38d481a94bb24260ffca9287eea8171fd43f68d1d09a653c412884531e1a18c4811940b1e12114c9dc8e4e9e133c24a789023209a561a784cf091c5a55d49988dbf22321fba786c4530fe60a9478692ef1d413c36a7887f31e1a1f9c3fa87ed1a3a114c12884d3054a408ca058f0b09163c24182842d010e3ff473c93b91abe3b047e1925725d13c2e3f6863120463c2c6e99334a9e353c48c88e6b2a0a1fba735c7f11cd61fd2889c7f50fce444c68e8ecb264953c681187f50fe253c41a392730fe61fb431884530fde091477393b90332066c7dc927d0f0238e46c88c9f2dba050cb0e8f5f1b6242ecb4e8e650aca4c727dcc7ef1dce4ee43f686310fd2187c7dc54f19b7e53c26e9cdbf105a374ab34c9f123ce1fa450187eb2cd24504b3a52738fde408c3f6966f2a3e0a949398c9b193a327cb1b9666a4e749ccb1bc7ed2c6e437a939d66f0fda49ccb7c87eb0f02547c1529023060a4f6c9f38d971e321fd286fc7ed2cde49ccb7c87eb21be51ac3f452738fda0904123927327b559be8c88453054a408c182966f19424f9c12a833d2bf132863f382a508a6408cb3783050fda10b40438ca123ea4bbc830931f0fea4ee40cd90f70c6641042698d5f2cd657d46df96db1a9e363cb1386572d1d5be615290232df2464422983472cde4434b0b8ca52bf15be6b7c951f054a408c87896372255329610787f106a6090c6528c9f0612114c8c88e3727ce402c73f87e723e64bbc82456f9aa3e55648118087085a0a941848219066e43c4b7c912b05ea3444227844b2dfa4edc6879271223a00e4a99563788a6408c939963723021fa2b7ec45307a61fa48c096fd160e49cc3fa82a520460c3c5b6845307a61fa4a1a8d1728d628143f58be9089e112caac80872df23e4c5288a3d13de0f2ca8f8a7b084e39d493f90f11e360bd46888f3117f6479c85196692b6a51c4715937f1c06420c8f18b9922c2536c58d96e5276a3c827c9cf9326f61faa939d435147a2c1c229951f17325564225844f20460c3c04382a52df229ec939823b0482091c58d945322d21fa44f78d6923ce1fac5028dc326f659a4ada939528e24d2412d861f16622fec9488e752a2e1fd45b68d6122c246045f4534984762c6c53d9435147a49cc2298d1720460904123945322d21fa46b48dc3140a27bc8f3830f010e0a94b7c844b089e55643f5937b2cd256d4a38939514a238ac5fd87f516da460419b8e75286a28f4583951f1732556453d842704322fa49a48f1b0c3e458494895171b015b5e1a983e92dae56243f656d7adae1fa2765cecb0fe943c681191c72ab25a8405880af015643c4770902301561f9c05880af21e236fc6549023015602c405790f12d4251dc7214ca98fe20fbc11d8049051a32a46de82e305ba558c8da4ee19dc23b441f787f128ee4c549c24ed1a04602ac3f380b1015e43c4b508ed12aaa363408c838521a20e1a6c6d02301561f9c05880af21e236fcaac96a11b1a390c3fa91552c56124c8df8d950212475485d9084aaab3b4481180b1015e43c43f89555021e0464656951304420e12a89c10f0fe208ec81180ab0fce02c405790f11b7e0c24a898e4328a640e4a6990d50c6610fc2258f9f235e484405b90e6aaab547c3f8823b204602c405790f106125564aaa8d8d05c60b7410f90432ada047c1c254778fce36fc21487f52c5618cca3b87f5277216c42d79039265e386a868d1f31c3546fe8df90d09da3408c05587e71b7e10a48da53858fde5a849c28ed125ce464c89b8ee928021fd29c2cdb70fde21041f683df2ab24e146c6810f26d232b421d842f0866508498683ed07be5a8481187e7242e57448fe83191bb63d7c72a8fe91f7e3ed48ed96df2b9d390e72191db1a1a36da721d6a11c863fa4789551fad42547c91a8ec9294943468688d28aab35564a8f92e12ab2408c3f396350fe24ed43f75635aab258d43f490d90fde58d44f791e725c225fc70294f30fd242dc51e95b52ab229eca3890832386345c5288e2b26fe4bc45fd90230fce2db45cc808325364ed41848b1b1ede53bc8c08be928d64adc50293af28d24b548998f3b2882) (ReplayFast.packedGroup 3 0x3bc48ed9290a4f31fb472a87eb0c6249e289bd1371e2540663f686331caa139430f90189b0b3614a7851f982120d048fc54f1a9e23be289bd4f1226d40cea7890329fd353c47f45009a9e24022b4dd4f12d354ab6a7892aca3b753c48ed4f13a9e23c4a72ad4f11ca94b1e96394f1a9e2523ca789023286a1fbc3f6951f276a50943f354358fde50d43f59181238e408aa1ad4f1286a4e743f851818fe253c48c09435a86a345c9dc87ed29e21fc4a3587eb1b864d844bf5435a86a28f44f891e7214636dc68b966d1cea2fec5f487f10fda53c4aac87f52cd23df268bc7ed29e239d419b8bfb286a2fa468b8a510fe2)) (q (ReplayFast.packedGroup 2 0x39547f496a120461fbab50d6a1226e3c4c819955ca047408c3f68e551fd2406480492ad0fea0c1404392c72bf5406681190190fce1fb46c280ab1caa3fa421b93fd0fde09141e0821924f250248fc8f772d660c8478990ef06da3d2481187ed20321fbc93c87e701560c14a0491f92d6639547f48f13010e) (ReplayFast.packedGroup 0 0x5a6cb508db70fd55a863f696a10fe639547f491371e2640ccaae56a18fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000080040020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000080040020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000080040020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 183, 204, 230, 235, 250] 0x4000840000010000080040020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
