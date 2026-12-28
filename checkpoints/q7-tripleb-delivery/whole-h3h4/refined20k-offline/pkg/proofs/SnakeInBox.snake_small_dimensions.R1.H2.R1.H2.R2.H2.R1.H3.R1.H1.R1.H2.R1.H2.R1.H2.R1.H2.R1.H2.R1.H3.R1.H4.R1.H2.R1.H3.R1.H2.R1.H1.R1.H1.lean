import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x160eba572))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12f82e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3946686d)) (.fork (leaf 0xf21d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1da1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4346)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10960b414)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeedd63aa)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb6d66234)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x121e3c272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61bc3686b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xced96242)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1378be)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d8aa)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12964b276)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xee1cc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1288a0)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x20230440841)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xbbd702de)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643484)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04262)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11de34270)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5b036)) (.fork (leaf 0x19a2744680d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f2fc)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d653278)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235464859)) (.fork (leaf 0xd219c32849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfedf63ea)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe3dc037e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x117197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd0d9a244)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11be3026e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12681c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x87)) (.fork (leaf 0x19a2744888d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13c8c8)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668c5)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x117e2826c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb024a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x19623c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13b846)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1941a825)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb4d62234)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11fe38270)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe0dba24c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x111e1c436)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf03de)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfe5f525e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe35bf37c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124818)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c416)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x134838)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x85)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf7de825a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x130830)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11762726c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12589a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xda19426845)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15623445883) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbcd722e2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126645274)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106605262)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x20220438841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a8a4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11a804)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11ee36270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b924c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422744d895) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11161b434)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6704e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13d84a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c1380)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x115623444)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x124e42274)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c244)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1318b2)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x138840)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x144681286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdedb624c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110619430)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc2d7e23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12c651278)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a432849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcdd94242)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd3f8)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x118e2a26c)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14266)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1962ac45883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11d88a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x108e0a264)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee5d5254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb5d64234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1398c2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744d895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11361f26a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfcdf225c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13065927a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc758730c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12f8ae)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d432855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd65a5348)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c264)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11b806)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12263d272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcf597242)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x13a2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff260)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615428)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5)) (.fork (leaf 0x19a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf75e725a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc05792f0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x129e4c276)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16228448889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12581a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xba15426845)) (.fork (leaf 0x1722844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181f7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbc5712e0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04406)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a824)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11e635270)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc39853) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b268)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12de54278)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xff5f725e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11562326a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xe21b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15226444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11c63126e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12689c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619268)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12be50278)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xcd593242)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xda1341680d)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1025fd260)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdbdb035e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1328b4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb5563234)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x139842)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744d895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13583a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfc5f13e0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12fe5827a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc8589310)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11318f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfedf625e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc024e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2744a88d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3a4728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124898)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61b43582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x122894)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x103e00260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11b62f26e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1348b8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf85e925a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x15222414809)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c698b3)) (.fork (leaf 0xfe1dc33857) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdb5af24a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea1942a845)) (.fork (leaf 0x13e2744d893) (leaf 0x152874))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbd5732e4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126e46274)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220430841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb4561234)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b9370)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13d8ca)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 2 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0x128820)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba56d236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c336)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105603262)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f841) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1388c0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdf5b724c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x15a2744680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e8ac)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12ce52278)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xce595242)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14426)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023846c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d53a8)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12163b272)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23cc3068769047212aa263c821105223dc1808388898b1ca4458885c898726142614283850623da261c8f30b920b043a1871d0ecd0ffe1ff895b080113063e482c085ab23d416a895905a10b5616a88f4820f041c2ea88f8897f1d0c38d8766897b23ac40c85650b1512ee1dc8432897323e41e983db0132102416144b791de045422f832888ff0a9423f44b591e2233434a44b3822a0fe2258c8b7113512be1ab8353058512b60be88ee89571e443c582c4894323cc27587910ed512762c788ea892b1ff424a428385061f6424ac801058912162c988ea88ff0a7415e4477929a19ea141c8f70faa0a0c3ec447186160c2415e42e185b60b84161446f9b0e365a1bcc379178d11ae1bc8bc488d30de45e1446786f22f0222dc379177d05560aa8adc889b055456d444382aa2b6221bc15515ad10c60aa8ad486330c64567442d86322b32215c319159510a618c8ac8884b0c64563431d863a2ac2210c31d155d0fde18e8aac87d70c7455543e9863a2aa21f3c35f149d0f961af8a4c87a30d7c52543cf86be29221e6c32514590cae1958a1c876f0cac50d433d867a283a1b3c33d14190c7e4ff8367063e27c21dac36713d90ece474850080af239c02b426384c61cbc47c43b1916e14c433d43af811a0eb61d280ce872b0c4415e439391ea11741c6c27905990e0616585290f7214821bccbbb00022ef21a7c6a30d4a1a9c35482c50f521eac484432982f223ba193c0cf0052035215fc8f3057e011c1634323944a289c03dc53300f623da18ecaa505a62a9a18ccac3158a045e08b88ee862f2acc49b8ab482ab2b4416e8ad2816f02dc53d400b80162a2c53d82ff00160d741af8a8b02aa28fc5278a6100162a345348a7485ff294c4968a5482ab29ec51a8929146d002e1bc815506be29441ae8a43069e28cc1958a2306320c5c18e8323064e0bfc0058d951b2626ca005c00b13810bfe17f89ce864f0c9c4ec43238646279a18ec31d13ed0c5e18b8a0686330ca450a415586be0d74192832b067a29945338a5314aa293c51f8a41146a28bc50e8a0f07020c7c18c89ef13e227ac4ef815513b90e064ff80bd13f10de65348a7886cf0d9c4ed82c913b90d9e18c89de86bf291416b8a4686bb0c941a78a30864b0d741af8325063e0c645008a0313f627bc4f889eb13be053c4ee435f867a28421aec32b143d0d3e1a7833d0652284a1a7c32b14410cf6504800314150cae50b82cb14310ca618b832514090c5e18e831713e90c76191831d13c90c8e193832313ad0c9e19383291b2636444d84329801626fa193c2ff13990c9618b831f13e50c5e18e831713c50c76191831d13a90c8e19183251b22363c4d74325801626f2191c2ff13950c7e18b831913c10c5e18e831713a50c7618e831f1b1e36344d6431f801626ea18ec2ff13910c6618b89d106320c746c58d8913510c7600589b686330bfc4e24317862e0c646c68d8b13550c6600589b8862f271c17fc8e71385002e47189b4801300244ba800a85fb00244b9800a85f300244b8800a85e300244b7800a85bf00244b4800a800f00244a8800a800b001448c800685bb001448b800685af001448a800680070014489800680030004488800285a700044878002859700044868002859300044858002858b23a447289048587239c4718902858323944748900857b238c47388fe8577237c005429991ba002a149c8d500150a3e447800a851b20fc005428b8e82001a144c73f000d0a1e39e8006850b1cec00342838e72001a140c737000d09fe38a800284fb1c4c001424b8e1e000a124c70d0005091e384800a84871c1c00542418e0a002a11fc5ed000d08e62f58006846717a4003422b8bce001a113c5e5000d08962f180068433178400342178bbe001a10ac5c10005080e2df800283fb16f400141e58b76000a0f0c555000d07762a9800683af153c00341d58a9a001a0e1c54b000d06e628e8002835b146c00141ab8a2e001a0d4c513000d069e2888006834b143c00341a38a1a001a0cfc50b000d05de284800682eb1374001416389b2000a0acc4d70005055e26a800282ab134c001414f89a2000a0a6c007099e001209fc007099a001209ec00709960012096c00709920012095c007098e0012094c007098a0012093c00309860002092c00309820002091c003097e0002090c003097a000208fc0030976000208ec0030972000208dc0090966002a08cc46b001103fe233800881e70ecc00440f187620022077c3af001103b61d6800881d70a3c00240dd851a001206dc28b0009032e1448004818b0a1c00240bf850a001205ac283000902b61408004814709fc00240a184fa001204fc249000102761218008813704ac0024099824e001204bc1210009025608e8004812703cc000409181e20002038c0ef000101be076800080db03ac000406b81420012034c09d0009019e04d800480cb02640024063812e0012030c0930009017e048800480bb01bc002405b80da001202ac06b0009011e0348004805f019c002402d80ca0012015c061000900a602f8004804f01740024025805e0002011c02d000100860158000803f00a4000401d804e000200dc025000100660028023000d005e0028021000d0056002801f000d004e002801d000d0046002801b000d003e0028019000d003600080110005) (ReplayFast.packedGroup 6 0x8f4477846500a20ca21aec11111dd0d4645788a912110c9647c825f09120f4a18ec7ff0ff6242218cc8f10a8a12d211ec23d11dd0c5e1b9880311ed0bce2328580820f0b2426f4105820a041c47641558f721ed416040d981a6249c06c40b786aa0d4448340b3985e0bcc618400b862e179c0aa831906562b0418e83e5079a002c192835d06be2a845478aa314a629a40598a551522289c2ba88ea816728b452080b714a62a3c0598a34816f293c51e8a4d14c629d405b8a86879b0f3452e8a6914e50f9653483e514ea2a240058aa28bcf050c575431795fe2bf42f38aed062e2bba2f3c32b157a10b4226842182862ba2195c4210bce0f44544832b07ca29da2f3ca9f07a22a0c53d8a9d152224c454743d1865629a4539433d863e2962195c31f079a297a18fc3d10bce17a4195833d0bca0c7a2f4c3231455179e2ea8a3a8bcb27e402989fa8bc72eb40038bae8bc32f9c0028be889ef2fd427b8bf505462fda27bc8f309ee2fd41578bf689ef23d43a48bf688fb32ec1d48cb888a3114423e88f91a622204697445191e6114423e88f91a5e220c698445191da34bc2288d3088fb34bc2208d3088f311e46ac847d1aad11e647c84f71ab211e46ab44f789ee23f21f3cd7705fa35e2004cd7f001236021f2c3cd14c60f9c2ea835d147d0f361f285e106460f322f0c5d514790c8e19188ea82872b7c0a18adf0bf22b820a1c8ed15c2050c47d427b97b609ec5ec41ef83de23c22efc8f9077212e22eec8ef08be176425785db8216061c0c045d991de062c02284ac8baf2d941098b668bab28d40478a368b8b2a3c54885b10b5a0b122e0cc29187a30fc6178c311846258c60c45bf80ee01ca0bec8f30e9a2064271876682f323bc0bc809502f916f616282d7058516ee479881911e613b43a587668b5f23f44598661114116ae391876e85371a9c35284aa84ab000414d8255049916a63de85270a41104e68784131a2116963e988f68b270bec17a82c28b230214161458f91fa22644d188a0872b0c341ca41f983f223c223cc4790b0f11f447c40ad868602b41a4458184f20fe22bfc61111d911f645a847d11f915f62d182c4858f06c40d982bc81bb23cc16382bf11f20f6c1e980dd01320b0a2bdc8ed026e23b407e818702d915e60d9807280a7014c47745778812102c161444588721114483456f8f4e1eb4162456b91ee1ca440a87b71162158e3ea88f68aaf217447c455583fe07da2a9c20105851546404880b05890a36123828d1211110622088fa8157022405580d48a9f09c4204854d880624f41fe450f8b6616d448444f58a4e162a268c6570cb62422051c8ef11ea143c23184fb059a05e405184c1812a0b0a019c7cb098100b62fa86750d89008646684b711e1007600e88fd094e23ea00fc74b0581007600e803311da23ac017801f00361b6c27a84d111e1007600e801b005a0e8406b802089ef355c6ac84f7117223da28cc45d0a31152e378866f0d9114ee22e84328a731b6c3624537900e2014162453589120cba299c93b02fd13d62ac86f10cde13d4364421d8ab2087436444fd89fa23ca291c4ab0ed10b4616888f48a3f2c6c598451d96ca08145b3451b9072204228cc27905b1145e3ee88f684fb23cc124827d0ecd136646384d883af23ac0ee81d70b1114564778183127a12b2115c22b11d9144e47888ed042e08ac34e45118bea14362e485c28a17350c1788d4489ab31fc1ac8c8089a323bc08a817f08be23ea267c2c50e461f72264c8c71196132a229cc5318cd07b666382df1991031e6b1850c806f1ca447c402191f6008425388fc806b23cc3b4878b099e1322010c8fb005e00cc00f802d003a006c01b82c9000600840238035124e23bc063845303da1bec3788183022a23c20f6c4a911da23ac36d85590d9219bc47888ef0a1607b422f817e88a7034c47788ed11d608d436d823d124a23c433788fb0a1e08ec117808f11e61b2436585650aba17d416084a3094e13442be845308be12ea268c8f311da23bc11a823d11d61b6c478866f0d9617d4364855d05821d0c47d84d509a2131c2c4845f03ba12ec26482f90e32133a245c5650d91114e47982f9097e0924125871f0e3a23dc44d88f90602122c1c4833107160d54229450f91ea118c1684219843235b2286c2191ad513fe27f88f68a171b2433784b711e10996132872d11f114264768611044e183a115c2390456183210bc21711d914062ab852088a7114c48344ff8666255c19a44fd858a12ac3a187190ed513ee47784630959114e1788452881b343c2068d1088a710d4202845308d913de6ab848b1ab10be64798767133e1d9210ccd6705f235a210bc2170432183227ac4a911f5137633b86750581134e3e384d289b723cc3c788790ed113664658908818f031c47d44d7811a23c2263c819098d031e063802f003e006c26ac11711de117c0bf44d38f8a0b020c1c18311dd1346478869f132a1a5a267c1dd04560b12265c78d0f1e242225fc4bf11e5031e477808f11d601ec01988ed006a23cc0238037003e008400d801d0592133c4928235047a031c47886db097a129c47e866f0d3e117c16a86c90d9615742fa82c10e86131c2c481dd09761da426584c8899f23bc017801f0036117c25644cd91d61b6c25e44cb845612aa25dc87f110e12ec47c44c991da)) (q (ReplayFast.packedGroup 6 0x308213dc27b076e10a422d8bd084f709ec60543b78a220edc3288b968a23142c3278b808a17141c3268b6c8a0f12ec2f28b56897712ec2ea8b40897710c42d48b32886310942188b1c884b050c2128b0882870fa40a18af4879b051c09b814b079a23b217dc4bb11f50bd617d87990f420bd42de45018f8e1494165866b0a821402282c2d3108a19d428842fd8dca0bf440f88851182236a23cc7030a9111be446850687572364282436791ae1ae202cc3ab00b10c7e18f8a7f06ce142c54b43e9863e0fa42378a8088a3114423c46a188a21a8234ec69d0d411c3e6868d1e8e1b342c68f470b9a1a3472384cd0b1a391c1e6718cf88e0b338c67b4701994a11aa37fcc7d19251bf663d8c928df731f464846f998f6324237bcc5318d11bd66158c408ddf30b462046ed985a310a373c44318290de65c583788dbf2e341bc46cd96c62dda35ecb6116ed1aee5b18b78889b2ce45a5400b80162ca2216c00b164d0c7e216831f14b510b652b8a70801335bc00444219ade35ca17fc2ff16210ed617f8b0e80170bfc0058b1286570ed457b42ff8d761084226842d05fe0cac55f46bb876a2bea356c3b515f100266b880088433359410c44799aaa11e2350cd5308f117ce6a885f28d3f353c2f944519a5a114234ecd2b08a115e669485788d37349c2bc45559a4a155234ccd230aa91a5e674847d8d2a3362235ccb708d511a665a846883db32cc0f6847d198107b60f68cce8d2b1a4c34a8cad08fa32f234ac1ed19951a4e64b869199061a1e636866998b2196e62486579866178e60e85e184f6301a221cbd7088510de5ea843688572f4c21544f7979e10a213dc45b09ee17845e6827b17b917862f08bea89ef13dc5fc4379973a0de21f5cb9b07d50f3e5cc83ce8aeb2e541db445b8ca2116c2f18b930aea2e8a2f1c5e3176119465be864f96d219365a985e5967a175659785a9963210c6582842582862bc21f4ca9506cd050e28581430862109455b8a9307d1050e0a18ae28a1729f4237ca5714d90c8e4f5832287cf27a4191400988de00241f38d7c801300246c2446f88de142c1f38d7a8a1700246c144518a1635042288d368a17142c6a545798af234fc2288d348af3142c6a445558aaa34f42288d328aab142c6a3446b88d611f4662446b83da334a234c46908fa330a234c1ed19a1119e233847d197d119e0f68ccc8887110c233827b17c9119e2f08bf2888713dc6004437886e110c13d8be2888717845f8443789ee2ffa215c42b086e09ec5f044378bc22fba215c4f717f910a6214842b04f62f7a215c5e117d910a627b8bfa86f30de42148575175510a62f18bb887d711ac1f5857517510fae2f18bb6879f11a41e78575174d0f3e2f18bb4876f119c1db857517490ede2f18bb2876b0ed422182ff157610aa1dac14315cd0d9e1b3843708520fac55c436782862b92191c3cf0baa0c8c1db8367076a1792277c4ef11d5118669c84611a750efe42285cb0cd2091201ac1dd0069087611e821c821f0b2c043857881eb0b4c0a2810f01e903e616983bf01f203d2286c2cb0b5113d6169850c80e70b2c0458072896723c4084855488db23ac2ae84f488ab0b2c280440f919a233c25988f085e323f4459884311350b9e22a82f1081e0b9c23645bf8692256c1a5458d814e0b2c0448307037616fa1a3c34d124e0d1a0b5c8eb0b1a25f4242416991da05a4499816a814b0b5c052464b8d3223c2324c69b11e1191e34b88f08c2f185c476432f865e23da322c0010e2d190e42f88f88b17162c47545898b1223aa320c58d11d518fe3eb88f6849b00041264547811e23a42a3463d8ede23ca31dc76d11e518e63c388f487a70f4c47c463785a603d2196c32d11ed0cc619888f686670ccc47b4337866e23da19ac33511ed17be16e85ee8b870b2c0394031859200c20bfc17f11dd0a46002829087b70f6c47c43d787ae23e21eac3d511f10f661ec88f8825f0b74097417b82f623ba0b7c16f11d905960b288ec82db05b44764433886623ea122c2d30b8507ce0f988f083eb07d447841f183e223c2003c007048907de0fb88f0859f0b3c47a463590c623e2309c61311d9183630688ec8c2b185447646338eca23ca307c60f11d918c643288f88c5f1d9c479462d85fa236a315c76b11e50b3616688f48c53227447e4627914223f2312c89911f917c642d88f88a43228c47e4415913e23f21fbc89b11f90f461658520867b103c20a890685ff0fdc47582ff153229a45478a911536169c53d8a7f14de0cf4529856714a90bfe2f883d114f629a453782ff067914de63f8537190100b636d802c82cf059c47642b185520ac415e4623893204541794621815e02a415e461f91d61b5c298849c8c3b23bc0a2810f0651186e4778109030e060a308c2370096033a19cc301095e0ce2262c4c511f117fe1e182bc8bfb016c16145fb91f6258421945e58bca27f21e8c3d1150511e623c8d5c8be711e46ad45f187a22a12191c323145117562ea8a388bdb23c4046823703dd17ae3b488f285c730bc1718c308bd30b2c18585be8bcf2d943558b668b3b31fc4018c80875308f41d4859d01a116ae19382c28b0300141614575974208f45cf44df96e62dd45b28b6716b2253c5a844b5985e1e4c61843e58d2a23c21e6c6d50d890dce25585ab058906060c088ee86bf) (q (ReplayFast.packedGroup 6 0x1fec39547af91f20b0433587ae907b011441bc2370651133647584ed099920ce03c83329063034c03080ce905f306447a8c3918760a1e25a8c050bc9069e31e81a7050e0b12415c3a50b4302341a1457d8b4215f22b6c25f11f10c9618182770dc903ae07582c2839b23e421e8324839707340e583d289f315b42fb84f9020d0cb647b832d12ca0cba413c8ef0216061c0bf433d85ba0b1204ac3f90806025419e47a9903a209c484463f91ee22dc3d4451791ee145c31f432b87ce2c0c47788ed15de1db41958b0b163d11f63ec8461007a101c1f3847c8e031f64380469986461a62233c3e708c21f6401e840708ce34120f6c7d903d91ab61f386ac89ef101c27b442b880e10aa285c3e7007a142c5c24437880e10da373c4070dcd0ed61f383b490530f9c19542ff87ce0bfa1dbc3e7080e00f41db427b807a0f9c203827a8bab0f9c01e85d48a0f0f9c01e8506885300f41f384070852312a0a1c03d07ce050a412c03d07ce142c5bf443187ce00f4218442587ce00f421243e987ce00f41f4431f87ce00f418f44bb87ce00f425d8b5a889b002c226445b87ce101c01e845a8d3b0c8c34e445186461142350c3230d4115e619185788d370c8c34d470788c21c1a382c4610e0911a63ec846888d71f64653846a9047118466f481b88c23382407c55d0ac20b02132c8270c59098e131826511ed18de089863682cf0af41ca8277068500be0b3802f02d9203647b82c1100e1c6c2b146b58a3a2dca359c6b50d660b12026c3a501aa034c044804d0579201e3dd87bd0581201622f81110651200e4768617130a15fa400c17b128a060a17acc2f05ea30c23ffcb6504222d9a3fec8fd0cde233431247fb8cde23c22d3ca910b4e2a3a3bec8f718ae13543be47f991e2126408a81f08fef19bc2a586f113161b0a216c66b085a0b023facd1b19f6340a3f7c6e30c1d1fb601e83e708622c0a3f4c83110211f9e47d8447026e10ca3f2c11503011f7660d88f5187a30fc3edc2e318461f4e6018c0c8e7f086434f80c70fa91cee3a18747058110b647c88b10e42155a005c3e7085a1cec58084ef0fa6002a39dc3b5001513be3b68aec88c323ec66a83cb19ad0f9e559810515690c8e23088fa807b00f419184ef07cd00f6476803d064623ac27883e6807b23cc1f3803d0645101e20388f70e761cfc47947d9995632a43ebc39711d51f566ba80088fa70cac17f42d5895615bc16a47c388ba0fe2021c043003a00c23dfc87310e20b12076c0ef01da0d223dac27106a60d1a3d7c71d0aad1eb613c839f069914be29788f08f57233424d834c8f5323dc13185310ac5145e4be851680830074020803088ab14fc22a47a79102110447c479f84ae1e72140c5eb050218ba3cec27504990e5e3ce8829072e23ca3cec82511ed1e6e01c80308f1f15dc1ff473991e612ac39c82c48f130fe4200827101360b0a3c3c8f309560b14392863c8ea31d4431e42e985d20b0a3c2cb15033a2c5a3c1c10b08160ffa3c0cb650d5e2d9a3bfcb030a811df662f877b98e6322218fca69063d1de658a8655162d1dce37183b08edf343c4398d108edb2c540c78b168ed731fc1b48c808ed310141ed43fd87fa2564200476791da173432a86148ecb0234067476396762d0a3b0cb650d622d9a2a8cc7f0aa23202112c649044a0f923afc2ad054e0af23aecc5718bd1d66022817a8e7f2f241328bca880f2f241318bca880b101c20246a38d461cfa3a8c9790c751d3e12282c08e8308d4067473f8d52242239ecc7719191cee5e481f517951ce6392862a8e6f33cc6838d18862f0c5c161433d867a0b0a202c405120d1cce35382c48a7b17ac4cb862a88af101422b84008a5f1a9c29e864889d714941e841ab89d617ac0d5857e834f18bc0d3863c899f23dc14184950a5e133a398c8f70e52230c2b145ed91e613b443f862e8b0f23ac41084ed11d614c4371858a891b12342c3426191e2126408a85ec83d31e7c3ce890883c7078c0f4832883eb098c13088f683e707cc49d81f48e5f124424d86248e5b23dc12e8353066d1cae361898b0d911c9e47881ff021217fa38fc13b05791c662fb85f50581041e27281068e2f23c4100808503e51c5647c88c30e52190a142c635050a155a1b9c37311e51c4e0c88197095d1c460a3813711da17e429c470387960ee41e288f911660fda03dc07b11d500ee476818b007605a22ffc8f103ee24ac0fc453391de14cc25643c1878217fa372c25304991ae613b824c8d2f095c1264695830e062c2574693826604e4361416582ca25040b34691830e062c16142238452088c2a54687887a23e22b4c56907a119d615982b5057919ae42188450581191642187350c89098e131872b11e519a66468c8f09aa31cc32dcc5518bd182e30586090d95195e21e82970865116e22d8c748ca3316c63a464f98b631ba326cc35189509ee13d8c1e8bcb302460f45759812309227bc57509ed178e5b58b7e8bc32dac5c245d589762d522decb3f16a916a659f8b5a886310c4598454995e62c320a1c143160d15065798b068a2311f4689869719f911f623386971a01119e23e84670d2a337223ec47d19d9119e28884670d2632c2288c5110d22326a288c5110d0e321a288c45b0cd231c222dc45b0cb6317222dc4290cae3132214c3b70bc630da1dbc27b0bc2) (ReplayFast.packedGroup 6 0xb0a2a3c8f31042151a497c8611a0d1c7e0a0871e9257178c27b41df88020b0c03c81de86970d2c495834c84132d941048b66925b25841c448d3894e23ea3a4c3130f821ec43a4838881eb03ec07a48d1900e23da429c40103f10fa640483e911d52026529856714a91d5e5a28b5910a51d4e3748c268e9b23dc41085310b49198e15e808b0685169e331866505810fa61f4831f0b4e29ea342c8f309c61d3440c863a8a8f138c31d44798ea61d5c2c541c383861a14149854711a211e4469436981060da219ec36310120cf225cc8f90586097425c45a189321682415c279093220aa494c357010616fa2c9cc2f0b2630c21a2c08d0689249e1e78b6f170522ee61788bb18610da61b485be924b0c0c15e4923860a24721a2c34312ca0d122adc55b0c49247e3be8892923b12bc3da834901060b0a034c32f00d20cda48cc8f70a62246248dc3590fbd0f3e46f83ce89ef237c27b43eb91be0faa36fc8df0dbd0de646f8378876f237c1db427b91be09ea214c8df0851246647b88b70ac50d461a883f68ab72644290416f8ab605ba48bc8f7058612bc12c8334922b156c40c8810867b0cf41614269860609a41264635815e012c01842858c6a0a1411f82c48e6f237c5a486bb16ba0de43b18736922723ec1dc8911887e10ca42dc11710b623ba031c34d00c60d0a487c4910936189a140c8f305d210fc140890d89da23b2485c8eb104213b42c5462991fa22dc3d88628920b1cec29e45c198521702258c8fd0f6e12c21ecc8f90202102c1ec47d598be31e437f87010e121a7410c87d5018e1a7c34d8d191a0e218444d8c8d0cd2240e2ce8c6a8ec72dcc26f85e70ec5232e47e866f11961052480c41908360b0a1e5c3cb11f5196658a8659162d1e8661787a11861214e28e8b6e8893106c42942e988921e9c47940b3985e30c405982e88c2b185c4bc861485070a0c47b48ff800a0b12429c41910a523a63e1845d0a5b025c201409981320f6a141c52d050513d642284f491cf045442d456f985e15bc61848e591ea119402882cc91c70c4c31248e191de08c40a384b691bf2e441148b8e85ff0bfc5818b0a91bb311c1898c448e9f19ac3a743818abe0e02321c1a9058906e620a81b90cd518de0d883c90c6d09ae135824c8c6b23e432189990c69236e47a805107460b3246cc18d0312241a46bc52707a10c9e1d0832691ab0bcc232827912d60fea15fc8f3071e097c15f48cf805201540bd46cf8ab21b3a463cc8919161674635864e907f23cc38e85ec83371edc41f41938326066c25748c196ca083c5b348bd91ee0cd44918336907f22c438346cd895223ea35dc6cd0d762d945b38b5d16a2253c5a7481b902a1edc40841d58c8207542c5470791fa0fdc4ca85208e0b159c36245ab872a0e8405685aa8883110447c446b88d61c1a215c46b0e090f3e1e7842a876b0ed459142ff85fe2c92383c81b0e0d110e40d8cf483db07b46428c9e886f10dc2038443182d208e21b8c128dd310dc60841ed83da208a234cca308d108a611488ed0dd223aa216c42d11f11e7e15383090f3d01b60b9806c900b08d441f479d873e0a541c44697828a2012322c7c50c8914a633285290ad1195e32b88fa864b0ef413b869685530aa43ce429d853a0f1c19248bb8f32164c3d0833c90eb343c688841310e9200640088ee8a7b14f44794255877a0c3413b8254848b198c2e385f504891526356854891730c043d648b5916e1052452c8cd0829228e1e383c90579228633383f6913f13a431d489d916223f23cec3c70f39226e65084689133172c122444187aa0f6c08284410c1d159e2b388ea81af1ca42f640d581aa247406b47018e021c1244bcc05181922566448893904632740f648918db60bda0f9c017001e23c4200808103e521ae4358d10911f2a4406f8a8e8feb33946778d090e1e1a7410c87d5018e1a7c3fa869a85ef1b1c4c986c485db30c461782ed05ee223647a84b511e5222e61789631861007e3a6801e911323bc0a3885e8da71bac36986c882df20e440b881082db23b40b7891b02d91d261c788f68d871b0c4c086ca8cbf16b447542af8cbe150c27542a3855e0a8c47a874911e5221e06d82c2910723c45a785e70fdf2d645b747dd91da13b43f747378dce2e1c37a83eb08a610dc37c8c110e02309c3828c3d0e12314434e8c63043231dc3ea8c8d018e328434f84690d36206c39b45c18b821f722edc5db11dd154e03585be880307fc2a940b587f202d4200435f91f2173c2ab435d86ba0d7a0a8c8f9091209742ef406d80da00940a844df96ea137c440cb4f16b121f647586e310c91ae61e386b890ef1e043b082c490eb105c483486591d6206427686408d672d943598b6690c7323468c8ca11a0e11a4430c81b19e5217e23183288db31b6443d862c90bb254c199452d8a5a0b1242dc45f07f1216622f84008ae715cc42842638cde233445241f583ea098c47945398e3214e216fc2df12112146090811d10a1215e37883e4909f213c47c42d1811a0d22051c8ef014623d4477804908c60b4402e84fa90ab1b5c298858a90a71efc00182c290a31b5438c86c4907b20f4477484f8c862614318484d80060d8c161484991e623e412f80dc908323bc0bf891d0301028e02880a285df17e421940ff85de241a079c0f301fe241a41fc23d046e)))) (q (q (ReplayFast.packedGroup 6 0x261a2b1c7230a2d0d6629388b10e5220842b183010e5222c42868527011e18dc1ac87de87bb09c41484103887e040c24483dc935f19ac383487790ee000c3894919811216fa2b8c82112310d661ac85be8843108400440e981d22a4228dc5710a3511a66448468935b178c23445578f021712119c823184d069e1748447087e18c42ab8233034d05f6548850f151d04ee174844702f903de09d80f68cbb1974399867a9357149c2b148839106170a4d4c8eb1042138c42a499f95222a3c2e280e5000a1c4a4cec31f0a81266e6138985987a1e7a4b8cc031299256e3d087d891bf209446f495996762d0c2d4898492af31e464646118c4218424a6c57512de257c25a8c1b0bc9031e68a80c692872cec283892b12a6107a2a1c55d0a85231e5b28b670bae2532224cd0f0892344209acc5f0269101e22184071a0e103468c870f118d1b7e2e885ee88c3315423044378dbe10da1bcc379086d1b9e36f86e690af0de437344218432108237bc9570ded20964ab8c648f3f255c63143b5876a256a17fc2ff12b50fae5c483ea8a7f2c844ac446180161182220c53f088118de31b88f689cf139c47544f189e223aa398c94311f900de22388f305d210fc01b82f8850310f4140419b833623f20a8c0170026054234fc73111ed084610888ea8437159c10d4269849e09a21dec3bd0f3d13e63a384f88d2f1a5c477432586060c92285c50b12a1178e34f877c89ef218420342a18bc613da133c8f10a8a215a126c2670499043e04380ce80730a8401c407d80ee043a03ac07d00e9107e41284f6826b32346398970807304d401c441d883e107416140a580f2029246ec23d0d85221e3808c8d11b910a606f84288eaf2dbc2f0450b910e1d5a1e7c50b079d215642a88ea932f056416049958a3e16a22f1c5d50a3a178a3bdc77b08d10cae195895892bf30ec4af49918ab21bc44bc498d847a1b2a443c98d16dd0d36443834c926b0c04426c38f07111a6613c884c8be72a440728a8e818f114434c82190be6108406380088a7f23e41ed893507a914a629f8528931f1c8c3c5863a81d32a3c07380e8931b179c5a842d187420b424c4c237019d25b62218d068767014c1d946b5985e30c43d086b4834b06942c5488b95de23b44778b030eda25b2417c95f111620ba4c3cc2312dd26164a8851d16dd0e6634888d90732018a1a1c3a10685260618080b70b7d25f618080b7069925ee5c383ea867301e419c49019a1e240468849798cba1b5c364488780c601744434975963e2562331c3950cc511f66728c6b18ee1bfc38088f918be19a4639889b19ca11f44308d0f1a221dbc203841b12e7154444a4971913632244308893080d25be61c895e875f08dc1d7496d8a82147a499cc5f18e50d0e04483428cdb19b422a41db929607c20ecc1d91266076a4b5c51f168925a628f85bc92cf12bc2c8433d98fe32043b5833c901717cc063433d90160cf231bc8b10c6d2596389800510ed25465a2895092c700142e24951969e220c5ac89508b230d341a4826d0b21170e5c183ce80eb01d42e140eb869a018c0754073811601cc05680750585237e63b86ff0cd21c0446ec89b0e1221846838d19118f1a6c35040e981d2241a450c08d0c2101fe03f85c2808f23b40c5804702d109ce139824c909b018c17048098baa24aa3fac0a90112033a3f6c4e90bd51f6668787bf1a211a7e6308c73118e1a7c64447d58bca19323ccc8fd116e2282105cb6504162d9a040c081058507a661781e91861139e27385a302d50f5e1eb88f88f2f0e3c42445a58e5216922a1c66d0a8506960d2849c8a87150c46b47318a621cc239bc76b05860d8e63f83631901154663f8c810ed621342a844558a4e115231bc7290ac503de07b86368927127c24985208e272d941078b6685af0b5c16240319042203200ec01d006109ee13d864c8d6b1e64162469f89aa31522aac6a70d4a1a8c3cb82c48a231a7c063405780a6015a23ec7130fa9118646e87130e6d101e38987f487cf1ad440487ec86471ad440488dd11be11f201ec8dd0d6a202446f832307ce11843ec8407007a14442aa446791ba1ad440488df08cd193646e864c8a17202435a850a8def237437b445391ba114a13dc8090d6a09ea2eac8090d6a1752283c8090d6a141a0a1c8090285209640486b5104910c640486b5086110964048424863f202418f451f8d6a147a25dc6b5101212ea226c6b50899002e35a800b16722d3222dc8dd0d6a202446f845a84331c4c10c40c78e26031a4afc8dd189d256e35a8b3692b31ad459a495791ba3142278c82109e2162a398c8210e6100fe40782ae806300fc018473f8ab215f42ca47338d4a1cca214c08101a100e601c8634876f1ad446e8809076e193449d84288d431c4c350873e92a714745a747bf92020b5c3df495196e22cec2de494f8932239a4a6c20d120d2526247849711b117862f083ce928b23f445988a0928710544d388e2805300a402a851480b701ac02d8886927f23c408a85fe927b23f43db88b4927730644458c1a8e27357c24d8d608d572d7c26f421b847a086c36441938e26064c05b4211893a25dc242420b8d56082c478420f8422083c161493991ee1c8c3a646b5965606dc596467191e22d445ae86b4836f19c40db88f0926f129c47e43d787b624e41eb493180aa) (q (ReplayFast.packedGroup 6 0x23ac36d83b904e612a417b88f1075e03d431042db803e2452137c0710772188c0f984a711fa23c436687f683e701c41dc856704de01441d7826f094e23f4478866f074601442b380710126118c48886cd11d61b6c16d82ef0bf607cc139808913890b6e2ae86db094e23f4337805100e2118c174843d11e613b441082b70b1e126c1fe854f072609e425f82d90e3217f215bc8f3104213b416d871b056d0b6e2ae86db0e32203c0fe860e856f09fc31742318462231a137c55911d508c617280fe841b19ac1fb409981320f4a0f9c741131906be2b28710821f08f44e9407191f20adc25388eb035e043c1d1805111fa22c4231827905b20b6c03882db04f20e8c02886db1162118c18987bd0f7620ac38c88f10cde12a436584e10bfa08f442d842f02f101c60f983cb078e1c1c03841f391fa22c431188f10cde1c1c4008415108621143668719101e1cac34688d6821f0e8c02888fd1162118c3d888a511e2045411b810f07960f241e383f7092606dc0f984b3103e0b8413782d8821f23f445887b1114a23c411b83a300a2083413a810f096d083647e88b10f622294478811507460144231840f041a0b642fb82db085106be1cf84a711fa23e445884b1079606bc290870711e2127c1fb8677036e23ac15b846304f20f241e3811507f61c5c27382310e321c8442784190836275a273c71711e21c9c0f782e101160b6402782bc835f12c44758559094e23f415b83130f621ef43dd8719099e23c40d782310e4e0e7c231827907920f1c24c86630d32013c16c44cf8de219bc36744b191d6156436d84a711fa188c47886cd0a9506be0db81af0a7109ce1868272857309bc16d82d8856f23e4479872910fe23ac41084ed05f201441d28392841b229447888fd11ce103c24984150cee19aa07fcb6516ce175c389820d05d603fa0fcc6dd0c5906ae38c89ce830b06ac47940d7846e1872065c6550bdd02fe45b84ce813f23cc41080d711e5024e155846301960e9402880bf0572027c1e584a711fa0ee447c88b1012601c4383831303360e9404f827907920b6431082b70f39024e47e88f911620f2c04988fd0f7a23cc47c89dd100e09e446d40938e0e0fdc0db826080e30e94028846311e2023411b83af01a2043c3108071012607e40c2805508010a2647e86670961032e06583b90571032e1cf89e111e20ae41e584a711fa07d423188f91162213c47586db0ab2139c144849904f204541fd80cb08361efc00789d693c31bc425388fd0cde0ae41e583b911f222c41fb87bd0f761c6436788ea851323ac479828909da05aa15cc623057103d60d880f4920b0af416380f485730e7c231890505de0ba40fa827900a2239416c82b911e623ac4efc82109da0be24d7c8fd116226ba482c9df11e224144f044e18db613824f0c4a7100223e413c84630f0601441d282d9017e129c47e866f11d61b6c25485fd8d861b1411e85670bf9200647e866f11d61b6c40049df894e23f4478866f0de21b3c4754905894e23f4478866f08c60e7c48289df00a202fc4f0475191e601441cf846304f20e4c4e1873b0ea12786028839f08c61e0c13c82d911d61b6c25487050d8608f42fec8310bfa034a4efc4a711fa23c433786f111d61b3e36d86ce920b129c47e87bb0f7a268c33788f904f2216c25488eb101e14e246dc8db11e621fc27289c31209216e27a8845121e216a4eec8f910fe172442284c48bff0b1c2ff49db919a00844ecc23711e1229647e866f114924c608a8858903f08dc02884630746188408780d3106224c40c24803938a0af402784b6900323f445883f70d9a211442184e1901e1b12214c3a3046e014447e88b111d61b6c2318521082a1f9c4228843101e1374270880302d610a4400819d032b065416140cb81962762118c23d04621b1a316c81f0c59276605083fa8a8f1d1c2a348b58c420e22443c8fd0cce22d20c8c191120d18ce60685c118521e7c3768c770dee1bfc443435f826e244a144c8f309da208447c88b110fe213c1af8633051215f2316c8ad0c5926364c680ce8d8f1b6c2ac86c693af0b0c170804905b1275611b84b6922304dc48849c58292271204dc2e90865025e04b809b10811d463a888f293a7045c19449d1821207ea4e7c5c90c1d273620081fa939713bc4ba42cd859a23ca4c9c10b0309191e323864b132623c2166c2cd05b21d143c9863c90d721ac68749c991e6007c2f640c5818a100227bcc6119ca178c6398893191e226c21584f68b4f1b542d386c48fdf1fbc2e1477f8a921dfc29f49c798aa25bc09a40bf814202fc16c43fd8216102c1fe410f8292051415e8621021d27160a282bc938701441d188db0f260b624e0c23d044926fe33386d513071b144c186ca8e0b088438249bd8dae159436249bb96de0faa107c6af11fe083a074ca91151e039407449b9863e0fa453d899114d5107601d8c0281d3223c20e80e893371ba44cd49b78256174432e49b5846a1fd24d4c8eb0ac226a24d0c5450c911d364d0874c936730f437b495f8f4225ba2eac92b0bce250a143cc0f0b82308c37b828711bd0a9e4a185d5054d0a1e4b7828712bd26c625a8c04854f179c4954273854e09ca3cac8f5183212d43ea45558f2a15522b1c8f31042138c17c413599ca1e7c63b86fd0e0204d2141c563050518de47a8c1b05c6) (ReplayFast.packedGroup 6 0x62c3488271004d037603480dc81df1e9c21940ed8da21bac36440eb91de04dc23183fc81b7117c3f340d791de118c02880d68187257416740b985c21e8c1a7406180d601841a440ad91ee21741984073968619c45af876280c723ac29888170939011e1cf827900c500de04185bf00d6034200dc01b11d5009e075854c803723ec00d8c1900e223b409b87b104f20e7c60d845f12c212a418989a30cde00dc1e584230a42243c3d58063004e23b409b845f00a2209a013c02701b6014416c403791f6117c1af88f9026e1ec413c839f06261ef44d187e7006e17ec47982e90e52138c403866b05a6243c262863100c6153447481e508321a4410686c3047a13ea013c2c30092011c16c401b91f6117c67d84a916f61edc2538d4d12c2348464a87b118d60c4c3dd87bd0cde23ac53483e90d5a0bfc2fe8b0300e629a447d84a911d625842538d4d19f617f422f84a509460d7c3b6813711f2030c07780b9004e0b4c10a81e5098a10cc1e381350036061c056804b0579006e09b8135078e117c0b4801b057a02b40858840804f33ec47d845f11d629a42548961094e35342fe835f0eda04dc25184a5018602e433787bb11f203bc403880f0592055c01b842307920f1c15e80ed015a062c013816880e723b457687190db6133c29c877f01de1b0c38288f919ce08f41fd83a1081a0ee43eb878300e612a436188ed0db62dec2538d4d05d210f415b88f31806148425a84ed0d1e142417c8b4f0aa21f342304073886601cc47c83b90742117c20483d707fe09440b9836480e70a1c0a483a1093209dc04682c7138a0c9c0394287969e0fa435682ff16922d743b1800b0d7625ec21b8a7b0a8208a428f89510b86208c61386ed050e0bb415343658fea2712176c88f0be60b0a114cb15032a05c441841358316009c0b440ed826e117c2ed823d0d9208a42bd40ad8cde268c1e5890f078e0f2409b845f0f620c4c1d0862107f602241a185bf01da02b41fa82c310820d9446c403791f604dc3f385fb11e6208401b40b987d21ab417f866f0f761edc47d84a916062c2c4ba8b4911f203bc4458b4516be137c00586bb16f625ec21b8aef094e35344b08d21192a1ec418989a30d8608f437885db14f60e842ec873701721ec439b87b70742339447c84a916f6129c6a68c9518d60c4c4d188450a42243c34786810d1224745a7895116ce226462a85c31676208c2de8c270dda24ac2298c0f050e308c2e087d912be04d205cc80f0d8a1b5c4ac85c31046309c37682ed12862a44547888f0b0a160c05c82c3006e02b421983cb121d0bb667288f918d60a1c4ad8c27187a1bdc6728c6b181e0a1c611890112de04d44948c5481df12a43dd87bd0cde1c6427086c30a0a21143448520818723ec22f835f11f204dc33787bd0f7623ac2fe8a69018608f408784ad03160e6438c83de818723ec22f81370cde1ef43dd88eb104e29a41f48b0306be17f45bd8d210f6e1ec418986c30e32222c1f085c30732062c0bf85150a662d3c5bd83e90d5a0bfc3b68b0b12ea2d245a28b5f09be25ec4118c2700161aec21b86ed15de339447c8c9518d60e8411782ed045e0e8461386ed026e2dec64a8c6b132203240618b3b0b7e24b42de80ef064221d462a828712561e042eb8551088a107431942ed94f617cc1538c0f050e308c2e08d0f0ede104c43a86f707da0fbc2a8897d05da271a1efc4f509c10e665bd83e90d5a0bfc3b6866f16062c2c4ba8b4911162d145af84df12f623ec1f085c31046309c00586bb086e1bb422f835f19ca04dc69087b7192a1ec4635831313460f7c53d83991322275459d8b4f0b7a24ac3c087610ffe1c4c35a890104e230f437b88df12de308c6068c030fce00e41e583c9078e0f8c15e43df87d21ab417f876d0cde2c0c58589751692222c5a28b5f09be002c35d8b7b12f610dc57788fb08be04dc413835f11f21edc64a83130f620f7c1cc89d5169e0a9c5488a8f111e16c41618965000a24ac2e285bd16761b5c39985d107610f8e487834287c31db41f486ad16062c2c4ba888b026e254411b84b687bf0fa4445876d0d5a2c0c5858975026e170c4a88237096d0ebe1f486ad161625d45a284bb0a160eba1ccc8fb08be04dc413873706be339447c8d2118d6208c6078c270dda0a1c61185c11a1e34443ec86f7082e10643d086f912de209463b84f70c9a179460187e707c60f7c1f0839902fd17f647a839f04f2239213bc277078e253a262c44705d2131447945a184ee16822f0cd190b371a6c3504521894e163a273c8fd0f6e0fda259c4ed10fe18621e8c66507a112c63c8889e883f2d4420f4087810e262224fc2bd0cea18d2249c8eb104211b2217c4a911f510a622f82fa87830f04482440f98061e520cacb15162e23bc3c2819483ef023c2cd80ce822723c415e82c7022607da205c66f0c49101e0288805074a034a1fec18b009214ca070c577080a011411780e101a50fee3db83a112590f3e67d8406875f0fa43568b0b12ea150428f89591676141c1e789530bc101c6155807085c31a8c3d2834e84e71c644df426f91d620842768588841b0e7c024804f072a03aa080c10108160f520f9c3a50725024e47e88b1041901c6038846303e6024c4c585f90bea0ee432b88f311d6242c41085270e321c6c3a8409384de01440f980710126))) (q (ReplayFast.packedGroup 6 0x10666878d1110e2106416b88ed0fcf1db447746378c6e20bc4b740a584020d5c052467d84ee1f9a0a9c45f0cf90186041806101a9016602c815290a723bc46c81371081213e495861d0cb22592274c8ef00a21194274463f91ee1ec431f483991fa1f1c1f1467380e223ba22ac67308a914d647b80770a69184e11d898086930d24309431586160c5444e88f6906f1c7416043e189ae0f82419c05109f5005609b8019002a004422f828690571594448471585660c92272c8f90b961c5208ec8ed0242047443f84e50da11abe5488a8f111e197c45d42058d5e0814478481f91fa1ec4443480382f60ca212dc25b058514ee430853a871b23d41cf838c900323344d047fb80e625ea3f7c4cb09811fb624d891c8ddf04dc42f462d895e18b41614109821223ba2d3c5a7062d1bb637686ef1276309a2f7c4911245174635285d10fae17ba2a0c3e90a81167e2a2883b0b3d1e1e36b8531118618ca3c0c98f11e515b647988190e8a1e0214dc8f30d4a0a6c2b6478191e61e043b087868f2323ec22384328f0f12ac2b6c7ed0f0d13a64778115106d12c65a787ee838312c43c884e90ad905960e281c102c91cc658589748d471bcc351447389360c4c23987308f1311843c481808fcf03dc15e47e596ba2dca3ebc86910da24223e6c5f312c91efe47a8c19096a261a1f8c3f107e60ca23ddc719099d0b5e32c82d686970c041a545958a621652370c6e104c91ece2be87b2821304240c381828f671b5c3cd460f8c1e23b2112c8f10de2151411247ab91de0144477811108ca0ca2127c8ed09da1832126c24f04991e960c7865511d91e8e029811711111e86576816115dd1e7647e87c10e051e6e29582108f3323b438c887f0ba61f720c2c18505891e56447877912c606520cbc197120d1e3e292858a875f35341d7451f91de062c28f426791e219bc133477391ee0c0439646e391da17d427b460f89da183a36ac87f0be10f3e44d889308d60f3a113c227047219ea359c90f123915b64cc85ea87f71f243e5871907f50cb647b848d116615b4196420b9372222a083c20b020d19f61dc85fa8a77341c38585e08693262c306408591de045422f8277010a27141a444d7879614ea0b3c49902cd0a964778149009618c20a0c141054a1e6a0f8c1f111f509164ef88f2841323ac2c386e30a6225fc13741f1895223ac33386d50f7a1eec38c86cb047a174c45987730a62138423b8845048a243c08b867d09ae07c2083c5e70d6623c400182090585007e08e801f020d028e05188f4830723bc0c0892103050b5e3bc82d703291e1629b8003062d1dfe1d089348ee320e43a28914881323e412e840907ad1cde39b88fc8ec719ac4a2475191fa1eec049474191fa1ec404942b5856a0072193c089064d1cde33588b307851c9e24388d887370e6c1c5892c8e4323f43db80928e2f23d41d2827911c91bfe1dc878e83df23dc180841c83b7076c0f743af98be0eba36ec89309aa3222083c5f7020d029604280a487cb045c08a83e4892723ac47684ed0e8a23ac2b288ed0db6124c38c88eb10420754284857f095605ac39187708da323b438c860e82d705ac0ea86428d9f009c0b446b180e223b2350c4a711f91a6629282108d1f23bc22f87e4898323cc260863c8cef159c1d0892c87130e841c4466580820af2290c8fd100e1e621c9c5210725198e47c83d912aa040232bc6c50d9223bc11e8051065217e409c88ec8c9b14743b088f0876b0ed458a82ff10522bbc5768947162d180647788ed027218021acc7bd06b10a0e47b8821050510c640188ee85db10c41764185830a23b215bc2b711d918d64ed88ee8c6705344db441d883a23da262c43f0989036e06d88fa8c63275447744b1896223ca0f9c1f311e90d7e22f835e8c5f244447d4101820223e22b8c57111ed0f0e47e8627134a0fda09ac13511f507de11e81f683f322140fc40f5878603d2107c6b1041d150e3d98542862f0c5c63f462d80f202b230ec013001e065230cc019002a06522fec6670dae260a2f2c23d0de207ba1a9c8f704b20d4c45e45d78f9613aa2e4c2370b910d2e257834a8b930234193416582ca23b22e0c97111e514b629688f68817102c47e45a785ba14da2c2c5270a71160e38c85a68407080c4cb457b87220e2c46c406780ce017c0f8410387720b0c2bb825d02050c5e640876b062d155e09b88ec8a9b199c45986268a5b094c1974521855623d228fc0490959142e47782350bb113de47685c70fb9127e1d180511061057e4778137057a127c025815f0a29139e15e83c709bf093c13544c192ee18aa1bac8f709020dd441944b38b92045c259818f108112761d188b488c3060401583288847043c0bdc94102f50e262b385650711107603c835706650f8e1f188fc818723d42328051018623921fec85311e10fee33385730b4d0fe647e87c107c722944d387fc87c322c4273439391ea0e7c1c943af98f21bfc38087090d3a1084288869b1a32341c430889b09aa3232181c8f70606094c19a4399847a08d411b87fb0d850d9629683f8869f0a9c2ab892a869312dc0c0802b0f110bb61d785c285c3322c44941ff83fe2742167c53911d5017602e84c0852f23bc09b845f0f6a1764143c8ef0d220b0c0858840841b045411b81fa82af08bc483413588c60a5c3f34027830e) (q (ReplayFast.packedGroup 6 0x4cc28a424191fa153420a87cb0cd506e60dc88fa818723d413c83a5018506e647b824111ee06e423d81ce848311ec36b88f307ea04dc47b823d00a60ccc34a8514839f23dc34a80750482159411e86d700a60ccc19b807b04b2162c24286911026067c2cb81dd01be03642db82210b7226f42378159076506e609b823d00a6145203ac23d0dae014c03a81b911e60fd40e788fb037223cc36b83f511ee08f402981370a2a1a5423d8332839f0d8447e85650c8623d447b84ff0d2a073c47d436191f20fe447d88f1026e12da0e7c13709f506e647d8075039e23dc0dc86950316061c45e825908f601b20e7c79d053e036a0dcc137047a014c28a407591f60e9c36b836111e60fd403a8159027223dc02987270d2a13fc19988f9091a07242438481039e23f411e845f096e24fc378839d052e126c48781b90c911c9e03a8139047a014c28a43f580f612f21d3c36111e623dc36b83f50d2a11ec1d3833287eb01d409c823d00a614521d3c07b09790e7601b83a7073a23621b0c07500a604e447b823d0a2a062c0c38695117a0964348806d12520e9c1ce83750e4d01d647b823d00a626f4099886300ea23ec22f836110060fc41fa834686c323cc40c88bd03ea26f447b823d00a61a5c22f858d06c20be43d385fa80eb014c11e89bd11ee218c45e88fb00a608f4099851504b21a4412986970442050403a82bc80ff050403f82bc90c723bc09986950a291fae0fb804b11dd0ff63a183fc8fb7143429387eb0fbd190e3e0864287af23e42bb83d684db09b4677479f930a1f6c3cf459b90c6166a437cb590a3b1474493453b98ee1bec6468701113614ea3d9cb3b078d1d8e31b85c089730f6425c46d5866e0cc4475807b072e1b5c2c540bf817e23da34cc76311f915ee22f86fe895b1b5c34c445987160e442bd890708b212b232fc7e5167601ca322c8f50556028a2cac6d70b29162636a88f88a5723ac32f852b0b11148e3d988ea83ab23cc0ea85228bd302242f446439032190a0ddc6f312f1029e0888307124901d605381bb00e90ae6232805107460ae21fec71d0c890206478808107f9192e0a588ee8c931924211864a8d6b23b409b84470075178e687886f1a21164e63585e28adf15bc35a88f305c623d2059c0b30b26223244fc8f505561c5a44ec8fd0f8a1ff237bc9b30f861bda44cc5590e2223ba1b6c8f711b215ec1b68332868b09e424c83a50689217e4c2879f0f8724ec61147bd91ee1ef44d5460f8932217c477447391da21fc30743f7820212ba1ebc8f907720f5a186c70707ee06dc130415f91f60aac18088f7061e23f418983a500e223b40af823711e219bc13c835f11f222c438388a508e60f2c421884501b61f0c4798111072a0b244758899135d057e18088f706220c341878313112209e447e88fb055601c4476866f06be23e445889c50e0e11cc1e584d70f8604440af4899901e0d62448c8f1011a09844a587f8911726d446e87f4863f0c7c29f8b030a81200e40188ee91130e8c419c8f511de127c05143c7932a249c2e1834b8a3a20ca136c8930f0a3222009c39f002609b41a54275878e09d43e1436191ea0ac438b435b8d220d6c1b088d88d6323bc0c98840826b23ec09a86b090db16f433848698a8225a240ac71910550eb602883ac8aab1554399463d8e52205431e418191de0604256810b008a12ba2afc55f11ad20ce5a78968904b23cc27688190bd51fee5ac89ba8fcf199c2538736806300c447b4085810a14fc581899c889b113447b474d87d225ac3f38aec889b1ca4461874d0d3d08e622687fa83af08e40eb43e187c223f214dc6a705351e7e61f879e904730fc41246f7987e1bda3f4cc3d10491bb641186ec8dd3208c61446ad8dd21bb21f5cb7107d5170e5b885c2876b0ed45a3462d876a2d22005c3b500150bfe17f8b468b7b0bfc5a445a985fe002a1f3c3e70b5115261f385bc87d30f9c5a2431f87d21522167c3e90d59021618f854880db18b447b40598116021202bc0b1059d00960b9802500da016402b46778aca19da233c43d08cd16962d288f685670acc47d46ef8dde23ba3a8c83311dd054e0a988fa8a9b153447e432d916e0cb236cc8bf0db11a1e0928750803f047c00f41c38936070a07cc13101f101f6054807c8ab7156c47e44558f7a115200ac01511dd0ad605782b486bf0d7c47d46438e8a1fa21bcc56110a10bc638c82ef05e21a1a105cb03076a0cac3218b7b06f225ec436820b10d10abe3e382ae8ff71aec3fd837890db2d24338486996922d14355485f822a23523f2c8f1169e179c3f2464380162d2435d462f89a61ff21a4c34911d9155e38c862f11d9141e038855682cf03dc0b340f9822203e2167c567059d107e283841e881f103c479407d861601f230ac4a90d85175630a88ec83af09bc0eb8642810f0e8c043442391de08f408b8422883f175420f408780a2021a2c0c88f0be616042e2446791e60ba421f890d05f10c8e23383231a2d0d4e47b830106a51d66477819d0eb105ee4778465022a13a411b805102f51d6647782370eb1169646185a490bb0f2c1e2819a90b715fc08282e907a50ace21f81370bf509ae47a88f3096a306460186e9184e30f437b8c6b181a308c4b788de84a30ee4159825104d520be2ac87f683ab23ac27681d48bff23c408a82770bfd) (ReplayFast.packedGroup 6 0x77435b409f91da04dc47986d70a62187c27887870b5a0dcc16282e9000a1a440b4407f91da23ec11e83a10ace15842ae86bf0eca20c4478807f11da23ec09b843f02a501fe47c805f11fa1a6439b866b062616bc24d8689077e0a5c468404180a608f41d087f511f6010434b86748083009c47983a111f6014c03f88fd013e01fc01388fb00a606141e68040813f23e42e988b3013e23e443f88fd047a159c2b0855d0d7e1d943d7866b09ea23c43448626813f0f3447c809f11ee0c0436b88f310fe22cc13285d3047a18c422f86970e2e1454478810f0dd61bcc28280cb016218841bc86b90f5e07d429284c10942155433d40cb91e621fc2e984ed07420364263864103aa0a6c2da87d70195010647984ed047a0e843fa88fb0c620d7c22f86970e2e054c28a842911e205e421d86e30dd612a42528379008223f447981f90a7a201c2648886808323dc19281930c420af441884c70082119c2f58577058607d43c983dc830b23cc276823d07421fd436b85670d7e036441884c7029e23dc29588f311f60d7c19289c502a6145421482810ece06120a7c8f30742159c26384ed11f61b5c298807111ea0d7c22f869707721e0c0a7809b029227141ca825105860394137414f91e612fc27b880e80ff129c47d402780a608f41d087f511f60a7c01388ed0072015647d88a301b5009e0dc8187004223ec14f823d0dae014c1bc802700aa1b140a786d700a608f40108379004e015447d86c507421fd403f414f91f2174c45981c30a4a19ec448867f0a1a23dc34b829d029d070e14f871900021a1c47b877f0d2e18820dcc6a111f5061e25488fa829f18843bf40a78e12166a02ac8fb053e0e843fa85670aba24d447b803311f207c434c403391f610f40a982551389009e25388fa8043008435088fa80431594010823d11f60f3402986f1096e23c2010c05511f615941e680330546009c476805308be1c5c3a288f3004212a447d402191f615941fd80210e0623e421e843280ab129c47d4033837223f401388ed0aca1b5c02988fb079a00cc479881909da029c2b288fb079a08f402980550de212dc4784055806606e447e856511f60f340a7802700a9029e47c85d3107e17b445980a110fe1e6439286c10c1a149401082270e7d015602986d7047a159447688f309da20641d0818707ea23ec47b83b908be14543c180a706260fec3e487c10d8208843cc892901b200a404e84af058624742bb84ff04e20974148848f092e1104078811900a9029e479881911f61594029881102a60e4c17487751049015624189068067159447d83cd047a014c01986f1096e23c2019c1b9029e23dc01388ed00a6073c47c88fb11fa15941e68021116608f40588631053a117c34b851501b223c4194810f02f201541fc850500660c4c05383a105921fac2758698806723f40e180330592163415e41c387421fb420a402191fa22cc2e98565047a1b5c42883fb04821a6414c80210a4a13ac0e1867a839f159402983a1070e073a03fc43d0772117c03f82ee839f23ec21e83cd047a033c04483b908be01fc21941b9894e23ea0cfc50903a9028605088ec830f14942c5414f902e009c47688fb00e223d40a78187094e23ea0c3c8fd0f6e146a0a7c02711da23ec03888f5102e159411e805300be23f449e828907421edc1e583cd0fea2044318845f0d2e19d43ba88f10bf61a3417484a90702209417889bc8143174c239402780a6028401382a30e8a07cc47d40b989220a5a02fc4a711f5009e1c280b90142017c2b2823d0dae014c1d08027094e23ea013c8fd127a0a2440d849b0fe60f2c0a780270a29028647d8137047a014c05086f1096e23c20bbc19f02ee16520a7c0830752037c03140a1874223cc2238137047a014c22f80390fea228c2fd407f8d2e11fa02fc8f706020df402f4075830e062c4a4891c80cb21fc412405f91f623dc0298075029e019402f807f030e062c24680b9047a12dc47880a104820fe424d83a11239028647b848911f101fe05c823d0a29017e03280b900fe23cc03a814f11ee159436b805f03721a5434883370e5a028447c88fb11fa22cc120849b047a014c0108346837308f402980b90a29017e47b835700be0cca032c4a711f5017e03d823d00a6017c03282110b2e0e8406840b9827202e203fc8fb037223f403f847b11ed01fe03f88f7039e09640c5818700d9073e47b807f0d2a22f20dcc23d00a601fc4a081b9116601d40a784a70482008424d88f7030e062c1d0891c837323dc03f869511f2097c45e407f80fe23ea05cc133137901fe11e8053026e145203ac8f7047a1b5c0298075037201fc47983f5017204e40ac81cf0d2a0ccc27f848d11f2090447d8681096e23c20e7c053047a02e409c851481731b5c03f88f307ea20640dc88fd00ea23dc11e89bd097a149433c81cf0d2a13fc19a88f903ea1b6447d81d300a602e447088f083a718ec34287450e9623d43d1874e839f04cc11e80530a2902e637980b880ff01fc18181d3039d0c0e1818139047a014c28a430380fe0c0c0e981ce860726f4099823d00a6145203fc1b911fa01d447b832d06c2062c0c389410d2a245c27f830311f201fc0ac824111f61a04478823d00a612da03fc9bd11f608f402986970442087c03f4361847a014c1b081390a290d8611e8053137a))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc29888b705fa2084137880d0bea171c37186c307320ec42ea887911221bcc35481d7051a24e20d3c8fb060219dc1cb83b908be0acc479889f07420c842df808900fe054c17486e3097e203a0cdc8fb08be0ee43c180c10742008433388eb100a1c440a9843d11e613b42c388f7060224a40a784af0586097424486d4829f01140a7802882ab10f4388815282130c041d0845f022a129404686b10b7d030612c88ec81631b2411e829f0efe0304058406386020e7c075810912cd00de07482ec80431a8447d401f91d6018c33386d7091608f44488155006e018c333857311d615941fd86d70916007c4598699082a1a342eb401f91d615940318667003e23ec01b83fb0e0606bc22f88f9087a17ea00fc15511f6018c333803711d615941fd87030dae122c0108573005a06bc22f88f3003e206443e84ed00ea23e4121874b113e17ec40884db08ce0aec416824b06a1055625388fa80c723f425388fa806f23ec476813711d6018c33386d7091608f422f85d9006e23cc2ed84470742224414f815311f222cc0aa88f706021acc1e585fa82ab2174219406391fa129c47d4037842223e40aa866711d626f436b848b047a00dc47a806311f623b409b845f1122176c2ec83a11166199c0d3866711d615940cd89a906b219aa0d3c8f70bba0a4424d82410602199c47b88eb074222cc35983cb0bf604ec0fa837d1179018e3a2830f00c500de475815511da199c36b848b047a15940bd88f10a9623b447d81370ea206241d2805108be147c13c85db0556057c16c8037069a0b0c1f8848f092e0b94222843282ab1a8447d406391f623b409b845f0bb60f1424888eb1032159436b85d9074217bc47b869f00c614c44d484f111861ca40aa85a5042a07840d383690d9d084647688fb087e04dc0a940b9860a24a405c401f91d6159447984cd1032007c29288371391070e3bc8659042104f64758559027a070a196cc6b0659060e084818303160d6c2c8432d8cd20c9463b432998d61bf437c8c7709aa315401343258fd21f0c4114303952216c4547429b90d6178c48442818dda0a8c229853a825325ec14d40a7854631ac63b86fd19f63394380847d12de339447c828102521f6405342f1811a0e8430842c9815217a2162ca91151e17cc2d8833c814f0cf405342a3983223d4119826885371c0460c875318ae33ec47a8c6b04d2303463b8c23191a0f3c44d877d10c225bc683828102521c3c3ec85e0819b033448e41818d2a1b24362823d0272060214cc75f0cc903660288301073e119436486570d8a08f4085811102721fd428f875f0a2a247424e8189092e123c22c4029808a00a406c4293981e308c31b427b936209ea148c30107422472102cb67040a2d92059c019002e02ca094c129025615ba144c13f029a15ba140c00f002202ca13ec51d181909c647e87c70e6d09a64c289b1004d099647e866710721cda12cc8fb08be0ee4159425195de150211fc9cb063d088631e88f2842323fc0ca41f7980617042ba882283e7164c44941dd845e184a0e9c8b70f621f7a0dcc4a70372068a0e7c4ed0c1609f438c40a18c9604dc05041c3827e148a0dcc66711f902565a8809511e1068e25486c8832f1abc4b740218042199c47d84a711f9021e31080870579061e03e83c0830b01e41ba836c82ef1b5c457826482d320743c685ea82c7159432140bf91ee1ec405f415991ea0aac44440f18ace088436240e384661e7a068c7790b89009e6068026819725ac3ca83e8816312dc478409f98fe32042d3837706de065a04ac96b10dd017e2bb80e301c1014e44780b28083020c06f80d08043008437888f111f608f40298899096d009e374885e804323ec01388f30082058c04a809f00a623e40ac8021047a03c402988fb004e23cc0208163012a027c47c81590dae008405886c50b0e017c06540f191ee017c0b4407589da1e3c2c1402191f20e8411e80530eca07dc25388f102ee008425388fd00a608f41d0876511e204dc06c8301125a128c28a80f100ea0abc3f3417791ee23f447c850d00361a620acc13705460e8411e85670aba1afc25388330e7623f41df845f0845027e04a804105460d7a04ac04102c6009c47988fb047a1b5c47684ed094e23f40ac88fb00a6009c479804109521b5c11e88ed09da129c04a83cd11fa00b404f823d11f623cc2c3814f11ed056647c80a10ba621fc45986bf0c9617d430682650f5e068c29284770cf6089c04f80af095a162c23c81dd103a17c416288670d4617fa0a7c6970e2a188204fc2a30742131c419878f0e75025647682a311e608f41d087f511f6159c2ae86bf01b220c40a788f7012a23ec37182e900fe054a04ac80f0e7600044e2883280ff1c544e24041804e23cc47d823d0dae014c02088ed00fe017c04a804111da23ec09b843f02a5025647c809501621b140ac80cb02d223da04ac8fd116623b409b802100a608f41d080d91062033c322809500a60e843b288f110620364479882102ee027a04ac8f7060224b41c5839108be1454014807503120f0c1a0833f094a0f2c04a4169860202bc47e813707421fd4318845f0d2e228c47885d90cea18841348287006e0abc39b40cb82b223f447c88b30dae14c441081770c3e0ecc121850307560d9c3018601042a07942c784e5076211dc1498681047e) (ReplayFast.packedGroup 6 0x48434340ad81c60a8a055c31f07d1013637885590099029e09881111081008e4798c03004501d647a883b0c7101ae47e88cd103d019e60687bf18bd018643585e305be21d202dc8fd0cce1cda02cc2951099013627985a30b3d011e4788b4f0bce1fea01cc50b0521007e47d84a9003d00c63db816e805710f4174843f0fba23ca012cc0311e623d460c84b51335008e60687be804308f437984cb02b1007e47d88eb0dae008433380250ab2008c47b8531116e007c10488f302aa23e42e981f108ee00ac2948569011e08743fc402b8042199c475802311ee007c47d80250ab20824479815511f207c4035401f8042008c47b88b711d623b400f882100561ef4394825911f100ae4768021004623dc45b88eb0a6200942ac86670dae23ec4d484f100621b14364854b042a079411e84c508ee059449f401f94d20b3c2d48aef063e16f435d88fb11da04dc3b6802318aa23dc47580250ab2117c0108667003e325436b8b7b11e6301414f84a710ae1b242a58d4d160608f4478886d1a4209643c8854112f612942518703012a1ab41898c0d08a600ac08a8499073e011c0c1402b9832308c0534023804a008401c88eb003e0c042ac86670dae23ec39587110a9608f447884b70932045402682cb0a4a008c47586d7007200843338379004a1564026812500b6149447d87110a9623c4395823d096e1a3c0158115093204f410484ad0b46016447d845f11e2126425281150ab2199c388830102a610ec0c984ff00ce1bfa02cc8f91166174c43f81db0cf601641e58284804723cc14f829d00fe23e445985d303b611dc0478113127e143401181c7039224d419d80ac809b23ec00f80210cce23ac01285590dae152c38880ab004a00e401088fb0cce23ac2ac86d70a9623c43888061004a23ac36b80210ab2199c3628039005a0de412c86090c0a01d4026406180c2054c21d8108815702c4479407f887a054a03ac8b30f5d00e647d88ed026e0c04012845f007223c424c8115046e176c40184610199013612c88f8807323ac4c8802591f6008433388eb0dae009447c80390ba6013447b83b1008601d42ae850d0cfe068a03ac8fb11d6013447b8021004a23e401c81f100d7199c1bc84a70d310136026804280c323e42e988b30dae21fc08e86e30f5d01361808039004a23e447d889f11d60134030855d0cee0e3c02a879911e5018653482cf00722c0c585823f0b7a23ac0268aed14f6150406586ab0b521aec5bd897b086e00843338379003e0c041d0892909aa009447c85d31166339447d889f08be325436b8c6b0e56201438881bb01da348403082cb024a149433d86330d521a9c341867f0892220c2868c5700b624b405788a30bf60ba4035829d094e0af46a687ab19f60a02035c8eb0a4a049447c85d30dae23cc2768075095a093c3d481a9051e1ce423c858880c3008433388eb11f61c4401c880506f2007c18083a11252009447c88b3113e117c2c1866b0002243c02a892d015202bc31088a302221e2202dc8eb072e0e3c03a88f280ab0e5c1c7883f0e8623ca026c03911d600843338379003e0c041d08929004a23e445986d711f601342ae86770cd60e5c1c7890f094e23cc14b8699047a073c1cc404d826e23ac1bc8301074224a4459845f100a1b140c082970c0e16fc48783cb0cd617ec29281610b1614541cb80bd1259010e4ec8890807323ec476802511f20084475803907420c04035856700aa23ec00f802108be0094476813700d6159c4758561060219dc47c88b30cce1574335890f071e129c34c801b18ae35341d08d2116f629a416785a915de0c7c2de86bb1806215c479889f096a1ed449484d519ca32546358061094a258418087b507220e84494813708be09e402882d90f5a0d0c1aa831b0d7201344518043050d013613c85fb05e60d94079811100b608bc026406198321bd422986f900fe0a1a02ac8f104c222842d082c6807323dc01c85610aba129c34c801b11e208dc44840398042009447c88b30742199c47586d711f61b2400a823d015623cc14f803901b601541e583c906220224054890f00c216aa055c8eb11ee14c447c88b30742199c36b869f135220842d28359100e069433584e50b960a2c32e889080ff0b3c18f85bd14f617cc2e483e90fca220c094406b803e0c041d0892914d20b3c577831f0b7a23ec47681370eda008401288f91166339422f8667192a23ac36b8b7b0d920604581820b047a16fc2a085d901720a5c046896b050e24046a6890f0fca220c1e5897b0dda33ec69085fb088e09ac155824d01b1009606088fb0772007c1d0845f0042199c475819b0ace01fc14f843d0efe0bbc47b839900e20acc01981530622022444580ab064e16fc012806b0af501fe475819b0aba0304010866706f223ec1dc845f0dae23cc27682b303ae2dec6018a69059e16a447d83b9003e117c1598aed063e16f435d885711e623ac0cd85670f06030444f83a114f600843338c95060224a433b8397094e35340d383a108be052c03f83990112222c19383ad004a1bfa0d3c15305d2119c371880f0496092439782910be617241f487e512f623cc27681a718ae23ec180867707220e5c26a83b908be0acc690855d19f6103444f83a118d6054c08482e911061b8c407873b107e17ac673879305022584028851883af)) (q (ReplayFast.packedGroup 6 0x52405484a71a42315c60182cf16760afc17f8aed063e01cc3738b7b12f61ab422988f305da058c64a8b4311f2103467383a3077a08a40c383c7169e3034013812d129a33ec1d740539832009453d88f7051e23e424483b907b205440a48c5718060b3c59d82bf05fe0c7c03986e712f61ab42298b43081a339c38a84d5074227140c38229064e2d3c1e3805309721c4c62f888f08b60b72040c64b073223b40a486db09da23e4244845f07721c4417b81b711e204540c3808104ae1d6416c407991ee0c04477804311d6053c2ae88f711e60bb40b180a9073623bc22f88ed12c20bec47c83b90bf6128c25284a711da1b6c27688f911ee12241dc83a1098e119c0fa807901c20f5408282090da104fe09f81c2829f23b447588ef100a23dc47982ed015223e422f83b90bf6258436d84ed00f723e424483b911d60e84263814f08ce162c0fa83f700f50826125889c81cf23ac2768805080e162c320849f00f60394073820883df23e447b83bd0746117c47988ed05f623ac36d84ed09120ee418084c704f20e6c23389c303ea17ac03c81010e8603841ea810501f61b44165855d0532162c257807a815312a447588ed0db623cc27688f911ee1224477845f0772159c054838306f607bc3258427138a0bdc12b88f100d2177c16c81150eb107be476856711de23e4402837b11ee122438a81ef0c42053c088857a81a32cec5348aed063e2d0c47688eb05c603441e3431b8f961dc2187c8eb0ab21b6c27c890b09ba16120ffc1470c961b1a006c237011a00340ff85aa86070c0c0a1416b91d6208417484670a1215fc391816a80431bac010430b8046247a182c2e300cd067e47988eb11da13b40cf4303840a258a17ecc9502490bce47d89c500fd04960568124855b23d4232804f055a0e32178c8f9087a0f5a176c8ef11ea01441c988fa82db1fdc111866f0de21a4c0b642e396762bb418f8b4311da02c421289270ffe0b6e59d83c7124e19340e1428991ee0c04244841d0ee60b0a12ec8350f820b6a059c96f0ec602cc14482d7128501e647b848900f20d5c1808330810b0b3c59d82ff14f602140398b43057226ec12e842485032cec53d808516862d645348281124e170c00287130be6152215ccb3b132a0ae2140c085168629a44758b59124e170c102828080b30e8c02c42e18f2e23ca15fc2ff0211026647988f90912097c15f884901320ce216fccfb034d0496606873d1846226c4b7893302490b764ab84690249060619281a70cb60602029cc03181a308c029407b83ea01ec3e8833085b3216c2ea40538b8225bc029841e824b1bec44a870102490a0e141873c858b26cc37b82e30fa504b659d8a690a8225a409688ea857708144608550857326ec1a583ea832b31ac62f8c73112a0b843b583630c9e065413d40c798d631cc06342b389522dea0b0c1f50a2d04966778160818f049444d81811206031a141c3630329047653d8a6911d61cf408e8c7318be0ae4149425b94f623e41dc8c19167629a447582930566107c611830304b6303416e8663180a1234141425b91f210f444785f304b60f5a15cc2c5083d0ace60c82b311e90a0e24a828285670a4c4b786af083d093e2f9841e825b0d3c096824e852b23e4244843d0ed10a3e47c83b9091215040a18aed111e17cc21f84b8848b23cc394887f0489058609481318262058213dcc1911ea09ec1db428b99f61c32142c56d10fe2bba140c5c50a91093667388f919f61034126426d91ee0c2c29a426b878e249c0a1825d8be61c4a127cb3b12561f3420f424d83ae23da0aac8fd119a0552124c8fd119a18a211ac62d0ce105563d884148267340c2108d1b02a900e609982350bb600e20d3cc6b09aa069a121c8fd119a134c2ad4219846608620acc6fb12de1c040ac42418932101449841598e12317c01e895702b1069e37c81a682b3108444d815882df300c63588f50046303410886f7065a04840b741c7807a071a11fc8c509a1031e4978d190d361bec44a870119de04c468180c680130c8c004409f813e0c7a104c2090585087649585c080eb13cc03a42118fd20844192421993661bdc108c4b5112d08261b58371120d07c667d8d191a36343c688876f1a06106c13641a78e02069a0f6c8fd118a207a0f2c69113260b0a0f0c3cb07761ff20edc5c70ba9075e26a81cf8df6255c0b7c42b02dd05a6384816882c300f40b041c782aa10820c1c97b0049027e27787308007027c001818282b324bc0ac41c18aba0aba0d3c73d02dd066e0a385f91305064660c88f50dea26c4356418398fe320418b837706de0642033c8f31806019a0c0c12118e61c0408e816f8e12226c0b4c03d02cb24bc0b0c42102b334640aac69b0015052e64481ec8263110c385412988863422092cc79191d048663b86fc823b31dc64741138b521af2084c5a90d7500f66a6869c801735342884009807a0ed44148b0b0a8214fc5a186ab12f61d4c4c28c77191a226c4308d0716b2249c6068c2312de317c6398c89112633bc6818d1b0af2202c00586bb0dce1ab422986f90e021c342288009043235d2079c62f11f9038e25388fa814f029c477400d801a0bc203fc07f11f503660b488f2819707044794019810a032a009c0190025033614a82b8815702ac25d40c18f72157a05cc1db11e102c605583e6815f) (q (ReplayFast.packedGroup 6 0x792068c6510db9031626a8956817b135437d40b383b20ccc062832e80930124477408991de23c433786f104ce022408b821308c60144377823b10a502c653d8b3b14d223ac13583c70606249a024c18b009205fa04cc8f311da21fc17c84c30e3a1b42045c8eb11da091433988f480d306ac407403396762bb45a7854911e223b44278942800f001c46988fc800f23bc47c800704b223b2003c03311de001c47588f900a620bc478849904aa045447d807f01160bca019c4a911f5001e47c800704b223ba003c8ef000e23ac476805311f2010c33786db11f601fc3258705073201a2003c8f911de02c43d8800703c2010a003c8fb11de010c47788eb11f20bb402988ed0166234c6908a69059e2cec17f8aed063e01cc5bd897b000e3014058807118321d4c14f843d08be0bbc2ce840d057e1b9c35686db14f6339c337815510561b2c5818cfb115a229c64a86eb0de615040f480a91366303461180330422073c62f809918a902c647588ef00a623b400388fb11ee0e3c47c825f091210f422f83b9017a0a7c17782e101ba03ec1cc830908e2188402580b081330a7c47c843d071e0262059c4a911f500ce57688ed14f6065c059400791f223bc12c88ed11f612a44758007105e23c4176805311f223ec21e88ef00660c3c000815305e6045424c808a806723bc47c805311ee097c1c7826d0065022e0ff808b0366179205ec8f907720732042c87704f5001e47d88ef00a6001c47c829f06bd020624d80b8800f23ec477805311f20ee425488ed11d602f4003829f087a117c1778399192a1b6c02182f71606159c3bf84a719f601a453482cf16760bfc576831f00e623bc02988f909522dec4bd823911da01c40c88c5508a629ec2a080a9054609541d0840d19ce1ec42ce8d2100fe0bcc0e787f518be05c458a825a80d309541d0845f00fe0bcc19387f5062205cc04286fe800f23b447c83b9053e10f422f82ef073212a436d84ed11ee122412f838f02a2073433183db05b209b403f82f30102129425183090dca159c034852d07de0e6c17881cb03a20a540ce88cf000d02f614f843d11d623b436d856500860ee422f866f09520bbc36240a994d202a2058c83106fe01a2029c05311fa129c47d405391f223bc12c805281132004478405391d6014c47688fb0952156436d854b008623ba033c06703ad014e02988fa810b020c2a980d480a71a8447788f904b2014a03dc2c71399014e17688f3096a014c47788ed00e230646018a69059e2cec15f82ff15da0c7c03986e70dea23ac53d88f9081a339c6908089008619bc05e88ef0112010c3378c6b1a420bb447984b500a623b40388c19180629a41678b3b057e0bfc576831f00e61b9c37a807b18aa114c47584ed10421b6c236845f11f20ee453d840d19ce0ba423384bf0e46124c38c8c9502d6142415b85c50162129c2c78783093615442a782d7010a049415982e2817b054c0a381af16f632544bd8b03094e1d4c2a08cfb02de02a6171888f015100363108499058e0032044cd2111de23e405e8153028e192c253804300a623bc476807100f6315453482cf16760bfc576831f00e62dec4bd8025017a23ac47982ed02c632542ce87b1096a306460182bf0dce1bd422981f90db629ec47c840d19ce19bc3fe82f70d860adc3798cfb10f2022418281ce817b014c47788ed11f223ac479882105da1b6c276846d05d212fc38c816b0f620adc25387fd008502265488a8f0f62037c07285b30a1e0f5c18e88a702c101ee47c848911d60bb402983b911e623bc03d88ef008623ac47982ed02c63254029859d0f62348425a88ef11da01c460c8c0314d20b3c59d82bf05fe2bb418f80730dce1bd40fc86db14f623e42068ce70cde233404487b111d623b436d88f310420ba423387cf0fa2098c15b890a811305440a981470c961c445bd86c3073203c44bd8b030de61d4c4d984a70816229415b88a719f621e40be82e3004608440e78c610faa107c1d0822880f71c5418083a1085e24a404488f311d623b4276882105d201ec25f8492811305441ec81530972020432589c50ace0e64193407b86020e8449484a511e623ac47684ed10421b6c23688f907720ba421d8467097e1b440fa87d1020a242c1ea856707360382029c93711f223bc12c88f700a60c041d0892911de010c33784d511f21c546358c0314d20b3c59d82bf05fe2bb418f80730dce23ac62b8a7b081a0bb447984b519ce34842178b7b12f61ab42298b03051e02a403d81450c9606bc4e284a70c420e6464a8089024a0eb460c407b94f623dc0298301074224a447c88ef085e2dec53488ed008623ac36d8b03051e02a462b8c03059e2cec15f82ff15da0c7c03986e712f61ab42298d210cde135438a8c6b08be0ee420682ed11e612d467385fb0876129c4b0807900f623e447b8489077223ac47983a1098e119c0fa8101087610d4252830111da1b6c0f7856501cd01ee03d8c190aca0bf203dc30111d613b4402807a81532cec5348aed063e2d0c47683c7027e034203cc4a507420c0422f86210436044434b86b1017a16fa029c8ef008623ac47782ed11e612a403c84270c960e6405484a71a42315c53482cf16760bfc576831f00e62dec4bd8163192a12d4581805314d229ec47b84a911d62c0c1478079084e0544477864b0732) (ReplayFast.packedGroup 6 0x24a046c00502b6007c477401d8592128c1d083011252126407b808d094a168408781670f6a0b44310871f003a0b0c200810d01fa07ec11680b703421044097415b801223b40ad88ef09522dec60c88f311ea12d46018a69059e2bbc18f85bd02122cec03986e70dea117c252876d026e2d0c25183a1000a0c044948c9501be2c0c00a854105721d4c4d9817501f233943d98c0d00460c9469082de820704dc22489010c9a0ad4493867d110103e6164813701f21c5408182b5057905d66878413120217640c5822f108202dc1f783ed068d056e53482cf00122bbc18f85bd0212300c2548b7b10ae00141a2865f12f61ab45a7845d05560e84180892911da325406f88ef1606007c09b876d094a01442a08b3b12d61ecc4b485190946303437482c5026603fc49581f71a42244c67282de82af23b44778c03181a1ba444f84d518d6325462b82690e7a226c235891f025104ce4778d0f1a22104c48084170a3e0bac0ab4131915621ec37041299a420964672808882330984477408999de04a4145803d19f604ca002ca69059e0024577831f0b7a04244768c9501be23f460188f311d612a44b08b7b10ae04c433788cd07c623bc58187b11a421fc43f181370eda150447b8c57190225ac355897b0d5a114c04486d70b5e09944c88cfb079615842718a7b08be096407786d30d8a25e40dd889f19ca05dc0ba823d096a036414d81c3169e220c60686e901ce308c2ba8c19054e014444780050d4a1922044c4a916f629a4167800915de0c7c2de88ed01be04c4477876d160615044b586ab12f6300c47e83e30f62315c3d980270212215c356845311ee04dc3f88d21062623343378961192a117c44f815b169e046400488ed12c2037c09888fd07c60c4c3d888f702b623bc44f83a109522dec5348aef063e1db4581854112d6300c62b87b3181a128c25288f300a2146412c8ce50112253462f8cfb02b904660118c5f0236103c67d811882372cec47688ef0eda2bbc5348b030a8225a4475892b025a2d945b38a7b0de201341f2820f0316210207fc23101fe063421c82e681132cec47688ef0eda2bbc5348b030a822d3c4b488cd125604b45b2823114f6046c044415d969e12a45bd8a69059e0c7c2de88eb160615044b586ab12f623f41f187b118ae1ecc0138b3b0212215c356845311ee34843e288390cde128c2528c9503ae05646878d110ede104c32888710b8a08c41db8a7b0ab21bc418c857d0c2a080c2cf415b91de117c09b811501ee0a94092807d107a228c15e84df080104c613088ee824b023424c820c8233194406881a8821f03dc03e86748163320418b87850fc2270428f401391da23bc3b68a6915de0c7c581854112d61ecc2548b7a801323bc44f80df11fa12a45bd81ab18d623bc00f8a69059e2c0c04f8b3b168623ac1228013192a23dc26a85bd00e625ec62b81091806215c3568453023219bc60c800909461db41d0830111e612d436d84a5002a24a4690825919ca20bc53d809d024a1ecc058814316b217cc5a7849905210276477845f026e24042ec822f04360e6c43a401391de002409b84a90356007c475824511ee037c47e801311e219bc02e805580a2118c180855d0ac219dc02a82c10e32043a009c8ef00a2118c09b8237002603ac30d853302ba056c0ef400991d623cc06f88fd0952091447b8b7b035631ac477801f14d20b3c581809f16762d0c04e8c9509aa16f4039897b18ae009439e889b0212300c42b86ad08a61be423581191a423064576854107420c0425a8cfb038624a45a78b5905b6008c48f8131081a1064480844919ca17cc3268cef001220bc53d411991ee070c478409d874206ac25488eb048a23dc06f88fd0556027404c805c813b23dc0e188f081331b6c47984ed0ace15742b084c70131017641784a305560e8447780510a320c044948279094a19bc23186db03462014388865706ba1d440bc834d0232017424783f305ca137c4838621013a101a0d5c8ef038e04dc06f88fd038223ac0d588f511e60ff4254845f039723bc36d88fd107205cc38c880f096614120e3c8eb11e6037c47e81ab11ea0704276887f09520ff403441c391de117c11b808d00fa09dc15281150932271445181fb04021e220e0c26111dd06ae477889f0952037c475819d11d6037c25481ab11fa23cc1fe887f09da01a20d5c26111dd06a606280bd113611ac098840d19ca05620d2c8fd0cde20e41bc8736833b23f447983fd11de04dc22f805102f623c4337883902e61c64407810f8d86043c282419790fe13b447e83e30f8a01a641c86db00d205ca0bfc8ef046e01f406b843082e723f433788390a7105c6475889909d105ae0e080e082d323cc43f871d0b7505964d3841482c30c241544159817a0314380889b125e1c340f881c682a3001c47988eb16b20a041428926829f0b044588729100e149c3de891b1171051e44d846b026325b4098414594f61874127413f98be10ac06a816882231c2462f803d01aa0592082c2ab06bd040661180e681f733ec673824d0b3a073a078c3071231039e4c28158817f23ac47b80bf0a6220840d240e591da23ac36b88f7017e14c441089a9116e09bc40681a903b503861fe879881bf129c47d40bf91ee208405f40dd91d61e2c255857d0f35035663584d50ef500162f985c5000a)))) (q (q (ReplayFast.packedGroup 6 0x135462b83a112c21a84002847514d20b3c59d82bf1806021c5bd8857192a31ac17f8007036e2bb404c831f1a421cac03988ef160625ec02185410d5a1bc402e845314f6009437c80a90e7a0222046c073030501561a288f111de017409b805481130c2c0294087843e0012034c76d10d10126071806911ea23ec4778049000e00141fc88f1093206cc0d8811504ea0ab415e406991f623ac02488f302c6129c47e404991f6129c47d804911de01a409b876d11e623d425a8c1914d20b3c59d82bf1806021c5bd88570dea0bfc581809f00e625ec3a989b3168623f400383fd011a325400288eb08be25841f181cb06261ec46908aef11ee315c2a080250f6602f40118c5f018a226c235825919ca0224068840f01ae012447e808d000e0f8c3d888f7192a315c59d88ef14d20b3c581809f1686021c5bd80690eda23ac47988f507fa04dc22f81cb15de15043d9802318be348417f807312f6009406284b518320afc60188570dea1d4c4d980bd113611ac12c8ce501120344207831312c2233400281b70de215141f2811b10822d3c0c581b30362078c15288a3057a02ec26f80a5050d035e53d8145025a107c5a7888f036606c415284e7050d01a602488eb11fa021c47a88f3011a23b400383fd09da21fc034404991f623bc024889e8163065c476404991f633ec15588eb000a06dc0038087011a23bc06b846500a20d7c6728b3b14d20b3c581809f16862dec3b6819d15de15043d98c0311fa0f8c3d88c57119a04dc00a817b016230345a783a311e6037c47e808d000e0f8c3d88c571a4229a41678b3b057e300c0438b7b10ae0bfc4778b03013e01cc4bd86ad16861db457785410f66303437486f711d60014232817b169e23cc25a88cd192a06dc3788545009a046c1f2857500921f6407340df94f604b44a68c5f02ba146206bc8fd11e60ff447684ed10fe01a2069c8fd10421ec445887290e82016c2ae87da811b010c4774087843e001202dc8fd02ca1892002c00511f5014e44d814708d610346728088806329a447582b91376050c102899e803b23bc11b8499052d0016477801d003e037c00288eb11fa23cc0b188f50cce06bc27488f107f223e408288eb01be23f400288f311de007400f816311ea199c0d7845f0f3a1594155803109d223c447686cd004100c647e801f0a020974366811f024e17f402d855711f1007604688eb11de001406f88fd00a619bc0d7800708be23cc06988f3010e23d425a8c19180629a416788ef1606027c2de8109167601cc37386f5011a001402984a916f625ec3a989b3000e037c1fc84a5002a0e843a2876d18d623ac47e866f035e2d0c22f8cfb09aa0c04251801d12521be40ba8b4f01f2339469080c7181a008c196842b0e1200f4210800b0d36346449780d5135a317c2078c570062091453d8aef0259034e47b856b10ba1ca429385fb02761c82063cb7b14d223ac0a887b3105e0942032c06511e5021e47588ef000a037c47e80530cde06bc2748b4f011a005402888f3074a001c1fc82790eda31ac6018a69059e2c0c04f85bd02122cec03986e71686117c67d82ab094a12a40af889f138614645bd874512f61ab406388f310fe021a063caef0a8225a406987b311ee315c60684d5094624a4229802702ea03fc07c86f90e7a24ac69080c681a723cc42e80ef0441033e495842b129a0442063c94d19ca04fa046c00701be001402988eb11e623f40988565103223b404584ed0db6133443f816910ca23dc0468005000e23cc476887f11d6021c477408d91ea1d140ea80d90196067c01a84db0b9e085c0e18719069206b432984d90c8d021e028827908be23cc155839313861d14412405384c223ba002c8ef00a6001412c88f880a729a416788ef1606027c2de8109000a014c00f88f3010e23d425a8c1901be339c47c8c95180623ac4768aed0a820234254896100d62dec4c888f718ae215c53d86f50032348422986ab12f600940168cfb081a075c62f802311060a940638001030d031e15288ef022a117c1dc855d0ace128c252896111da13b436b8557101e0b4c2e384710c2e0e6c3ac81250482081c37f402d91fa199c1bc801f11e60abc38881bb01da00b429c873b0486134c12588a5085222bc45487ee811b09844774087800a23e405b88f301be001402988eb0dae023447782ab074623dc25488f9010e024c47684ed11fa007c466805108c6199c1bc84a5094600842b3855d0772002402f823d073214bc2fc85f50e3210a4079824b04fe18ac28982d4816f0964477405f80a20e8c24f80cf01a6017c13c83410805008647e866706f223cc27688ef003e0aac15789790e2200b429c80f309a60004125827f114a10a41ae88af115218ac31080208127156436b88fd0cce1bc40d1408d91fa23bc00f850700a21ec431a8886810f0014478860f11f1002606b88ef02e20ef41528086800b037c00488ed011a23dc4798005016e024c47a88ef18aa12d46018a69059e2bbc18f85bd02122cec03986e718321bd4229876d16862c0c2a082b91a4223b412c8ce5192a31ac01281210e0200546018c190ea61db459d8cfb09522dec1e38c0d00460cb462f889b18e6031c3b78973011102de00f88ee812723bc23182ab01be23f404688f7116223ac47988210e521ef408c866f04f2227c4e1801b0a8e) (q (ReplayFast.packedGroup 6 0x8415288ef036619f2010c021094e23ea015c71901c900963a184d3007e1cea010c8f1006a23ac00e8005036e23cc47e802111ee11344108531049226a42a188b711f223ec31f83cb101a08540fe802b039207141e9402191f623c401a801d11d601042b0826519ce348401c800914d20b3c4778b03013e16f432f8005043e2dec4bd806b18ae009447988f5096a306460185e7169e044c37386f508a6264453d88fd02c632540108c5f0046220c147802e808300e4475800911ea25844778005043e23c400e802d04b223b201cc8eb11e6002447a803511fa258453482cf11de2c0c04f85bd0cbe001410f8b7b12f623c400e806b18ae009425a8c191806179c5a781130dce1bd42298163192a233436b81b711f233940b5813101420694132854d1a421db467d8aef09c61d1c2b083cb08be15040dd86d301de25ac06c88830536019a01ac01d003e23ba018c8ef160601a2017c74d12d62c5458b86190f4a1602004c009094e23ea004c009005e23cc00e89a911d600140db806b01a623c447c860e805f007400f88ee804f31ac0c04009801223ea010ccfb081a075a004c4a70042009c47c88f7000a06dc0044021895223bc23188eb003a1b5c017802711f20aac47e8005036e23cc47888cd01260e8c02884a50946008401380b711f1008647684ed0042159c2ae83b900be08f41cc852f0c961c6404d889d0a2609fc12582d5098100be00e801f11dd009e00e88f311d6009c01883f911e223bc0174031803a007c477402791de0014018821f094623ac479801d006a1db45bd801f1a4223f436b80a10262118c64a8c5711ee00140db8c0314d20b3c12c8ce5094a09944c881a5160633ec2b08a7b15de082c1958541037606e4369805102f600542de896b047a108c28a8b4f0cbe011c4418189031e1ab40138c0d00c2114c0eb8c5f0b820a9c5488a8f0b0216d42e840358162007a018c01d11e2001400f88fd116606dc1e183cb0c4500be36b80a109d1007647d86a111f60014003804111de007402a87b711d623d412288ed026e087c47981310aca1d140db845f0086217436985fb05d20884264847500b5007647d804911ee13546358c570082015458188ef00862cec53482cf013e2d0c01a876d11ea23ac479856506020e84494801d169e00e4063802318be31cc00281b7035e2dec003845f002a00c4031802f081e193c0a58c0318320bfc039897b0ea6303419684b5057e1b9c37a84530df20354235805c80c705a429c402f808223bc3b6805511d6159400388f311ea1d1440c80cb167600145348aef0a8204b44b48a7b1256088c5b2856d12ca06fc3d3802e8073087c0024031967601044778a69059e2c0c04f8b4316b20124021876d00aa23cc47a874511d6159440c83a111ee13546358c57096a306460182bf05fe01cc37386f508a61be40038131000a06dc3e5831b102229ec12c882d00623394012873d085600e45bd80c70da6008c62f80d518e601740a5864f081e04b457784ed09b6201426c85d90bde016a01cc1b7037a00e424d805a806b23ac02088ef00aa00140db81af11e6001c098856511ea1d1440c80cb11da13b436d84cd10fe05a4032880510ca067c0ea80350e32085c2e781ad0692091c32a80430d1e1324323405d91de001423a8128808323ec4778051074a23cc00380410e5201544758819000a06dc231805d026e0aac23a83e105d209e4166405d8082022c003404191f629a41678b3b05fe23bc581809f00e6018c5bd897b16860104577854111da1db43d98c03181a315c01388eb00aa00140db81af009223dc15f86e70d5a114c02e8b4f12d206dc47781af09aa31ac39e86f916f611d42528d2109460aac18088ef08c601441d28c0311e6244c28c892919ca03fc0998cfb019d01764778051046e0172020c8eb11de015400281b7035e118c031856500a20e944798819000e13b436d8169100a14e439586410cae0b2c3e5859900de0ac402080a30e8a01943bb881080c7087c002405d8dde079c031405591f6015444f88ee80ab0124350800508ea021c5bd8007036e23ac67d8055048a23b404488ef0086348412c801b1606001c4588707108a232c67288f3096a29a41678b3b057e300c42b82ff11d60914577831f00e625ec3568c190ea626cc47688ef0eda2d0c3948131192a01242a087b3181a008c194832d00a607cc0b7840f1a22178c4358847109605f42b1842d083e19b453d405599f601241d086a1000a11d453482cf16760afc601808716f6215c64a8c6b05fe001c47b8c5706021354494805511da2bbc18f8b4300e625ec35684530df20174477802500861cf4690825900a6339448f81a7004611240818761036612c2044c8ef0d422584479882108ba091447680af11621ca4021813700361c1c02d83cb108a126c0778563029d017667d805511ee01241a28b4f09aa31ac62b8a69059e2cec15f8c03010e2dec42b82ff15de0c7c039897b0d5a114c37c8b4311da0e844b084a3094a1a84002847511de2c0c3b680510a8214643d9896901fe303410e815680ab01241d088f7060224a462b896109461294350800508ea23cc25a8a69059e2cec15f8c03010e2dec42b8c9505fe001c0db88eb0db6017402a8c1911de1bd422f813708a6244c6908b03013a339404f808d034d0176475804911ee) (ReplayFast.packedGroup 6 0xa841d08228802f23ec00088eb035e0a7c219401191de003c12c88f8801f23f447586d70cce000c00088b311f60f0c1e58843108a203c14f80db11da003c47e866711660f0c4218845101e17dc38c826504e213ac478805b011e045411b8080801f12a4362400d91fa22dc33081548017303c080400984a60582002cc5711ee05640e786511a1e00146884003800223bc47e8023003e001c4588043003623b45818a69000223bc00f80430046001c47e88b111d6030c00d8aed0a820b3c04f85bd167601cc33788fb09522dec4bd82391a4202bc6358cfb0db600940388a7b1832064405482330012009c64a8003001a31541348121001629a416788ef1606027c2de801f167601cc00388fd008619bc01188eb0002030c47d84a916f625ec03882390322009453d88b100362bb42a080a9001231ac60c82330db6009c0068c5504d204840018c951a4233ec00b876b111e020c39e8053112a31cc62f82930066126408a8237054a09dc03d400b8016339403f857b0bf2045c1ef400b8e0231ac00089010e1200f4210800b0d363464497889b05060472006c001053e23bc475838f06020a743bf867709461c4403c400391d623bc00f8007008623f43378023000223ec25486db004e325453482cf1606027c2de8b3b00e62dec4bd8071047206440128a7b1162006c57685410152002460c82331a4231ac67d800f002217cc0a28c0f05260cb41928121001a23bc00088eb071e0c0414e86770e222014001400d98aa014c010801d19ca2d3c12a80f5054a0032013c0af11fa1edc40a848b01821a3402d401b91f60a7c47e80db00360f2c1864023800223f447b802711de010c33788eb07420e3c180892906a623ec22f86770e220a742528029100a000c161810b004605e442083c900960af4251819301e1000e477804500061a5c310402991da23bc00a86b50585009e47e88ef00861bc4475855911ee19bc00083a1071e0c044948353004e20bc36188ed02721a440b680fd0586011401d8515089e112c06481dc804f12a447d402591fa19bc2678455015e1c62011c8ef0216025c1ff402198d60cb462f802700a631cc3b78972803b31ac62f819518e60aec44a400991ea306410c400590e20212001c02911dd000600084a711f5000647d88f3001223d425a8c19000a087c5bd8c0314d20b3c4778b03013e16f408488570dea23ac0db8021003a1b5c11b8115006a23f40b18c9500022584001840d1a420d7c4768aed0ef20de42a0804112d61aac4bd87531366008c5818a69000623ac4b088ef06be2bb42a0800111da1de41dc84a3094a0b3c04f8021022a001410f8b7b003a02540f5899110b2115c53d8036804730340118325004a23b42e684ed0a6222dc1d882270456185c2fc8428804b1d7407d400391de117c475800911ea23cc01a8961096a3064002821f16f6300c53482cf1606027c2de810910ae1bd40db8021003a1b5c11b811511fa058c64a8cfb000204ac47c8ce50ede0ff445980a11a420f0c3478461079621143d285a70866203c58b87a1034615044b586ab12f61d4c4d98003022a053409581eb0e661a2c42c88730dbd000e04a8c0d1846039c62b89a901a500060108005036a23ac479803511fa007436b88ef005629a416788ef1606027c2de810911f6117c010811511d600d400488f511e623f40b18c951a4233ec00e86d7096a306400281b7180600bc4768aed09da150410f84a5094625845bd823706f2215c37a803f00721d0c02088f919ce1034000812305a617d437185c704e61c1444288790eaa1d6c04d861714f6052400c84710d560e6c4bd802d0ea614744d98c0d00460c940eb8c5f18ae14c4137881f03da074c464828c80031034479800911ea1d0c00281b7003a00d44758379007e12d460c8a69059e23bc581809f0b7a04246018b7b10ae1bd401082370a82117c47e8163192a33ec01284e1101e0b0411a85f905de161c280897b0d1e10d462b8a7b0ea6000c22982a50032039c000827d184500e6479800911ea12d460c8a69059e23bc581809f0b7a04246018005043e2dec42b86f511d600d447e88fb12c2128c252802f15da150447684ed08be058c64a8d2119f6008400e86d7036e00e43d3887f01360bbc47c8ce7012205240cd8705081a11c453d839b00321aac4bd8753136600b428e8c0d00460c940eb8c5f18c2315c20788210f0201ac20485c5020e0b5c5a88808807323cc00488f5096a306453482cf11de2c0c04f85bd0212300c002821f16f6215c37a88eb005e23b400e81b706f200d447e88fb12c22bb42a084ed08be008408a8163192a348467d86e301b200e42698a7b054a0064355897b0ea626cc02388fd02ee23b427688ef0dae02842e9805b10820d24464823e808f23e4673840d000214746068023064a075c62f8c571042215415b8520805723dc22680bf0f6223e42ae857104b21c6c01588ec808323f40b580e104e2016c2ae852507a2126c04780b8807f23f41dc870304e223e2016c8ed160629a4576854111d6006447984ed004223bc08a801d0dae00145ac800116a2171c0f586171262115c07484050156066458a40018042002447a801d000a23ac5ac8b51005a203c00082c6807323cc47584ed006a007436b800911ea04f42ac850109f20374160873500ea13f2017c00511f6))) (q (ReplayFast.packedGroup 4 0x1f4007800d11de000c00388eb0032010a007c67d11d9002e53482cf001a2cec17f8b03013e01cc5bd897b11d62d0c22f8007000633ec47e800111e22d3c466866f07c60fe402680190a8a2d6411288990f62348464a853711da2bbc35a811b18ae111c00a803112ca1f64229815305ea1d5c672823300150026000800911fa003c337817f11e1003e0008009053e0034003800311fa006c00688ef08ba0004004829f071e001c00188fd088e04dc26b83c3091a22c400888f101ee03ac00782bd009e209c0a08383002d006e47683a302fe23c41f188390f8a015c3a4401991fa0f8c41c87c50f75005e1a9806c801f123418a800e8023003400388fd0006000414f844711de04dc26b83c311621234251845d00120e3c46683f91072227447184a500b212740668057014e0614014400f80ee06cc059400d91fa23ac36b8667000633ec0008a69059e23bc581809f0b7a042400788f919ce103400888ed15da150447d8d2108be0ee421e8017192a0a7c0a984a9094a128c177889916f61b0c3828a7b047a0064355897b086e0034477801111da23ac47d88fd0cce000400788f9087a117c1dc8017053e0bbc36b87050efd003647b8c550b3a003440f813511e22d4424d8c19032204545ac8457126202d4229851d01d20a8c0e78c5f0526) (q (ReplayFast.packedGroup 3 0x23f40068007000223dc45880030f62229402188ee800323ec4778001054a01f40048001001a23bc2548007000623ac0028042801319f4476400591fa19bc1f188390f8a1c641ef868b0d850006004800d11de29a41678b03013e2cec17f84a916f608e4039897b0322002c53d8c1900020e3c003800319f623f44788b4f07c60fe43d88d21192a315c2298005001a12a400188fd000e23c41f18001053e0e3c18987c511d60e240b9400591da2bbc35a80130eda0054056812d062e0a4c62f828906a63394014888f0009002e53482cf001a2cec17f800911de2c0c04f8073183223d42548b7b047225ec0c8800b054a) (ReplayFast.packedGroup 0 0x425388fa8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400044000000000080040000000000008000080088000000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400044000000000080040000000000008000080088000000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400044000000000080040000000000008000080088000000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 87, 91, 103, 123, 174, 187, 230, 234, 250] 0x400044000000000080040000000000008000080088000000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
