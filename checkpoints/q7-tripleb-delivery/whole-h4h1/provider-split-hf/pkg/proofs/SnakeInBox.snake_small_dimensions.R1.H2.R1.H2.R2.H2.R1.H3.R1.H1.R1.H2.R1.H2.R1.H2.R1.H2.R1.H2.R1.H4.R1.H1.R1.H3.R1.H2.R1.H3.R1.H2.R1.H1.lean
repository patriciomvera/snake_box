import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x20220438841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d452895)) (.fork (leaf 0xf617c2d81b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ca38c52865)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x115195) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631461883)) (.fork (leaf 0xea1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17626c4581b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346584b)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e470881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb255d2b8)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac71863)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc588af) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5589b)) (.fork (leaf 0x10aa13) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3ac668cb)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44a835)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x6a054)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822e45a839)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xf617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe15c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d19b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe15c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d857) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1161a5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xb614c2581b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6704e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac578ab)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469853)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21e434867) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe16c2984b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2c45688d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c436869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x17e27c4781f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d639471863)) (.fork (leaf 0x2022043f841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb2d5e2ba)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62dc59893)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4f01e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1131ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1942a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c45782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10317b) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6d05a)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e434839) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7c881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2981b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11419b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac568ab)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3945686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ac1238dac86272c4c49c8be3126d0c361b58420861723345618a1c860f2c3c3b5886e860b135c5c084d885ff29843b18a7d11de292a17bcb1305ce2dfc19b42e786762c4a172c8011635054e0a9873f16310b6e58488810ed60b6a16ec58516350b6e584863714c21e6216cc2e705c2060a16bcb190986132c04d84e3030d0b56585816d0a8606d2169c16d09a10b461f483e5030d06e60dc8b0a859f25244a18188859b2c4431a894912350b2e23b858c856326c415842b5962e10cc20d838b071a060a158c9b503110abe2df809f045d0ab62df85808553259c4b5818485230e241c38182851f24f4589428d86ee0dcc0c14205962e0bb4102428b86820d1c0c342899f723f220f3c1e71c1d0a160f38e0c8507079c705428183ce382213fc1e71c0d06be0d78d2884fb06bc693427b835e349213cc1af1a4509de0d78d20836706cc68d427583663462139c1b31a2d09c60d98d1484df06cc68941bf837e33fa135c1bf19f909a60df8cfa84cf06fc67c425d837e33da12cc00b19dd095e0f98c9884ab07cc64b425383e63252125c1f3192509260e98c7683d307a4633423b83d231920f5c1eb18b107de0f58c56838331240fb81c11875089e0fb8c3684372bfc1564209886a2c5a103c2a911a62c62102c42b0835080e58587c3176a1f020fdc383030507d6589854103db0b1c19941e79c06000470241b5836a2c2a0f2ca01140606120e8cb110632011c19041bf99e6065467a41b39a1e34440b841af9a3a067468f41ab99be33745ae8cb28017002c66c8cc6801707ec0d981f3193607bc64681ed18fa07a463681e7035e06fc0e881e50356002c7e38fc517f9002e0058c0a835706ac60c41e583ca308a0e8c1d1186106fe0df8c40835f06bc62841e783ce317a0d9c1f303de074c0f481eb195e32c464f8c991912322c6408c7918ce31640fa81c1036630e461d8c351852042c61341f5989231140fa41fb83e607bc0e98cc3198a32cc0fc8cab1932322c63b8c6f168e31c20fcccb3193a2d5c64f41f783ee30940c58c2683ef06cc61441f58de22c1a0f9cc8f032e32420f7c1d303da31ea0e9c1ef03e6074c0e081b3189631346228c39187630d46148109184d07ce0f58c5a83df07a463441ed83da07ac0f38c5c83db07a463541eb98a6000c62a41e998c2064c63141e7835e074c62741af837e06bc61f41bf83a206fc61741d183ca074461041e583ca079c7e28fc317f5079e0058c0883cb06ac60b41d3835e070461e41af837e06bc61641bf83a206fc60f41d183a2074c7e18fc117f1074e0058c0683a306ac60a41c1835e06cc61541af837e06bc60e41bf837e07047e08fbf17ed07060058c04837f06ac60941b3835e306c0d981bf1f7a3eec5f941bf801630020d9c1ab181d06be0d781b31f7e3ef45fa41b38016300a0d7cc1103572c0c606400b95fe2ffa004c0091752002a0d3c009174e002a0d2c009174a002a0d1c0091746002a0cfc0091736002a003c00916ea002a002c005166e001a0cec005166a001a0cbc0051666001a001c0051662001a000c001165e000a0cac001165a000a0c9c0011656000a0c5c0011652000a0c4cb0516022c8a0c3cb0315fe2c820c2cb01160a2c7a0c1caff16062c720c0c9ef001505fe475800682fb239c003417b91ca001a0bcc8e1000d05de46e800682eb22dc00141739166000a0b7c8af0005057e3aa800682bb1d4c003415b8e9e001a0acc74d000d055e394800282ab1c9c001414d8e4a000a0a3c7210005051638e800282871ad400341418d66001a09fc6b1000d04f6356800682771aac00341398d52001a09bc6a7000d04d63528006826719f400141258cf6000a091c6790005048633b8002823f19cc001411d8ce2000a08dc66d000d04663358006822f19a400341158cce001a089c665000d044632f8006821f1894001410d8c3e000a085c61d0005042630d8002820f001c30c8004820b001c30b80048207001c30a80048203001c309800481ff001c308800481fb001c307800481f7000c306800081f3000c305800081ef000c304800081cf000c303800081cb000c302800081c7000c301800081c317d400440dd8be2002206dc5eb001103462eb8008819f157400440c788e20022062c46d0011030e23580088183119c00440bd85ba001205dc2db000902e616c8004816f0b5c00240b585aa0012059c2d3000902c61688004815f0b3c00240ad85960012055c28d000102a61408008814f09fc00440a383160012050c189000902760c380048137061400240978306001204ac1810009023e0bf800480ef05ec0024075828e0002039c13f000101c609e800080db04e4000406b826e0002034c0bd0009019e05d800480cb02e40024063816e0012030c0b50009017e059800480bb02c4002405b815e001202cc0ad0009015e055800480a701d4000405180e20002027c06d0009012e0358004809301a4002404780ce0012021c06500090106031800480770184002402f80be0012016c05d000900ae02d8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19a63808b068ccf1c0c583463990d62c3a134c867161d094e00485f8807300e45888639161107ae134825319ce33a40d58cc7199a32dc0f58665993a327c066c0cd162d094e1298cc688cf3b1c2338ec88cc7171c0b681ee8cc31fac158465f9aba1f3c6af465d86d60b441d4430b86162c6232dc4810305196602581868caf293c5f28a468bff17fc623425384a633421dfc3bf1f1919561df8f8a8bdf17bc63945e98bd2320a307c2ed05e20b8c3078a468ca72c5446689d31321193648c8b108c8b3d9c2a98f688a9b08445b082148a77153429d8b248c7f2c542198439162223344cc463d82a2028c10945e79cee0d2473c437783260ddc2f3463b9b56211c6d646339d8e26dc76440b396220c64059831a8c5b2c5c146842f084118ae585889f0c821f0a314cde906b2379a313cdb91b7636ac6d68d9f16e6365a312ce77129639e2311c9c1164d106658b841916aa108a310cadf0586136a30fc89f10cd187616384da863b05b426c406d96220c8459c831c80d701b403581b48c37171c04c822e8c3308dc11784d900b6126230bc653160d185652d85d4837b06f4585461386d6107a308ca7d0a02291a307ca7d1625183658c82a50b4e130a305c9b3135e2c9a304cb190542138c263460781e62ce4077460596320a942ca84c28c07171c1174601847a08da200c8f70c62245a1f3c7670ede06121accb0f114e2c1a19cc6a10dfd09661f38b1a84ab054c24e4249880226dc58a41f986722c4a0f9c77d0efe06120f7c5510ab9074e0c58628837f1dec3b9818482a7054c58441b3962223bc52c891e835f29644fd858681a739dc1ac8e788017180430181af036607a468681bf04aa092400581d303de07cc6778cf103f2096464e8cdd01a631ba12ccc771916096464f8cdf19021b8c58342599932321c64b8cad197e331c66a42498492329c12c81ab1975095612c81ab04aa32fc66b800b19e1180e2f68d368c0334e46a4426b8bda34d20f4c26b0c02094c66b81e904aa3302300cced04a63344663425383d232f465d81f903d7070465141e98382092465441c184a6180430181e903d617fc0e046038bde31d2300c5e9190917fe2ff8b071886194c62245ff962617fc5838c450ca2310a2ffcb0b188a015462145fd9bea001c6fb45fb9c5e001471845f79c7a17dc71e8e3f05e22c5a2fbcb110bee38f458b82fd1c7d17de58988f31c7d17d65838efb07e63bf22becb090afa2c647ae8a6f1ebd15f67ae849b1ebd0efe1df8f890aae3e1a1dfcb19077e3e242be8f86877f0efc58d45f19f52069c7d542579f6200247d94255849232b412b85e903de3222124c2550be217bc12445f18bd2321a2f7cc6f011a31c22f6cd2b161e1e0469645eb9c460b2471045e998fe029464045e7810601e22f2c127030d17664e789cd164d175e00082e905360a4a2eaca4f17ce29222e1c15d0b85174e35e862d0c5117464778a5914990d9e1b3894b1621170e47f83ce8b833d042768f4282372c2c3de815b023606220a1cb1914422f7c511413b960e04ec0a187008b73263c58a415b961612540ad87bc8b6f0da41af81868b6b171c2ce85b3811e02640c3459d82ca13e22cccec71d920fac4e48b148b232c6c5578beb156d07ee1bf81fa8b0f29245e98a508afb16642bac557163115a644f86fe8abb0b1c268455b93ee27e40c245598f362c220aec8ef162e10cc5884159961605640ae87ba8aaf2b1c2ce8b1a8a6b2c1c38181370a671c340c441d783aa075c0c1452f96220c840e88b190996130c05d809b030d14860778881161114760eb80788a3308fc0ea814b0429140647d88fd0309126627184e5030d125e24c8497030513fe4af8965031104de5838703026e1bfa27ec991162913ee50e8b1889f308fc11b408f845e08d404784ef8482061a274ca6114b6299458c82a50631133e4408885087a022c07544af938a272c0c444a594b223d4524449d841e2d0c109449b8a5e298c58844958f722c2a246c2c7162511c615f84e308df136c5b284d488db0afc1fa83d6876f16fc1db424d9b5609346d64463961e220423143bf9f0e3e241df8acb162911ae587889b100221b2234c88110d1119e4dd89b90311119647a8a011491118e587875f0d7e227c43544618b4e0e7a22fcb6303750cde19b8b1288bb358c6bb445b9b5609146d6445997661c1a22bcb0f0ebe21c222ac99916290fb623b83ec87172b5c1c54451864e2462225c76508931ccc39544479ee2068c7b943eb9d8e0fac764443f86de161221acad715b60c9a20ecb17083a2e4420c442d9d363aba212c76314fa23bc525441b9e0e067c784440994fa294a203cf93080d06960d28f9c880f06947cd43c5878a2c521f9c9e908be2c4a1f6c5950b150f9e2c58b6d0b010aae15588d116310f8e3b58a4e879f106c58b43cd88fa2c621e2c3a316f60e921e1cf4109ce3d0a1e0cb090f461eac3cd43bf9f0e16a47c443b783b216321d6cb11122e2f8c48a41a59f2e06947cc439187222c1a1d5ca6111de1dac5254399920e243c49d4393901620240c2432d92ee0cb21c8c6ff177e1c021c5cadb164d0df6403880503090de65c9841a86771d8c5878881113e1afc43543358ed6293a198c12503090cbe3b18a52865b25d40c2432b88322c5a193c945128e2c9a192c41d162d0c560bf8188848f) (ReplayFast.packedGroup 6 0x7860f181e103051e6614e82928f2f0d64134478b8922123c0c1478181160e7a2d4c76b14c2175228ec09f00fe14722abc5570b522c6230ac76b0c291dee58d8ac313ea19ca3b7c035032200c23b6c6c50cdd110622089d316291d9e180830303051d6e0458b148eb327f44ff81848eaf27f43aac8db0da5081e10388cf16211d4e76a8ed707d63aec74e8ea68ea32c3c3af887b0cf50d264af8349162116c627085b109b51d3e2e3816b09a11d36095808701dd1d2e7918f368df73c8c79942839e2e3bcc14146f99d9a3b7a37bcea31d791bd67518eb68de339f4749424b8496399a377ce511ccd17f67288e6c8bef17f42fb46ed9b62371a375cdb11b991ba62258d9a8dcb36146cd46299b0a368213bc2771aed17ee69f8d5684bb09746a845f19a7e35422f6c5eb0df63b3a2f5c5eb0df23ae22f5c5eb0dee3a922f5c27f0dea3a5213fc2730c5239fa139c24b0bf639a2125c5eb049609cc13f8e188bd717ac729424b8bda092c3788dde8bdb173c3778dc88b9f15f43768db28afb112c3758d9c8897112c3748d86889709dc3728d7884ef09bc2f68d6484df097413b8d5284bb09bc12e8d40888f2c3c3ba889f0d8e219a159c19513fe2024225426b8b9e0aca0e0c1c104d5089e0e08ccd044e17c4672426f838209bc2be8cce877f111c1df46fd8dfa0efa380c4470e011d0e37e87008e833cfc7a7473f9e7a3d3a39dcf3f1e991cde79e8f4c8e633c74797472d9e3a3cb2395ceeb0bd11ca67628eda8e4f3b0c76d47259d8a3b62391cec31db11c8674d8eb08e3f39cc744471d9cea3a22389ce751d151c461408e5c83cf374c0f3470d9baa079a383cda91b791c166d38dbc84fb36a46df42759afe3642005c00b1add09ae666826e838309ac0e08ca484d7328465c42579f42095a11dcfa11f4907a60f48d58801707a40058d5a83d708ec6a141e98e0a09ac13e827503d607a468547058476351a381c23b1a89095e7d18256834b3e540d243bf9f0a0efa380cf83077d19567c086548dff3dfc32a44479eb6111a37ecf59088d17fe7ab85fe8beb3d542ff45ef9ea617ba2f4cef90bd10a1677b828488373bd420d85f51e01106e20d8f0c8df73ad437ccea10def3a4437ace7b0c5339942fdc5eb1c9d0a0670f828084f7387413d42799c3609e22fbce1704e517ae13f85f70bf638542f58e248bf717ec71945f78bee39020f3cde503cd09c66f1827084cf378413345fd9bba092a13fc6f104fe17f46ed86291bd517f62fe8df88de33714377cdaf0ddb3664375cd830dd335d4372cd610bdb353c13bc25d1a7909be671822684bb17c42f6827704de3414670825c8bdb17b469745f1999615f66508cb483ef30d40fb4289986607da12bc28904ae17c47d7425784ae3eda144c2890afa17c47d6457d84ae3ed2223c4471ede15f47b24447888e3de22ffc5ff1eda15f47b145ff888e3dda2f7c5ef1ed615f47b045ef888e3dd22f4c5e90bea3c122f4c41b1e210a1614285f51e050a1620d8f0e85070a0c2fa8efe8507106c785428185020a0c2f58e2c850717ec71d42818bee392213dc27b050217ac71542818bf638e213dc5f71c8d09e613c827b0bd638a213dc5fb1c6d09e62fb8e4484e709cc13c85eb1c4d09e62fd8e3484e717dc72141e783ce09cc3148df284e717f47004271850a09c43148df084e317f46ff42678506099c3148dee84cf17f46fe424b8502092c3148dec849717f46fd423b847609ec0f58d0904e508ee2f68d32844f089c13c827104ce341a113c5ed1a6107de12585e90bde08ec0fb82270bfd188e77882091ddd0fce1f98b068ba70f9c28081850c92174a0a4c195031e059c0a445999d8e3b242cc86228c7f10bc58a8ac30c7d19fe0c986810cfd01e60c9807f00f11b8e2dd861c8dc31754527855316251ae60c585d2891b29fc53e848d09b511260ca84488a3b064c28e44f982c213e2040c19301020dc403c45f993c22c1a004c00915e90e661cc8b128a8f151c00484530bc217e2344c05900ce0f622c4c689032e21644e386b88b0b2c6c2c48b950b091b7e4358b0e817f065c05f46dd8f7a2c2a36dc7c3161516062c08b1a8b17162c58d46d78f822c2a36ac7a116110e7e1cf8b148da7000445e46d1943e2c622f9c9371625069e0d385f28847108c58b442188422c5a20fc41f162d1b3e4368b0e8d9b21a458746cb932e2c52364c99316290a4e00082928d7b265458a46bb833e27ca35bc91f16211ad648e8b108d67250458946b1927e2c4a357c93916251ab649d8b128987130c58c46ab832a05221cec39d16290e861d08b1487470e8c58a43a7874e2c52239c19f08e50e961d28b148abf064c03c431986322c42018c18b006106ee0dd8b0a862f0c5c58842df800a0b7a265c4cb1631131e2638b18898b131458c44c989922c620c6c19d0319068e0d1855e836f06dc585406f800601ba354c1950e550a1e003828686430c84588431f863e2c4218dc31b16211a9e5108b188d4b288c58c46a38f3a2c2234fc79716111a6e3cf8b088d331e645844691944a2c62347c91716211a360d38aee8d17246c588433d867a2c4a199c33316251a1e55b8b1a8cfb2abc58d467b90de2c3a33cca1b163119de55c8b1a8ceb2ad458d467395622c6a2c1c583163519c63828b068cdf064c33f466d8e0e2c1a335c6ff160d))) (q (ReplayFast.packedGroup 6 0x24ee05e81868c2f2c2439e8a5b0d31020604f808080ab015430b8b1292732c64293860c926f06ac66349338b2e0502498cb17051a207a496c6c70ed219243e0492b96220c5c5c3831e924f2c54493839c92532c5404588e90b4e249e5c7839e924b166c1cf491f833a062241bcb17061a2e2c309472b854e2c4237ec20711761b4a322c6450df9188e311872a850720dc31182828bdf19142f7441b8c46106a381c8150e0517de41385f684f3209c13c427b904e09ea388c8270e2107ae40a81ea83d320540f44273902a209c0fb8272849707dc40a882704951ba640a81f70dd115f640a81f70af917ae0fb8827102a17aa13fc1f7102a209c13f8e9284bb07dc40a825c8b9f07dc40a85cf1b8d09de40a81f704ed09be40a81f704dd06ae40a81f70355112e40a81f70896368213ac00b04e91d0e3228742877f19141df47018c8a1c022ffc6450bfd17d632285f48e6320dc398472d906e1cb2142c623050917a63118eed0bd1247641b8f188d8320dc78d42ab8d821b0c0c24207840e0aac58a491b82d61aaa48ccb0f088e227c3bb81850d8a09a230fc61f161d245e58c818709320a84262491582da08da489c45b1b71244646c84731649243e44f877710e51af63648bdb0d79242e4b789710309241e05a818692072c2436a8bc70ab12406219803501d523fe58880350f61096e6d5825b1b590fde1f783f7164923e65888347006e0c7a475c2e905de060a474cb150116169c1ce48e79636200456e867c8c272c5c217861283832c5474f83eb038123962e3816d0461219e0a9873d042911ae5878801161e11ac44d8bcd10cd238e585889f0db520ee3ac883b030923867a58f311e69237e7a088a31e8523760fb881504de117413b865f1a9923661a183451649234e14582bd067923460768b4301e1233e04282410429231e58786390cf61b1c1c948c18bce39ac7258e54861b2c5c217830c917b069437f8407116922ee47688f10309205e530881691732c5c17688b788660de61bc832491672964528483b96322b0c41cc8c509f5002e40a8d391166002a41bcf1309263c5240acd0102a6340a322c64516263da440a888c904f20dc58a882710762c42311c62310722c4245acfa704ad22ce0f581e89163016402b80ee915f191c3e048ad858e229e2a084d083c72c6c2dd81e2914728d451981888aab15542a18a4a9143230c27d411d823a042c0c2489d858e11341ef481f903e2c5a084c10b021219aa44bcadd0b920f7a01ecb070e161a543384033806600f4018488f8a86147a423cadb108d223653e8b0a911729b4444c49b16311a3e24d8b0907ce292a326c29d110d17ce5898a7d0c9e17ca0bcc64d02f21a3a443c2c305250e4658386a10721024e24c830480f7024c03d4885962e0be443cc44d08311d1e58587c70e8e1b6a050c4d109b20afc05081868d6b1ad435b434f869e061a0a0c5bd0b1904e609c81410cd121c656c884690df1f1c0c4413d917e1b4a09ac13d026a19a2436cf351e8921ae6ae81cd1abd21a60b184e50609089e32f8d4d0be107067538ebb1da106ae0e081ab044d12de25b84d8851300e431b80ea83ef0a2401c81f690c33a043f2ce551cd51a266ae87e51abd010607780eb0d1201040c3485d864e201a42dcf41146a3d0a42cc0ef008203aa42bcb15010e0fa41e243fb9d8e0fec764485589aa2dfc26c48539e4a3cd2428ca9b1491213e6c08d88909b165c2c6480d92922032425ca01108112be76384af1d9121260968186908f29e4004484594c2292209fc455027e13f2421c2c509a1210646086d2907f1554585483d85f60bd40c1442594c2109241dce110556384a41cceef08823bc241bce11040e384a409c4e1102520d64668a26906700e407646b5975e1ad2418cb1307e61ab43278b0683672c4446681b2905f337c66e8131825604c40c341cb8d5206120d1c1cb034520ae2ad85d090533afc76a407b80f6157a413ce11054e384a40fc42f079d044e34c81130d35206e52b8a5f164d205e1f38a48859b29ac16642498492061a40acf670aaa3da2409c4df16491d863ae87610309203e6c48d9e901b2c4431a8a61100f19345ed868a900718c40c247fb89be14f426c47f9960e278458386a10c9e19aa0afc4fb02be1a423f7c66d1776199a08ac68f022a1ada3f4c59b0b051f6634e866e8b5722043ec45758b5615d23f3c95712a62c9a2c0c5810b7d1f8e06480cb03050a9e10382a716291f861198b6304691f7e06480cb0f151f6e0c2877103a51f663af88728faf2c5415183e5074d1f4e40587c30f820e4a3e8c269179a1b3a3e4c1df03ba1d9a317c62f03a5058611f816104711dc63ba8771030905de052866a823717cc356817702351f0e3b4876503091e263c4878f09f51f0631881d28f7f11ec23c8182892728142498b1a8f7b0d64052866a88db08cc236823f030d1eee4fa85bb04b11ee60b486aa8a3b0e0c064851c8f671ddc53e8a468f630c6c5bc831e8f5f09043d5c09904651ea63b2844882f71a940bd84fa8f47230c36947a18ed621ca349c18303ae052233fc6930cfd117e585879f05a908e611b8b51047106e6585845f0371155e2cd85570ce51dbe3b58a5b14a5196e17680cb0edd11fe23f865a8f3f09941368b248f3b225443b86de8f370a6414943ed858a0a4a0f1c3ed1635) (q (ReplayFast.packedGroup 6 0x1cc4125427f8e6209fa572cb15030e0b4414f83a4923f247c0c34ae38eee227c36e42b7856e0a4a570ca7d037e294a56fc43d16292b4616386e3012a1342567c16d09b92b361ef805d07a92b2e2dd85c90d0d275e4fc89d6958f2c640a884e5099122d67538ec10e52275439b8743034a22d420386ff0bea3d2479c898f13de3b543a9884f8c663aca313cdb90c4e18ec4274ac193f2185255bc5a7041928362ba8ac50419130e27a84f7030d126e24d8a0d0926130a3f5cd5d0fd6357a0adcb0b0c9e227c0ad49599cee256473c4ab588b636d24b6c4f712d91fe63fc88a9160d14a62c981a6869f14a44458b1081a739dc73c80d3069d151636d86d700aa15141994ab390ee220c5934ab1951a09524b6c4f512d92abe02f89d09537229c2a08a95812a136a332c6650be12a4e11f821295231a74335475d81ca03dc3ae87330e9229b2547c16d13092a36121823d16492a2e2a98a3491271504370487590ea224c33d4a5594aa29d45294a899e4a21b227fce7709fe39e2281c5530a06293a543c55116252a162a88a349507286c33e4a8189362c6452d8b088e6337641318dd683d31cc40f48a7f1aa907a60f48d6a94ff35746af8d4d16d2352a53bce8f14363a32317c6c30c5d29b63ac81ca94d3178c533c375103d29962ba8ac307451c5e38a87170311298e2ba85610d0d29460ea848b123529365878a458eee23ca520c20d146f2dac10542b985720a4a30bcb0910f6185a51ac5bd05a51b4658c86d117ba1a92517c6c50d8e0612516c9f507262aea515c16b09a928a60c384ef0112015e02f806300ae02fa512ca51179e291a511c1ef0aa20b1c510cb9d09a5287e0168049036d08261048b108f43226c35f87a090e71afc4394a1d88361f1e7688ed30c663acc37a432f94fa0cba39ccb090f8e1ce434d405580aa2c1a50dc385162d1ae607386b88c97192c3248336886310c45924a1992160d8a1c8cb0713c20e4250bc2131692085235cc3e70d710e9e58a83a516920e9a50acac3110d1c1e44d826884fb1c1c13e8dab1b5a368c6cb8b72942715d4561837a910f2c6c3398bd90ced1cb636286c703c91b0606686cc8ccb331c33281aa8c47188c36045e98bd21b0213cc5e90e59099e13382788e6307a46b646c18d821cc2140c6c11e5509ee13d88270502397a41fc27b1cb51cae13d8e58850b3ba414245538aa62c4c541883e8dfb0054443436381f20d8a369c0fb1402140437e872b0da520ee41d8b188d1f149c34747bb89261eea326c2f506e61932508c381162d1e0658a85a70f01002653d80088b972b742e58914941f29f458982c70aa61342425cb17089a0b8c210483191ea212a3fbc44d10611db6293849b16121dac2ea45818fea2c6c3fb85808eaf25d43ab46858fe61a143b6479d8f3a2c3a3ccc479058a1e62200c40116210c762de831c85c3123c170479b85d612243cd49df929e16dc4ac891e932b3d047a185c113291ee624587b88d7b1af458a487193be21c2403c8071621175e23c837f058a175a3e8c7d1161d1ec63d88b108437081c10d45fb8e0617ea505c36b113914b6296852b1649282658c8ac302f5281e56e8674940b1224245818293f71fd433949f3821a06124f8cac3163527be773828493db172c33b49eb8c9e12524f4c03501e1221e3c5888693c727d4561867693b325a458d49d78e6a1aa2241c483090a060a4eac6230e5919461a983571649015602a86511615015e02b805b042127460428606923b3b4420dc91d1dc6106a4e6c9c704d127265168f42839f35740e78d5e80c7018c034821080bf017c032821090df1f2c43746619aba357c3448660938f1ffc3fe81849387008400f882e91c33c7c7928f3b0e821d0c0d288b5080e1bfc47085f49383226c58349bf8c722f5c36648d791aa235c1eb43579cee0d5c73c43638ab6231436943539cf239dc1a98363137b2c4c3128b10861f39dc312830f16210d9e73b8b8d1cf10d5e1b3835716251be637c828293772c3c3af88990cf508d658786390d9a0d645eb823493733cd47908f248d5b193c35649b388562c52479cb0f04d22f0433d42fd89ca059442a42f185fa0bc458988f3162126c64098129025e12624d7c0b9030d01861068061042522ae6cf8db4849b150c26b8b811305085e2d3808b042d00264558008848f09341238b2489df08fc27749a986ea26962cd858c9343134405884d8933b2c6439c84fa933729d453d860a86f72c6c2de81d90b090b861bd829905c2221a4ccc035063107e658981f916fa0cda4cbc48907d926562798b24808f011c02580e8932701140c349919daa3d247738f39050a263e3608f2893172ddc1d149858a8613424c1c54309b11ee60c787b89303054c33c497f90022b7455d42a787b62df41ec4207854e081c5884979961e1f0c234496592ca2c624b9c881161125b64518003030d25963688bc70d21258e00183f5030d25860a5823f0939257e3af8b0892bb05a4268495b829e130a4abca6114a52556131820c92a310f41cf494d808600ac0dd494b806e061a450cb19030a1d644504331962e178c102410f821e05d419849419cc22c4c7408e830c4a3934377417d8eee2c2a08ac6b7022a05f40c4493f81d6017c07645338e1614ca04bc20d012e0842190cb11053e0c8249ec64f0ccd1e6e1b682c50f35) (ReplayFast.packedGroup 6 0x263c7928f391e6a3d247a285f5077d2fe633d8bc30d992d6e7418b5a97ef0b8c43c4bf5963607944fd4bf39caa2f725f1cbe31b692fbe58b836b0856108245bc8b7162d2ece15f81868cab05940c346418c8219b22f7c06907ad101e66f8cdd176620ba1dfc3bf0bde069432a823b080e095a5f4ca2f0e0d2f965648b1a97c718ec6cb495992b217da5f0c0050e2d091e1a985f7048e1bb25efc2811e71254e73b89531cf1256648f86ec928339345888b131cc6179c5ba47319cee39e44ac87308b5f16bc16e436796b60d9c4a04bdd9cd62eda4e0cbd713812f6e47782f110f22c4a5ebc0cd04d12f565408a4a97a7116c6da4bd18af215941064a87819a09a2459c55313ea195c459877711de2a1a1fccec71d920fc41fc8b24822f2c6c2dd8116979f04b44d84bcb83ca06fc32b460184ca18025e4cdcf04e12f1e7a084c31e852f164e3889b11e52a1e5438b0a978307cc2ad8a4e977f359c5ab4bbd94962fbc5234bbb8ab606fc527446d875e11b21f6c8eb07d92bde0fd8af686430d041904a15963627d450a4bb99e3e3acc75f872913aa2c6475387531d7627bc78f8283131e3d047a1885b11c213dc3eac7d512392bd64ea89ef1da2263c20d88e0887f166c21f438987122bd25dbce8116b52ed6042820a916f0b8c45b49c587ea337c66e882f138a2ece0ce871686b70d6c5464bb1811619725d7c2f117512eae0ee81df03052ea658b838110f12e9e064807a90f321e458b42f185e22c5a5b5cb6b04612e9640088f2974711746c5449b8936292a5cfc89f13d5247e22e86e48d2b3b1c76483fb123d00f634a803c960717bc32a84068de32c0c378484d8b7e21325cdce571cd5247e4e5891e973339ac75d8b979d022d6c75344fd958613f25c9c8cd15e52916587889914892e4675d891c84cf372c133493b88ba362c6cf43df87be2b3449d4b8f8bea22f25c6c5a316490b06160829290c321845ad484d890621321bcc379162d2e264668ac3027d2e1e7a08b511e852e1612f826107ed1dbe4fa876e8dff3aa475d87c70dfe3b420e9ca2f030a19240e94849824e21225c1c76b12ad19fe362867e970300d4018495b9632165c4ad4b7f945e2df2342c69d0d092df644f861f17aa18e25bdc67f0309092e125827f0de22dde2f38e4a834f10dc0d34b758dde1bc25b9cb1108660c624fdcb1b159227ea5b8cb0f100226ea5b7cb0f0ed61fd436641f783ee17ac75986330df12db60b085b296d3053c3554b5f9cee1f9c73c490f8726243a4abc8ef12ad1e8640087a08ba7062c2e94b5d900a1aa63a486a8898f131c58c42ad87020ab2430ce6316262c4472685e710c11d564628754966317fc45e496380ce061a3eec3fb030e0fd676383f51d911f567638ec907f6258c25744fd919a13f22e6c7d50fba0622081c5cd0b7a19da01ec105020614cc3368bb300791b765dd866c829b2c2c3bb8b130c9e227c4f0849502360534280411787020962088c111022e1b723f4cb1b06ea1fa2591c19703112bf60b2818c9487290c3394a7786d6081245ac5010d65209e0fd832a902b092c37846b396260a3c5d986b28e63253c0c446ff87d63a722f6c6ff080d0a0e59888b483ef29dc57e8b230e620a0c41381f7102a17b476f48e19662238246ecb2315fa2372378ca770de11c8653b8720885b29dc216427395fa2c8c139424b95fa2c8c12546e995fa2c8c374457d95fa2c8c2be45eb94ee2c8c57e87310bd5097657e825c8b9f2bf459185ce84ef2bf4591827684df2bf413741ab95fa06aa22ecb2308b9112e5918afd089509d6591827480172c8c0058d7f1b25069659881a4880f2cc42034b5b94ee3a5a5accb231af92d5e5918d7a96a729dc74c4427962e109c59284430845162e2ba85970ce510263bb8a5913ea23bc204445988b219c22c1cb1b0b162dbc2c1427f964629dc57e82730de22ccc13f48bd96621c0445e4b518986065c45147bd8aea2d2c493415782ca08fc2ce87bd0465051e0a3815709f52d3e002886e941b2d2c5064b4d94b61dac5244b4b9586022c58a4b498986134a5a3c5c7151d2d16327813702352cfe585864f14fa1b72375c6eb04cd2cf60b884949677053c55b4b398f16163259bca5913ea292259ac67517e22a0a599ce6106ce398a598cf8f0b923e42597c2c7089a0cf2596c1710b922152595ca6107c52ca658b82f1019a0cac22685c316252c8e6b881db1ae5244e6cb8da312251b26099811f0d91131e2658b61098d2c86277854c963f11045884b1d913e231a586c5bf08f92c164c78f38933310f44cc4b038dde2c0637685f6812b025405182388f571bd437c43dd87ba2d441ef471b8b7e1eaa20fcb1708422e2c20f4609887a182238cccdf19ba1c6c38c8b269367286c4b489b3084105260a7814895ff242c58a4937926e2bf664e80cd193d2ad66c58d9f15692bee3958e6e95f323d447b818495ef060c57ac09f07a911f623e85e307022132579cb1914b21a42578c7f10fe60612577c08d01161b22576c78b058e2572575c77d0d51182658a82a5125110c658c82a10c122d842654427884e10c248fc3f5138a247a574cb19030e0a8c16b45b79cee16dc73c4ae784ce36d46e549df9cee277c73c409d813a061a133c73104cd17de39885f684e31cc4138470d8e621c320f3c73103cd09ce39882728497)))) (q (q (ReplayFast.packedGroup 6 0x1a4461f8007161206a421a4297852e265a22ec0311611112e49b87031aaa2efc6c5844b156a1172643c48b09121f8a642c2c509122d1a45ec5f51179320e2f185909903296c5244c7f8a3a29443b3409183ae13bc0484c498a3a11fa2e7cd970b9d30f636287d088ff11fc6244c1b9c96306a2afc49308ee1b72041c0830abd21ae6ae8d5f1612197c585886b187931f6400867c98b32c5c3f1842f06d60f3a5e9cc59162d2a0e3df846e91c30dd454146eb9e62238222ec9370e0635545df85f108ba2f4c6c0857d08b61baa63dc0cd0dbd2fde0b882c909a121b62ff886d17ee3d1a481c635120500c601882f9162d0b762de82dc806300c423a866298f3126415e84da98ef1f0c6054c75889a011402681fb07bd31ce0a884e5098931b658d8ac318d92e0e0f28b82984f058462b8c268c0705b43014c718f3206122d5c3bf00ad149644f85aa834f14942ee8261034d31be31b855898db1d643394c6b829e1272634c14f0305319e4a086f4989b0af426e4451962223bc2284383870606d23c4cb19189a050a33bc8c50f11172e58d86730cee076c2e54c65809a060a631c4330fc6212a0e3c3930ce500c658b80310cc6122c24481c698c322c44e8806707ad0b061bf82c098af0d0462b4c5f885a1c8a4e2cec7138a3b2262ec34500d9316e44d8c5a8063198c28a8030812302443f0435189de0d44546403196322c444668663162e21e41bf848b006106a644181a898b71ffc3e84c598fc60f3a34dc87b0e7a1a6a62bc2bb067931561138936946f098c51b4c538f961a8a628c1530d25313e15e8186989b044c5a84383814e06ea018c44d0fc621e445b8379070607ec5888439184601340188a6103ea00e41d6405789de015c0c3414983aa0522625c085017d31260c181d70291071e28e81c7030531064408c40988f05a40fd4873910221ca622cb1914d61ccc4ff830a940f2c6c4008a06988713bc0978a8c845305b44c142218452088424e4c4185561b3261ec1c5030d02de05b8c3c939f0d6461a4337808a0cda346cb1914b627d427d41a9939e1a320ccc12f030d01be0cc81a900dd30fe27984ed164930f605684d2946f28dc4aa4c378fc6108255fc0b7015a30da346cabf0d19278e4f18b1a98772c94546825f042130e604d820a986f05b426b4c3591021afc36f433f830e0a2c022833e90db3cc41e1886c9847064461146b58d6a2c42619c87b0cf530c669c822695a316ec56849c982c6260a376c9c91e8101e60ef807884f3271c5c44057810a015a0e0cea91e3e070475d841b1dae27bc13c86ec985f07642df82dc985b098c44080ea985716f40b6822e922b16f448a48ab9b1222ac13342278bf62efc1138b568673226c19c4c299632054424e80a3099128662dd8a188cb7058c2728854877f08fc32d42859d6607043a9841b050a0efa613cc250b65023e048808e984b01141a381f89847063c0c1465b82a212720e3c04d0cb5070e0e181c7030d302e3fa887b14db1b345e1867a84e336d413843ed87da060a4a4c493148d1d164a48b868b5f163c2d7424f8e56302a0c6c24f03191cbe3a2872f14d9126e49b849a82132c1c44d8108885310a4221841e98433a143904b279d3a1bd22c4c589164d18ee580863b171d307e58d84770b760b7260ec6251c99126e2fd8bbe85eb126c52342c185ea0b0260dcb131cc218945ba4c1980aa0bda60bc42910252e66219884a93532c4c73185e717b921fe72a8b9884af21fc33d41a78b46069a0d2c1a504ad11560ec89a8827f04ec09a86bc822b04fc08a84548d0326d434086bc982b3b441424bfb9616227c5fd4c13907e39ba608ced30509072e3b881ca871316fc1c441118222062238bccdf0e2e3372320cb07161604443204109960e1a844f0810903a5031e0638b248eab27dc3aa4c0f91d60f3a606c1ab0be1302e7378c099d0a2d625f9cbf31d4d301e2cd808b04210e46583864f11520e425fbcf1f0df5287637b8a1c97a736046c4862917a52fa646d86fe978b3b0476a437b88ee165c1bd4b8f9b0215f4580845a96a72c1c0668b0c95db166c1bd435b951a0d841ad496d9e8225b47a148e18502238479c83c31e921d045c74a198026003c576403d807a2c1a3d0c0e701f628623aec8810f411c3607d88050eb909ee386827a83cf079c13d47118e1a1c4211dc1e70e2106960d2823a8e432d4c3904bb196a63ab25accb531d5507a60f48b5884e337441384b579ad22d5a426c42f176115160ec884c8407080c2a24b8997d22c3a5bfcbc5161d2df65bf8b0e8a43098c2904a6794ce2c5a59acbf7162d13f627e8b14887f10fc58d4b0d96fa2c3a53bca77162d259e5c48b148eab259c3aa499993322c42571cb35163529a60ec8b0c925b29a458b48f195c62c2a35cc0e30d7120c61f485c706d6113404c82c707c10d8e07383628dfb004437e46d381f21b4a281ca810a05193623c864c8f3323c449646ff92de20c21b6c36d0f31070637f81c08ddb263c47045f78dda17da602c41b0dee3b42601c1f315f2292a600c1df00fe083239ac7350db92f8666f8cdd17c220ba5f1c1530db9173e2e785f6846f08bc02d8236956b2f8c55a435b86b613ba5ffc15304191b7658c8a59119a13ea29ac5bf16d914ce58385330dba14d25fec45d0c511bb6374845b0dd92fee3238494877f) (q (ReplayFast.packedGroup 6 0x32d6585854f02da287a49fc1db0d59196649f86590f61031e06780c6995727d465543d9857e0f941ec409d813a32c60b18186995f2c6c4b78c6c995b2c6c4b48c6c99572b145364ca983ca2c6a653c5750aca1a1a496c92d162d024e23a8092994b2c6c2ca847705b9234e05286a1046522ee4698186908322ec4204ca380b21f825b5cb6b045d328620d87c187d63b423b4c7690f811d5647d8754993f2c243e186988a6b076429a4c9d83ca211257bc5c715ed11b63d78ec71d9218cc2364c7384c61b7a631cb1b090e178c08b4ba58bc22e925a6cb11169a1ada613c6bf160d2e9622782528e9f0b1c3a741f5974a07d2107c5a7041d237646e8b0892670b1c1eb488b96322b1c5bc8c348fb7061432387da8a6307a469c81ea872f2c444458530872b309c5894091872e0e5200ac01501211f3e47787ce87db07ec1f6427783b224ca0e9c1f303a5099e13b826698b7318c58b4c4198822c3a570cae1162922565878895187901f617c807c86bb21ec1ae4c5798ae2c4a605cc0b161d30d66398b18985f316c58745258d7e1492612cc2f163516be2d78b1a86730ce4583442988522c5a576cc35161d2ae66128b128d031a0458a425784ae2c3a538caed163529b658d868717da19ca4dfcab9163506a653881a8829312040a4496b937e2c3a356ca6d161d0dee1bd8b1a8d0b25ac342424984923b1a113c22716110e863568b12811302241d04c9b803a00644354c998046007c43543d78b8e0f5a26ec7af0932061c15f84dc821304240c24c9786b2226c1174c95962a0a7c1f283a685a7154c2e382d2992700e40754c918b8e11c2647c2d107b9323615f84d490eb21d45874c8b94c21d8c5254c7d93ea27225ffc33d00760cca14cc29916292d0663e8b1a88cf067423347e98aa6293a155c2ab1629118614582e6838f071c58d409d837a00bc04e42e796260b9c5a0833c872b081c1ca8bff09f50ade58a82a508c10a5614a82b68c5f227c5eb43c196362eac3f442ab8b36076464441bf96122c3c440863714c206fc4048393055618bc1e086de99132c54045839f0746025c05a8056963b2c745874c8394fa255a598cf451ef62cc25b3c4db16ce135a496c76712592e4e5c983a698f32c540458781073e30c658c89f513a52f3e0f9818515f228bc3e042499d920fec1244569960e191c3638568975b2c54152878085330a641cf4ba585f22c4a383cb0f03e620040668706936326c45e7812709312e4e103868a97172e94587420f8112083a5a6cbad0d1518be47b81f30c5d2cde58a859b06ea0e7a300c1d90c012bf60ec8a8d042506d616484d2805f06f401781b495c302241f483a2940f281c58d4acb94b62c224a8cb15054a022c4a84ab58fc624040c14a9593ea2d32543cc311611281e5038bf111cd29be3ac8b1a933b2c5421e803715c91bae7bd86ea83eb2c4c22681f4862b267418a869094bb0af454248458ed621124e9c5750b361a1a444ca6f1111272652c858693272a54268498b8ed62c22423c5e3162d1f9e63c81868ea30b1c54d4741852a0ae216bcb19030e0a8416b444b961e1fd43a842859d661d4c4f78f311e42263c79c8b190e820f0c14242678896099a3e7c1e514c20cba397c18709322722359c26301dd1ac6769841a86bb098c045820c839b07340db435b847e09041ad835d06ca061a1a5c34b15190b7616e8b1a8253021c21d812901d10e8658a898b0741189e6c489131b4a189a0e2c7cf038a2c2a357c0550c9e07d222ec2a5075108264e9820887171264128c18709de2bf2003cb07163227d40038251058e2c4c30a8b0884a32c64128816312d22c5c40089f517d62b2c003896f12e207cc50d845d163225a458b880113ea2fac565896f12e207cc0038a1b07161854584438b9626113444e807d0715117622e89f50c2a2c2222ecb13089a01f41c189930665074e28081d288070394397438b81720cf2128cb1913ea001c5f5880115960e2c58c89f5000e094430a8b088717134c1638b130c2a2c221c1c44d058e2b32128c969162e200458c89f517d62b2c4b7897103e6226c543800714362c4c22682c7159a01f42108333008a130c05384331621029e5c98b1880fb0bc41718b371621001e4b7897103e62c5c5f588010a0e17745c585e10a36145422e8b13000e0fcc2218403160e226c5c48a6d108e03940ca8a0319062b2c56b816d1342093426882c9058a2c24605888310ee0e2c43b8883049a098c5898869102601f443b8883162623bc5c183270be629cc3588ab300aa322c05381b480fb2c441c187e7063623fc0368037030612c425a818700fa09421c5cb19188a1ccc52d868d0286081c61f806d0fce0e0a128c25104150e0e589838b070628fc35743838be61ac402a8382871701543278382800f05b428a8beb162e286c4b7897103e620044e0841f08662c4422e8b1302ba10e421485e10bba093455a8813000e2c1c5c48a0319062b2c1c5898514ba28e416484350d650e2e5f58b170a2a200456589850592320c12685dd0bc2286c4b7897103e62704214845d1626107c21c843302ba2c4455a8813000e146c5708a5314e62c240d484350716322c05381b519122c1a645cb1303762c1c644c05513ba1ac255acb11162e286c4b7897103e620044e0842917d617842ee8b1913ea06cc52c88cd1906) (ReplayFast.packedGroup 6 0xefa5cccb1708660bb4192495b95f22112242c48512b518ee4228b108b9f18ec2e74577884215dc192457b8ae615ec1e7495192a22c42486cb99162d221658b8381108e221209dc90d0275341e051849c8f8f1bdc3e343cd908e15d456183cd0b192f365888b1916122f345498aaf01da14bc01b82a10b5525563c98b089023054c046881112a9020658b844d061a020441e4d0586b21f4264acb1506d63252545c03116292236545888c9a071dac6054d01963625a456e89be99ff2c5c226883699fb00e434c455d8b761572165c3810595085e0a884ef042d1f0674f8b150dee1f0267dcb1b13532c3c35f846a89eb3d047a18a3309ea1fac584436793520d9c5db411582be045255bc08b156d33e6033893285bb2c6c2cb847703b20b7267bca010ba92eb642384870b191bbe5db8b5b16661bba56fcb15087a2eb214ccadf053133d62a881ec99e715e42bf82f110f133c61618a8499df175452482f103d925de58d8977140d33b62318031161520860ed8359104216ca60fcb1b0b2e307a675c799188a061234fc69f0d4533a658c873312ca230c0c24ce785da178c28f4ce585922d1a1b6c30106d9338e0b284e509a91dce58787731012187a64fc1db019a187a318cb0901ce038c5358631193d02765858543013933862a98055126a07b265cc0cd04d126061b78980982f154c2a18bbc973f398c589853f0e3e2ddc39549c985e20b8c4e48b1095c720f45ff4a298542061a4f5c59718490d361a6834a83db2c4c22681ec8ba728040f28a030ba512ae32784aa92bf27d42ea47838f1a1e0c524493d8f261aa245acb0b1a96197c22b47798c4e2f2238ec87b16110e56589844d07291c4e25c84bf16e5084e5cf8b0a81130b44044818680ef15d45628ac3162a13bc5148077042514261788a810a12161a384cbff030d19661ef84da88cf119c124409d96160c7451a80b1013917c63b58b088b070af42718b668adb10bc5e9453f8e261c745998e6e8a2724f458344b1926e17c2255c9e10e1111862ed85df1649115e6aa8bbe85d72c5c475843317a50a4e1758292886f2c44023803712550da62d383be837b172450d856d15c5028601780a103790a5e589802100461182076c0ed01661962105c437182d07861148b6709aa05c466f40d5961e115c58580d50ebe2c2206ac5c708ea0a5c0ea816b16d2144c22b8b0b052e11d42e3816b115a2c4c53e8b0f08ae2c2c58380cb03c2160c14b81d5161211d42e3816b115a082c24c814f032a2d5406a80cd0ef10356588852705da07445898b0f160e227c63d81a7019a2d5423a84ab096228dc24e80d50ef22c4418d836906b614fc268861f0592202c45a45138a2613623bccb13161e2c1c3cc861f10161f3a14bcb0f160e115c58580cb03c2033406485c708ea060c00085d716221de422b80c90196060c3b381fb052e0b145878b071616227c105817102ca061c66f895f089a33545ff495f961633545894779915a2c4c327861f11de1f4c584420b961e115c5858b07113e032c2c1895f034e03242e3847501320214120820b019a07540b58b69029e08543bc8c7284171d9c0fd8183058a265c29c8cb902e2082c585889f08ea12c45b385530a822c4c3bb89ea8417082c25a8b0916ce1d7c66fc5530a8227ac589495f819a257c6394cb9858a021423a884309aa14fc25a89b10962082c05f825f07ed160e22b8b0f019a2c1c58580cb03c21fd43bb861e83c32c2c44f85c708ea2c6c0f083810bc60c0416289970b0612c43bb8cb916ce1354589855302e227aa22bc0c90196321423f42ad961e227c22b41e19636178c0f082ac886310c427746cf961e226c3674a198aa2286266ecda31b71336e5ff83de98df29846374cd98ab632025eecb131cc218945ee41e396360dbc0f14cd780b601a41ed46a78d4e2c6266aca7d13d51ef656187bc95ff154c5ff47eb8fd62bfa647c36b191d315e2268c5688c311342304cd390021a1a4d2c57516960e7a19aca5b06690f8e52d83e2814f2c6456180a6930316ec4d246a782a626045f886a68a97154c2a583e299a3054c10384fa867f02f419f4ccf855a2c6a18fc207063d02760b6802f122a30ac02d809c8c6f18dc5844ccd851a0a6219bcb130516154419b88ba97c7084410a857517c52bce1a08af299972c54045859b0531332657c8c7c998b2c4c73180d30e3d1fbe3f78b06995732ac58d4a9382a22a4a230cb1305c61182531c5c914c521ce3b5887293d727ac5854cc390f6022c59d488f8a4e223a660c043063d1f664bb87d8997f280c0f2832d0fb1246e095808701d11f5e58a836b0fad18de31b869888471134211461982da1862333c14f123504460ad811088d32c3c3b58468823304dc333811903110b0610382c08ec31d843544cbd82ca136263bcb0f0ed6302a5e6cc77161d2bce14f831e8d3f2f3434f45398a72137c5b346098932130c5794061829e005c5d5859700c116e63048b14827704ec09a85b899772c1c4f083389973150424386e2859716ec165487d961e21f457886cc996f29f458582c505a5273644c89cc851310bc1444c3381961f8c0eb816704711796587876b11361792591c1d9093917963f68c32818f012c05d85e5018d016602c806504612bfe3448b2310d522a6583864f13c222a435086688cdf02340458aff0cdd))) (q (q (ReplayFast.packedGroup 6 0x171c2668b0b162e05e4583806718c505e63bb8b0e80cf2c5c22682f90b8e133458586af0132065c23a88ad02e20b1c41a853900ce076c11182190a8e2c3c44f88e317ce125451c8a3f0d5a23cc13181a7136202fc30380f313a20fdc01c828702f21732033cb0f162e113417c85c7099a2c2c3578475115a05c444f8495147e28f451c82c70a821ae419e833311c61c4c04c819700321d3c100897f164213bc1318137046a2c7435f800112de1474584818310de009445f813d0692235c03380f1041210cc35b497f962e2b243fa888513f629b450d83828e272c544188b168e1f03b4297803714510d8e16483628c7710cc58b4637961229ac31b462183ca1eca2fdc0f701f2202c62044318482126421845f18b3e2e32263cb1908ea131a29dc501144912fe17882e30c7512ee0ed835904d112e62fd8bbf16ae29fc258449f961e1ddc5864361809e00ec1b0879f036d0a0e74e8b151e620a0a1dbc51d11d50d0e28e88ea82c32c1c07580f50d7e1c3c1db408f8ed62c22036c9f516220b8c219806d093e12e42f884bd0976127447c85030b0613ba036cb1105c610cc04783bf00da0a84260849d04820584277406d811e2c44171843303a22dcc0368b09068216ac277826304aa1dac52d8cfc82c30a2c06dc0370f61023e58882e3086615d406d84bf02c22d842cf84a309661c4c4bf81d100da172401a83410686215417e816b0516233c12f853b11b21884070808f03050a26045828899df2c04435891e8ccb34e43324ceb97fa2b9c22d4781885e1e02674cd390355337e226801d0576323a5f7c44d05c62fba66acd390dc9315e58a87810b4e0a7451b814f0fc530de58982e318ad2fee61b8b168587122416188a6906b15045b3477594d620d234dcb0b0eea2fea21fcb1b0b7610fa1aac69b16110d2e1a5835509dd0d465e48b9e86970d2c1a84cc397c6244a5bcc4b1123d13261588eb283832dd40e044c589922de42624cb79b2e116c65acd9f04e132be3bb8268835706ac5df8b5714fe30325d8c69f1aaa2d5c45a8d3b1819126e5848d390cbe126a3e1c2750f85205e46e8be304fa244c40b4b599d0e2d625adce8717611c867438720907f3a145d8427384e62d6a29fc83f0a7d327e41f8e708e571cac29f4c738e5639c2298c5311b192fae2988d8e801714c400541e983d236325f1c1e91b1d23760f4800a8c53237431446e591ba1b9249bc8dd1b1517ee49b85fa8e0724dc38141ab835617ea337c6e119dd02260448b148a9b15345f140e381c619ba45dc8bb162527365b28b1303da05a441e46d199d21b422b6c56d162d223e23a888e908303ec4204805939a2c3a3edca2f0fb5005600c80148807201420149c985f227225f3c777193d2f362a18cde96df098c66149a595862692333c1d50ccd0c861908b1087c727d41f14b2981f232ba575c0cd085109de23b827695272dbc58744599a062c3a1dbc459160d01860078060826f03346394111826e0442113c9370e0607a46e08b07161234e443d8227076e1fb43b586ac8f2b211458443b7876e1e52543c37305311f0e13e87c28f2b079c3ca8bc892f323bc3d948179792079a3e1c77903cd174653e85d08f2b363c48945c38a62170a383cd9708b61c122e7c8fd0b9d1ae666a8b0a8d3f06ac381462f93ea18522e7c6490d71170e6e0823b076e2a1c49b45459b2e116c66e44cd82da288a21bc2a100d90ede0058d8f04f90abe2988d810016363413e4295962a0dd456f42398d3e2c22100c4750b0505862ba8597137d027658b8161161e2c2455484cd1626211c30a8b190b522c443b6897112de1f0c2b285730af22ab404e8201047206545888b0f0f86098c4408433160e270428e88eb179908e63568b06840302744b78971155a2c2458787c317122c1a04ec96f12e22c5c5568aa9161213340b08b0f1626211c30a8b190b522c443b687c30baa176c2ef85650ae615e404e8b0f0f8608040b8816d15d62c2c3c98b1d160d08060ca8b0f040225e435f8b0684032c6458885d7161e10cc3f1823906b20c1c131887b155e2a4c28e82d711d6080211ccb110866175c157823911d6060c1ad88fe813b242c04e8b06840300dc076416192e225bc5848b0f0f86173c0ca84cd16262aa45568b1717d6286c3ca82f111de2f9c5948b1112f209a4366835904c605742e18bd3160e0324065862f0e0e076458581610b7e151458c82b307c61ccc0b884970d1a1ebc11c8295076e081c0c38201086d1e564b8896f16122c3c3e185cf032a13345898aa9155a2c5c50d8b07102e1e5431787e31616321452387df196d205e5878b171622205c6758a6892d31e1c36d4795962e10cc45c83cf15820ba41778b191756165c16545cf899a2c4c5848aa9155a2c5c4b8896f12162c1c04ec3e7161e14040c586ad088e2e240e98a2f16161e5428e81d91a0a29245298497196e308c04e457d8afa173a266cb09155225a44b8896f143632d45888b17089a221440b83e714c20bc45d788ef15f2195c2b9856b188a154c2668b17032a15ac2b9888507ce196c68544cd961612345078ad1099a336a685c6e3058e31d46774cb5962e2c24556897112de286c171890d10f215cc5878b070f86033430f86631615306e60d8b1096df21ec5b74b1f93622c2c136816d196a016424c46078c0e2c7c0774d0983b2) (ReplayFast.packedGroup 6 0x151413a87071b822f2413d80e1163227d4432886310be076c02e8b07118e1294726872b085a2c5475980cd08b6365c7a88cc704e605b46748d891b3e2b9c72a8c9f050618bc58442839c9a395476e85c71e3e2c4c7318861121a11347358b5b1d4e0e042368ebf1d763dec391875315e909ce0418e9d10021fd46c0870303d2151413a87071b822f2413d80e1163227d4432886310be2024405805d160e231c2528e4d0e5610b458a8edd019a116c6cb8f511616044c3088d891626398c6cf85e7121a2bec5738381181221847bd8f311771040e25c88b51a750386070872d160d0386405880902060bc457c8501162e2c4c070834701b5038607086bf160d0386400805d10162024081850116262c5c76e8af905e2020c6e08865019a1fd40ed890d116e0e047bd8b130bce3a747268e631b021c0c0f4854517922bec60483c30b8e09d4383823b0e3e10b47a884cd1616352c07086e1161234e424d865f14b612c46c48f2119d6218414140e188662c4c16385c7089a30dc19e82730b6a0d1404c8c6101c22e1449940db8866036a081c10310ca291c2a9805d162e2c4c16388010b8e076c22682e3186e2ffc19e85b5068a09cc04c8933160e033435f863b116e03845c28c6084e72ffc45d8499036b0594269410390ca29245408a470aa6020c74e8b1500ba3acc6e0885f10c6033440087f51b0209d4383845b1b2e202c40481db1ea218445858d4d0b8e13340b68b070a62331c73087af118e1afc58b85451dba25bc6598bc90c761474584810304f633a44228f211b1239346cf872b15f634e4573842d1caa39ac5ac8ebf0e52275413982ef006a23fc468831900961b4c24c81b484e71efc648886910d620bc2db8273102a0a12041c86510be218c066880b1012076c0418371162614041af8b11160e231c3968b17000233dc5408b0919022c6414383b7854a0bbc4cc435f960e202c4048371162614041af4371819a202c404834916222be4583835f8e5a2114584434997de2c5a02ec05d0d7e2c1a143cb1903061efc0a7860c8447197c10ccc0d123d06de3e0841a80bb202c404805d15f22c24422872d160d017602e8b06827b0a9432e41139a962ec2081c6151611017640087f51b8206dc432885f10c603344058809118e1cb402e81db1b2e2c5c76e8d810e0607a42a28bc91622393413a870704f61cac0818a810866116c5848d3914b612e458c8f211b12367c5738e55193e044c7bd85bd08ee165c2188c291646053c1db813d0a0218445238b0b0aa605b426e413d84322c4a089ce4d08b6360425c8d891b3e2b9c72a83c312ea2c447a88113162210cc04585a7054a0da432e41139d3a10b40898e771cf22ccc2f3835f1cd62c4c5ac8611129e0a0c6a687eb04460d9a089ce9d1c9a12e46c48d9f15ce39541e18b111ea230241418861176e140430888db0bfa39ac09e8d4d1602398425882e3013e044a111c4b112b1044e3f5891e82072c2452d85b91631037e6048b5900db2ccc735405d8e5a219452785530baa2c4458b8c371622219439685d51626179c6e088010fea360438181e90a8a2f247268e6315f6116c6cb8d39097236246cf8ae710c220fc13a870704f61cac610811310c6217c463897502062c24524816f05e22c5c21981b71dba03340ed8f5109de08647bd8223007233f42ac815304aa01741e185a705063c8403688b680bb3dec5888b130bce360438181e90a8a2f247268e6315f6116c6cb84b91b12367c5738861107e09d4383827b0e56308458b8b191e3e1a441438bc700ba0984467405d88663d045e38b870b8213cc46787cb04be037c58587e100ba172a143c4b91b12367c573886116262c4476e8b1717de0a0a111c801019a218c4328b17162210cc42f88c712ea1cb452482f10baa2c4c0898103036e13bc10c8a4f03b6088c468405d84da01743cf84451221088e5898b17137e26ac4d3890d19c20f1c33482330256195210ccb17089a15da089ca9f0aea2c44432872d0baa2c4c2f38dc110021fd46c0870303d215145e48e4d1cc62bec22d8d971a7212e46c48d9f15ce218441f82750e0e09ec3958c21149e154c42f8a4905e21b1c58b81b7019a202c40481db1ea2044c67e8255186e13ba089c57508b636046598d39097236246cf8ae710c22c4c5888edd04320d04277849d04aa044c2338725044620ec5618151029e3c8441789d5198e1b9458089411d523b0476a89ef0dd6106c76881f90ded088e58b8bef1629086658b8b1108661ec458c8ac317de2c520fcc0811d3906de58b8865019a202c40481b7161608641118b11006e10cc468802d00962c1c39686110c1e0c6c28181f88447202c4048af9160e1cb44228b0884331afc58341b79016202458386c7036e00dc5888223161106de4328b17036e2c4c58386c70e5a0864588834708660b8c18d85031571088e57c8c9c8433202c4048af9193a2c220dbc809050e202440588650a022c5c0668a01160e1afc10c822319ee2a044ba88db0da628040db804b062e21145844287945e2c1a0dbc22311a1010e021802b036d088e219842f16222fa458a4219806e1e54588420199022c620bccb09108a2c3a04fcb11068210da041c09f06e2020a033cb07161e0b1c23a883500ce12642e388ad02e213345858541113e2c5c17c844d0eee1ae45ff4067810a)) (q (ReplayFast.packedGroup 6 0x2d5462b44318b922d2210bc431163106d600d82168027004c0da40e381ee038a136c5c504d919e633c8b18839b073458745138a262c1a2fec76319050d362fe8b1486970d341a546e18046337a06dc0db162117ee2fd8b0e8c5303dc07d876081f303e44204015801a0052201c0fb08050a5e14b8b12890b121458c44c5898a2c622f2c5e50c51199e23d86668dab039c59446318dc20aea2f2c4b9126d16ce6378b08857323ac15c406d96122c5c0368b19160e31dc1bd44bf85c60fcc210423784be204a117c5510f81073643d876b0d5904761ac85b2821b10b4392410b891e33c2036c06d1182042c2a88b0914b61dac1aa887b046e16f40b6810d092627dc4fc831d14ba2c1c0ec8b7d145e073431c410d80da1b54460811d15a6042c2a88b090ed6185c52d873d10f632040868b07045e2fe211bcb090bca2c1a117caf1118a13ec51384771179047658b806d1182042c08e87df0cc5047658a8b1700da1b544608375085e042c584876b0e7a21ec11787f3023a1134210422f97f22c1a0e6c359046e24540518187008a073208ecb0905c612fc58886310ab5042e36a8b091626042c249861482172c2436a8b130ed6185c03688c10ed21d54560810b16262c2436a8ac100da1da43aa8ad30ed6185c39e887b0fda1b3433d811d103a2062085c7a70fe62bc4280810b177a22340b685bd03b601b443d863906b20f4c11747a796121dac43d86ad160d1da636a8b09162618bc58b8a71162909665888e4b04b11b5658b86d500da178c46046e985922d1a36ac6d500da121c46046d5962e1b540ed87f5199d1b56584887b0ed61ab45834679919628cc33c46af9caa2f7475345a58f1633c40c145a18fe2275a25bc8fd17790e161c28b1480db2c240368459160d12964ca812712d909b61368ba486bf11d42e382bf09c60d7a1ddc5a50b422c92127ce4b16222c4c7308625049d0e260c382bf0cb1096672a8bdc812b3d047a1885b09ee2f82036cb1b071201b404a84870b7609621c4c06d1636178c58b436f8bc62c5a169c7a70da901b6584806d096e2c6c58b844d143215441638389146a133441e8493091e2c6430a892484cf0b1c57b42278132335c3f041c193ee129204ac381162d01b60368b1116122c4c25b88ef0ed621ec58387990d5a1fcc3e38b1906f62c5a036c4b7163601b458a836f16122c4c0ec8ca516321854249843e80db12dc58d8b1300da2844584876b160e173c35f887d012a12dc16e4095963227dc30a406d896e2c6c584876b10f637042df8e6116263df47a88cb3044e1c0c0e08b191582185424989f7126605b46cb8edd160e2fe40ec8a2f16fa1fcc578885f0c7235342808769198e0d6464b8bbd182e393411b88bf05a6268418e886b19860eec04a8d3917923b1c41782670dd21cac57d806c838312dc1bd8b1680db3cc47598e5500da1c8c0e08b01048917de3bb8a7d1779070678f89d51caa39ac759836716b63afc0e08f1f1632235c07e8b870d5d101e20385f691db2c642cb88ed05ad24ce2f28b0691872c6c1c085d71756307a357c6950d5d0aee7308b131826230a153c09907d20a9a14bc2bb052d2496163855106660e24632438587020e143bd44b7960e2c243b58c0a895312a425b48438f7e210a186c44d061907ce0f98b8892230e041c2888686cf395c73583669207165c44548ed9632165c5634815983a2052203c10704e6101a46dc2bf09c6134a122cdad048a36aa139c0230042034a07ec0fd01fe09ca083c105020e09ca46bc0190036034a461cc09183a037a460cb1b0fea32aa45fcd3909711eae58a8e9f07d61eaa45ec4e7063922ae3a081868f6f32645f047ad8f5a1edc52746778ab619da447ccf5162508665848d390d120862432c6ef1d4d218e3fa8b1a90c32c44171834701b5013e0278cc090bf2bc43248b06907f2e8c65b483b976e2d6a3e3ca590ab629223e0c65b0fcd1b8660986e081bf395406f479597462ff23c0cd89196913362e384cc8eaf0be425f4753943220f239cc4591635037e64f80de8d5f1cdc35747318bce093a2d9c89b046d13e62e484f90b651ca64f58b1a868b23b41a247138926141454085d488bb169c22e417d8aa615040be4513913e144a383cb190932131a375c591013a2aea315cb0b0f9618aa372cd9708b62562370cc0911822d6235bc45b11551abe4c888bc8937116c573441b8936106a32acb751396277a31dcb0914d61ce44378903031118363198eb31d75181e5638ae88bfb022c49245cd85a20dac1f045cb90f628da049c5430125170623b84708b6f008400f801904c621ec02b406580ca328a2d6c9c310d505f62a8817d148d156672a8c728a8f2c2443781890c6a08e229cc781162913fe72b85fc89e72a9c35644dd85e60644447449b8f8e1f02236c4d31742135a233c5ad0b1e2eb221bcaf316210dc60518c3886bf150c56742b983060a3415c434591861d5a143cb170fc622e2088cb070c9e044428942859e8228c47a1428396360cb4503427389fe1cc458885e71625034e06985b7137901b6610806d0e4106d6064893081c32c440c3828b01b5020e27281b480bb202c404805d16222be4583872d108a2c2202ecb1700ba1afc583405d81c22c644fa8865019a10cc02e803711a200b43378a5b161101760418e9d10021fd46c0870303d2) (ReplayFast.packedGroup 6 0x3acc74e8b1510521c1450886948fab3a7406f881d085a1f5240ece9d01be1f9474e8b1510521c1440e84ae9767303424d4b91914a2e5c5c84bb185fa1f9a5c8ca7f17611c265c88b08817702ec384461d8a8218725c8c63518a5091e41d82470ddd2d5e75983eb17211f064f7860d978a18343e04acf95ce06ac407491f87a6180a3dbc25d0f6d08666638d39181a08643dbccc7160e247c3db8cd4951314043b7470198a21a322ffcb570e7e1c042ff81a493232b3c42945ff8bda17fc7a28acf0df522f654488bc801726440054ba38a62002a5c5cbeb0015264645f8bea8f2b33a45f542458d6209144c841c582a2007c00d84990389126e3ca849a8f3f20a453f863317150e564f78bb286af2c4c17181d907290d4e1a9835704e6235c3cf853493a3214c4f78bdf13aa2e8a43fce631d66393422d8d9715ce21fc759891d0d6227446334423962e0e042114bb790522ec25d9c5e910192e867308b1317362e825d8c9d513de239a392c4ff10c91bd6392884f0e4119567308b131d3a2c5460a8c111d8e0fec32a86f491cf2c1439d88e684b3398412c48e78e862d6c4734423962e0b8c211415b94fa056a5d6cb9b09fe2e9673189bd1c992e8e7a28b858e7e17d45c24ba1907630743774b45946230745a2410b962601340858a1915ed266641d8b97133229fc3ea4b8d972e30744324b8b9d3e2e5a452c3eb0e490e763b5839c90e322944384b85960619140d24b798ab611225b1cf450bfd26661f5810c90bf1e544cc4449938e112219fc381067d1f564ea89ef0fa920365ef873f0ed2069439e8b5b101a17d2371cebb0dc61f0400d801f13de2f1c3eacb050e761d845ad885e8dc73aec3e089ef160a1cfc3b481a50e7a2d6c2fa885b0faa214a19fc551089a0b1c2dd86e315a21544171889d07060cfa2a4c549161d071600d801f0389004e58b800d00251c067a587008beb3d2c2fa45ff9e9617fa5b0cf490e011d867a4876096b73d242fa4b579e4e3cd23a5cf250e952d2672b8c9e96073d4458147699ea21da23a1cf510e8519167a886448e4f308439347218e421c9a216c42d0e4d1c8e61087228e4b1c8439246ef8dde2d6a5a2c6ef1d5128c65db8ea884ff098c366424b849609fa499c1d912650ae614f82b8836b008c0da41ed83da2c3a100c487040100f601e8b0693cb28c4587400993ca002200ac0210029100e07b8402967309ec3f94b3197921f0c3f945cd97661732224c44903090d9644086bf0b9e271c36741a38a7a0d940d14b29868a31c2197c501065d0e764e78b06817b134c05e839c8113325404445d18c62037c73185d11c992bde163844d15ed024e00f801b02c6024a1c4cbff15a20e22591ceb307d620a2406c3c310191eae75987aa88931d242244af596362bd433e46f1970e2f1c07e825b0de12bce798806715e52c8658d8ac31a012bd65f8867495e72f7c78f893695d30b1c5ff4827962e11344134ae192220e0a56cc2c70aa2134a567c3c31e3d2b1e3bf88f7149110fe24989f5087d2a9e37b8ca094ff0fac5e24a5f809a169252ec01900421ebc5b18b6c8e171ff43854a07961e1afc50349df8ed6297c2ea45498ee61ddc4ef861e84db15241364349869239823a0c741030528f658c8475127116b66c08d9708b616b4580403d8d7e226c01e4a3190121df43664a2b8b8e1eba128c01900360cda0d1c4df0a56068a0f6c89b1715071601181c504a101365898551009a0bec0f64a299632149c3834a21893231340c345e59b0234e42f28a20944f154c32543958b7e0e52510cae708b51f5e58a836b0b4e2b843eb818694233aec46b8b96940f22043b5896a93d7076c23449df90161842133c44d0bae099a0dfcb0f037e2c224ebc2630a99263e2a98a21141d1e962698b9d09a11b0e23d8a2a8b67352c4c78b0a837f1d8c2fd888114c216cc23281bf08d223cc36187a5179527466c083fb07ea091467749bd91de17da4ccc27108b5264613f86f4931f2c2469c865f16f1096612c8ea692ff175c0c1494f94b60cba499c59b0b7a0dd459c42f5929e0bd2107c241041d21b6793886c8e171ffc28044ab8d7e227c25546979e9224ca255c6970e1612aa436cf310e7e3cd47a58701034a21b42f6497b9b0213d448f845b16010a067938280902b1b945ba427f9cc22c4c40a827e92b32c2c5898b45160d253e0a788ea82071c0c081491397d6244a4a5c83d089a108249bcf491e4a3cd449948439086060a499c73b16610e9674e824e810f2c5404383e907490ede1db8b108a13022c42c4401962229844bd897d08010d9e284831680132b64004425986ce0962492ca6115f2161a473c5ed034923761dc83a291971fac22b48c191a227444a548bf9a7212e22facf510be922f67a485fe90732c644fb88388b5b247c2d68cd4901b3c7c42943ff962223bc4064201892611dc10043fd87fa0ffc592487d892611dc473485f8e7a0692420ca810aa9207675d80fd172d1fb679287ec8fe73984589871f183a1caa3f8cb47079620da357cb111c961aba37dc6fb1e8d0a061408f3a8e77263c39d47ed931e3cea3e0cec11dad1c9e75f87268e0b3afc76b427584ea1c1213ec8dd04f9002e005827c8f4f09d413e47439ef61d0a380cf7b0e0117b67bd85ec8ed33df43a147619efa1c0239ecf7d0bd904460888b0a8b8b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5423a85c908e22f64583872f010a226c183826310ee220c64980a90bae240462440a9962223bc5308b32810f2f64583812516162c3c44d808b085e17f43148087162202a4049813d011621641318306827b1f5c0d4830711de2984131887719262cca054c62917b22c1c21785fd01162c3c44d80a910b2098c18340a997b22c1c0438b11024a2c2c3148b1914d610bc1b5841f0bfa022c587889b0a8602a45878b110f32226c23586c516321d640928b0b02c6007c5888a6b161e2f6418388ef04c621dc4418c93086a201c34582070f7a0e9c36883b3086102a6168830711de098c43b8883192610d44038b92810f0494585806d1b022e8c6e08531198e33a43138bc915ba18a45ec8b0719fe2ce41b584290bfa32cc217808b07d63b74587889b0a86017c7598f3115b62b5c2e482050bc21774183851b0a2a098c43b8883185a148442c8b5f0b16021c217808b0279021e78f85f31d3e325462f89d5010e007c0b180a109b202a427584f11649021e74f8e61011620bc4ce85e5032e021c15d84a506222c8c7268388827b169c049813c8c532c1c066846a8bfb2c3c3ae8b068be72c640038a14824b2c3c5ec8899161204943c144418972203c49d8d81088212c2092c125162e17cc1768b11161e17f43968b068be72c5c3148b1108662c3c3c280cd06f2049444c8adb15ae2f642e48b090ebe26ec43b8a7d0a2a2c1c32786c50e5a17cc3c3878d16ba0cba2f9c8f10f8a05c43a488ad130a0cbc28082c9103627742f944498ebe017c5ec87590daa11223c2cb0f11322f643c1ccaf161d18a6587889917b232bc5848b07161e1b1436387ce8a132c5428487d68b832c5c1638cff0a82321c4c9458b9632169c152888b109911060368d4a824b2c3c5ec88990eee19ec1348125152e2c3c3d988fb0eee17545ec88990cf62c243c9862917122c1a092c441154204942ea861112aa1aa2220cb0f17b222643bb826900be221c3968b0687131f944f78b97160a2d5c49b428f892a05c4456828e80bf2c5c587805f0ed62c2202fc58b162210cc2208b0b161e01b4551805f05e20e245898bd9138217042f185790aca175447e88fb15022c1c5bf86ad04c62abc3c185730d691e0e30a8b088d6b2c4458c888b01da00dc23e45c180be0e2440c8b128b17017c1c488ef1625110602f8389162611045878bd90b161ddc4e0458b88662a8c02f838916262f645848b0f11320bc43af89bb0fa20de458385e30d8a175449e8500888323bc588405f87122c4c55186b500be1ecc587405f960e2c3c35a83891626017c23b8b190c5e2c2202fc441039a2c5c5858b0f113637046c08d4d0a621e1435a8b1108662a6456e8aa3122239342e183891cc22c4c5528eb31e622b6c56b8bd90b922c244d48a250ed618544ef83071dba154c53985d516323c84131878310ee22fc54083c30b162b7c2e088691abe2d7c2cc86271a721c7c5e484b115f6126c39187e513aa20ec39b882913de2c145ad8645034a2c0c7a28853123a3aec5cb8e9d01160edc02f478597b22c3c583889b019a1f4458446b597b22c1c35a8b0f113603343e88b088d6b11045888847117111f658c876d11d911065838441019a11ac584444188822c2202fc85901de061c020805f058a2eaa220cae1161e0e245898aa30b9229ac30a8847125a2c544668b17117211045878b1503520e245898adb15ae2f644a28947086a2acc448876b0cf5110640386b508820de458387c908fa0c2c3c8878509e524b65878aa315c20e245898615090e211c4c081df03ba24b2570cb0f07122c4c5518ae10b522c22147c28f17ee1252599c435100d2b8658b8b1914d122160538b1490f3026c6834389961e2c2456e888515322a8c58b8911089a2b841638bd90b921dac3ab89c110f224342b98b1114c216a43f48388961b2c54217834c95c32a645518add0b922b8458b406d80da2c3a377cb9b0ddd2bc63188b3318111bbe41d8b770ddd088e6a58223161507360e68b09160e116458b8381163525461568b068cef27bc30bcb2301fd0d5658787b314022462198cc5f176d07360e68b0f00da2c2c3bb8b0d160d07364a88b0f00da2c1c36386c516161ddc1988b09039a2bc416e8b0916322b4c30b8a5b0cee0d524a8cb0708b22c2232ac10d178a27544f78737160a1da45ad873d034903fe3f28eb301fd165632a8c1486630cc4587806d16162c445838777161a033448643358eee187a198cbfd163616541988bfd16122c3c0368b0b16262c6458b8a7d162a0cd42498a7086632ff458d8b11162a2c3c0368b0b161e0cc43bb8b528b2b2c542ca895097fb2c1c22c8b088cb3171c6718658880310044854bf197362f563928b77172d1c163968cbe8743286c425439998be3024382413b96262c2c32783a1073204ec08d499185fa020c24987e88a572c442958c5c90cb0bf458882e310c22ec4070855317aa027a40cc2f102ba0de22fac5ed16b626442fa42cd89ca32f209cc2cd162104d609c81351031195632a8ec8880f331c5838d97172e101c43246fd80721a8a14dc38705361bf240ecc5f01be1c164ea882917e103fe40e80ff0e092fe64ea8bf193de2faa5f7c171131d2fae79883c311cd2e466048b9097bb130c42a8835179705946274223961234e41114bbf82ca08ca5dcc2f1013d28460b886b88e0b) (q (ReplayFast.packedGroup 6 0x298404f8b1087fb252c58b43a985460ff41d44089962a10ac64c8c9b06d602220ccc65f161504a621d8129033203a2122c91d0c660912031c3a310b2018c48345b1998e1eda2b7c8f7115d157e5bc80e50ac1139e56187330f5231143ba855f09ce2cb22b0caf909e3200c3ed44eb94c2322c428899b0d7912b62a98a7d162621845d8409f85c6027a224cb0b162629f44ac4405963221e40a884c487ab240c58c43a19636001c5a0430d861a2c6a0e1c45b1b2e360434f81e90a8a070a1b8c62716610c360038cd285cf2c6c5618a890ede202c4b88a4280eb01d4587421587d60cc203acb0700ea2c2c4008777162e27042ec872d00e61d5c584405184c6014203ac075160d07ce2d38c308157262c13f4075913620042fe8801000e01d42d389d313ea2c6203ac8010aa201b404581f305ce085450d8b17085e001c04b830d092601d42c8839f01561f8c039875716110c36036808b06e215440b1830485cf15842b78096842b001c57a867d1632124c43441f3858e07ca0fac4e518620dc20f9c06d02c615444c984d30926022c44d8801000e274c2fe8370800f001c58b40dd9616238c5f788f0818b296c584405f962239342f385c30e3d014e0d58b0b1a96197c5d9405193762c22014c06d02c62b6404d80a30429001e0f9800716262c3c0148757161100a65838b0f113637040148cc7000e2c4c56e844d058e398c02f8eb31e622f642e481f516163534036855105ce33a43ca8d8117fe189c3e18bc9173e01441c28897159a02e41d08bc710d610e42728f1f1dba03145eb876b0efe1df469d8087181a2c5474f8052818b001c56e8b13058e11340fa8b0b0aa217245ec8029070a2b3444b83a117fe0b9c05c843909ca13dc0f98073110a17d2029c49b07d617ba028c00716262b7422682c703ea2c2c2a88bff00da0b9c02685c9062207ec44b83d5159a031405c83a108721d44275809b014613c46438a0500a2014c24e821501ba097c59285e1104d07d65838b0f11362f640fa877717ad07d65ec8b07088e2c3c0148007162607cc02f8073162a2b0c443897108922c22063c90d162100a60fa85c915ba001c58982c7089a031c1ea8b19005207cc587830d16161ddc32b898f04590c3658785c915ba001c58982c7089a031c5668897163207cc2a88a2302c60c341d0c2e717fe26ba186c75716110a5e5898a2302d2058c2a8844d058e17cc41e8cda83eb172456e800716260b1c22680c7159a2c645ec8b1110c212640fa8b0b0bb2033448641f596260a5c21c40c78b92001c58c80c7161600a458381f316262f64587889b0bb21ddc3568b090d8a1d5c0fa8b2b124a3384354874912d107d60038add06d62c540f98911159236046e08cc70d3e07a42e48b19018e044c3e1862717922e7c0148bd9161629146598b090cbe17640668b071dba352c74e8f211cc62c4c02f8eb3162239341d085e715f6126c1cc89c504b9031e589804d188e288a014cb07000e2c4c56e844d058e2f642e4854105f211d419e8bff0b621d4426d87e719b60dac58a81a7010a00a420a85e1080a031c5848ced006203bc5858263137500a656e85c9000e2c4c226854108ea1d4417c82c709b6336c1b58b1503e62444564857503ea22b40148bff0fce2c1c5ec851f161212b418682630d9e2c3c5e183068bfb098c1838b08861b0c345da45f5921a2c422f9cb13058e013454143a1800e398c589805f15ba2c4472685e7086602a42dc83a1142907ce2e48bd915ba001c2498a03140227d458c8b1703e62c2c48c8b0683e72c4c58782c708de07bc32d816918ea27340c981f3160d17be3188330861b016c2f74073861a2c5a014c073005207ea2eccb0f11321e0a0e1c1ab0f010636011801f03860632252cbdf0e7e1d0c2fa81a488730e0c6588ad8886b1efc238438983d607a413e823b19ba2f243958edd162e11347308cc7159e02a67908b1915f63acc0544115887210bc08a8b14870b0dac1c2429d962a0a7429c434986e2134a09ec475012611c409e42459b023acc12243118a86122c4ae41b38d622d5c59341918602265a08acb191622233408a413d8066061a092cd810d3e07a408986271a962c2c5848d390cbe303442f4007800e2c22054c7e510761c844ea867717d5021e485877a800f2c5c5838125161601b46c08dc11a9a14c45878007117e1f0c3138bc917b21dac4e0862f1e422c6402f8add1d662b6c56b846b0d5a3b743968877110617542d48b5f14ae1e345888e4d1a72357c2dc872b0962166424d85590e4627545f589ef1052302441d8e9d06921f92003cb07000e0334235400781522c640928b0b161e021c58a8bd9160e150c02f813d08d61b14363800718d904f658c8b1511722c443cc8c4512161dea054c0871d3a0494585806d1b022e8c6e08531198e33a43138bc9161e2c540188b3915ba3acc0548433049e10b45838b110f3218947258b55012611d42e48471105e0f0c7308edd113611ac4d486c5196617943f280ff172e27bc75d85e90366247418887dc8153049458580a9027a0c42019c303032200ca188c51d0292321423f8c230ece00ca0d9cf310e6e2c3c58881a900be2b6c56b8bd917be2d841838b83034a21dc53985ed086a17645b181b3137104f658380cd08d502a658380a9019a11aa054cb07135204945858b0f010e) (ReplayFast.packedGroup 6 0x5be58b85d700d5024602b835b01b501ae0568b0f163201ac589862f161101ae0568b1901222b0c58b8b1506ea10cc5a5838713ea03fc5878b0700d62c1c58b8b1506ea03fc2198b0f0eee227c5268cb910b20aaa035cb0b03b20aac5068037008a05bc3568b0914b630b43f480cd0fc61e5c035416f961e1dac5844091815a2c644fa8f1f021e2c3c6e08edd1576001c048816f011a022c74e8b091a721dac3178a95160e331c2798881196605e45848b17161e043c0568b1913ea2aec3b5862f14b61fa4003843303fa03343cb835683fb2c5c58780ad16322a54178862f162611342bb41799616352c32f8f3104d6242427e416f961207f458c80ad161e18bc589816f0ae62cd20b7c0ad162e2c3c58c862f16262c1c4fa81fd02de02440878abb01fe10cc0bc815317a22cd20bccb0f015a1dac2798b19152a0bc43178b1313ea296c3f481d90b921b7435288f909da00842db81790aca0f3a0fecb17070a2c620b7c1d901fe081c0b78567041a054c3468b0882df02b45878b1902de1594584862f166a2c4a0fbc335161d05e6066800703b22f5c30f835909f22c2a0b7c20703b203fc10681530d1a2c22048c10f162e2c644fa80ff08662c542ab837501160e8c58680911611043e07f8b1708660e3c04e8a9d15522c5414a8b0d0b36022c1d18b0901232c6458780ad14b618bc54a809119e62c4a07fcb17015a10cc58780ff013a2ab454e8b43052a2cdc0558b091632081c54a868d0e66043a07fcb09015a2c3c0b7876b04c605e4587876b04c603fc587876b04c620243568b0681ff03fc40586ad160d03fe0568b17161e05bc3178b190ed611dc2808a611502165c131843301fe039c5008621148e2c2c0ec85bd111a05b458382c90d5a1b4c02e8485079a0d0c29740ff961e1dac0b7826301fe2aac3568b0681ff03fc58341798baa2aac3568b0681ff02b458b8b0f0a021dac52385530c22353458581850c5e2c6423b83d5078634e40f58a61039a36040f48e4d0b862a0414a8f2104c6370476e86ad03a628bc46385cf0616076c3c783591966365c2a289151abe30ac25c84b108b616f418e888d179207f4120849b0dca219427187f30c0a034c2ac8ba109fe39844178e9d0dea2dd466383d3172e1bdc0fb89d51d6603fc1228595050105be58b8b0f015a1dac1318b13160e1ab454f8aab1016017440088090dbe0d6444f8b0b02f205bc0568b17161e1dac1318b13160e1ab4555880b101211640bc805d0dbe227c58583591002076c1d68b1914b61fa41ab416f82de2184222809f0a69111658b80ad161e2c1c356880100ba1b7c44f8b0b06b22aac3f4835682df2c3c056876b16321a3452d8a9502de27cc34c417995f205e21d6c15304c22c5c17184330b2e2184684849d048213bc14582a10f6214ac06b8577088a0eb2276c4c310aa2f2c26d426b96222c4c2f38e631c9a360434f81e90a8a2f2457d8c0908b6365c0d5880f15ce1f945cb860d13de2c1402f86f513aa30342338853170a3d1413586fa88cf2c4458985e71cc6393422d8ae70fca2e5c6c086e510fe25043198c0488a708bc589417d8aa605f428186571771109e21988c085370a2c2cb829b0f6223fc01b8c69122d0a0639d82810e962d6c7a286451606069216bc18705ae21044d043cd8b6e047436f43ad88a62ac21cbcac313ea1baa185c46b16110c0e5888a6b0c6a0eb2088cb0b160e227c08842c5801e0044181856c80c7025c031428f98aa352c6e0849b096102b60568b1684d702540fb421b961e200444c8268815b02b442382f917510646585864f14fa056c167828e82732aac30f40ad96122c3c0568b0b02722c1c44f875f18f62c4c0668b0b161e1d7c3278a7d11e2187c3b9878d1556202c197413982722c4442388b882732c4c0568b0b162e2c3c5348409163103e65178a91030902b658980ad03b205b42de8487108e2c5c1c0826d0a3a163423381910b26308c07c8b170702150c243884711720bb467380cd160e2c24291846b0c02109a07ccb1111de2c5c28e8c2303b216f4243884713022c541c083cd14d22c6404e8b1114b2086c5888487108e07644c08b1514d22c64466851d0b7a0e041e68a590d52027407c8b0f0ece31fc3588b09032a054c09c8b070616228c3cc8a2f15562dea10dc7bb0dba04540a987b917a502b6243884703b2260458a82070b7a2c5c53483810a3a0f3405688b901962c2464284870e0102b60ec85bd090e211c4c08b15162e0e041e68a691632081c2a18b110d1602b4162821b04d6296429b86a9063a2c5c5348543108e121c28e81d90d160b1461185bd070216342c984ed072e1474243884703b2260458a8a690d160b1461185bd07020f3463f8b0902a61a321cbc3970a3d1ac62a1848706391aa658c83810f761a42345c5bd090e2a3a07cc9fd19ca03e21c3c3871995042661781088cef0e4c58d465b83aa31aa32ccb130a822ba2314c7e310b100ce06580328beb2c6c4fa83a088572d3421545f39e621292224cb13058e11343a78ae30cb10e965888b130c4a39847258eb315f61c8c39383eb074904ee5838b0b113e2c4c5ed8a7d089204ec3968a528bdf31143cc890a8bb313c4584443b89261264646443794ca02d44d24367962210dc14f834106cd02ce5888433030623ac01a80b28857324c345409f9112))) (q (q (ReplayFast.packedGroup 6 0x2c4458b80ad085e193455b808b037e053c314407d815a2c3c33d805d0dbd01ae58b85df00d62a7c55e8b09162e2c3c0fb86c5015a111c2ef85db00ae01bc2cb8003162211dc03087770cae29d453d85530b7a07645898a61156611940cf82c709b6134426f81711562072a035c05700de165c0018b11015a2c5c587877700c2195c2a984771626160c0ec82630b5601ac04e8b09037e29840d4887708ca2b1c4cd83930d7a085c0fb8abb011a2044362821110b2072c11e820b165901be0308003162202b45878777013a2c4c58c8ac314b207045638393145a24642738b0880d7000c58880ad162e2c3c3bb86570aa616f45898381089a0b1c28e838300d60e0423b844880d72c640538c7d00fa2ffc5ed857309d9018658787770e5a04e202bcb07161e01b458587f50eee1ab438e8b0e800703fc587806103b61fd4555800300ae01ac0018b0f015a18bc584406b9632165c2d5802108ee11f202bc0ad006e000c58b8b0f00c22aac404880b0a021ecc5858801153e1fd455681db01fe10cc2de816d0c022c243b5862f0b5228941008a491632154c4468a810b2e068c18e806b09c22c7c02b831b062e0d0c10384b516d208340378aef185601fc1f883c908e501fe2de8afd08c2094c205814080af0d845854003962e01845558a9f155a10cc58982e300ae01fc0458b150122027c001803711f20d1c103831b15de2a04348815f02fe0ac40c489cb0b7e0e0444e409f815a01845558b17161e015c58c8b0914b61dac3f48b1300fe027c0428a9f0fea076c1c08b35186e1594277818704aa12740a584fb0582316a04fcb17086615cc2114091961e20244058aab015a256c584407f96262c5c58780610fea03fc219807f17a2108a03fc06100ae2c6458b8b0f015a2c4c555807f006e2b2c584876b0fd2024461b84ee81232c5c58787f503b603fc21982110aca108a03fc06100ae2c4c58b82e3161e1fd40ed80ff086601fc1a3834109de08442b2842280ff054c5848b0f1012202c5558a9f015a256c18f868c80f32c64587880910162aac54f80ad14b22b1c4504057962e2c4c58780611012202c55587f503b603fc0568597077e2c243b5895b10c2015c04f87e9186d01860308b0708b22c22030cb0f1612018423486bf160d01ae2ed852880c32c5c58780ad00d6036c584876b0b2e03fc219807900c2090c2bb857b012218bc03f8a01140603442b585db0bbe030c0358597161201e40308243012201fc5018a01161e1dac5c48b06818705b43fd8b070e5a1f443cb8c97122a0294546817901c6030c41981d281a301ac2cb806104860b2c58b409180f2018458b8433162611342bb407f962e02b4219857b01fe2abc587862f0b521db4202870e80c302b45848b0f00fe18bc54a8061162501fe58b8b0f00d6036c584876b03b216f42cb86c10b6e0efc06580c90122018403f8435030d024658b8b0f00d6036c584876b03b205b42de85970d8216dc1df80cb0192120c16b866300fd01860568b17161e01ac06d8b090ed62f5c1ac89c103b230ac052816d0b7a165c36085b70196032424180cd00c203fc219822f0aa221842d28037143e298447b8465032a03a4071818480ff007458b80ad01b62c3c0358b090ed627042cb81d9077e00dc5eb8359185602942de80cb0192120c0b687fb122a2c1c066807901fe10cc589807f0bb6177c621809101d216a43cc80e303c901fe0ec8597059501e658b8b0f015a01ac06d8b0901fe0bc454a80790826105c13b407985d20bbc23b83d51756165c2198aaf00f2007442c81a3084e01fc097812d11d6053c24e84c501a21184165407988ee0f542cb843311da245c184814f01d601fc4754061962e2c3c584876b00c2183c5008a0312322c1a030c217048601ac06d8b090b2e03fc58b8433161e15ec03c8b0f161201842928b0680c303fc0358061029e065458b80ad0866085c2bd8243161e036c584876b0b2e0a540b486ab035a043c31e84e30932109c01b804b160e1ec448c8a6108c9043e26284d90b920e5a03cc10f001a01fc600838d00f20ad4108815300b615ac0b78b0f0ed622040fe416f90b22c1c0fb872d02de114a087cb170702043a0fec469149a1b64169410f842e090c0358b090b2e091458b80ad0866085c1e7856b0af62c3c03580db16121dac14a810f011a022c0428b0703ee1ab4231872d110621dc0b78b1303fa0a5a122cb0701fe025c58b8433042e15ec2318ab510b22abc4554243962e10cc2bf81df0485036e585821700d611dc06d808516122c5c5878b0b0eee10cc58381f708c61cb4307857702de1134589424383ba15e46074217819a07dc58341fd83fa13ac5958909120a266c36541fd88ee02b458b8295161e07f41cb83e30b9212b20fec477162e10cc1ea829a82df02b458b8b0f0eee183c2cb80ff086618bc212876d0d69036e58b8b0f015a2c2c3bb80db00d605bc5848b0b0b2e03fc58b8b0f0afe0e34106814f156a149458340db81b60bc4171860f1626280c1aa8b0681b701ac23b816f16162c2458b8b0f015a1ddc2cb80ff086607642de8277041a08442ed85df02a6053c120835b0fc62fec06d89f514b618bc25e84c10fd22c4c19180371761036e23b8b17161e02b43bb80ff086605e40df88810f62036c67e8a81042d05e611e824301de2164061852d042d) (ReplayFast.packedGroup 6 0x36040f4854504e2393457d8c09162e0b8c3d3827b173e0fcc76e8b1514fe27bc2f484a5154e25046e08ae70dca2c043f285b304a22c4c2f383f31dba2c5c584808108d6100c3b18d391d3e2c5423e80c9198e2c3c137889f026e2f9c4e180db08e511f658a8b1705c601ca239cbc71e3e000a235c081162a01fc5848a5b0b0e0bc43b185d5162603340394081962e2c3c5848b1508d62c4c0ec8b15041a12443ef8080805700b401580e888d711ac30a443f8c2a076421f446b83b210fa19bcf2116323a7c58a840b066d11a6587886300da2c2c3bb80cd0c3e2c1a233c85912c50d0e3bb834288cb0d6444d891488c337045734459999a075a1bbc2631102240455a88b103ae0dda1b4c06716310cde4528a7f17f10b663e08bea81b72c4c045836916760b6419b40ad815a036c33a44558aa605b450f406380c60e7a21dc021003a10ea0adcb0b0eee056a1bec581161d06960d2837d16c1000e5c880031331114e0e68466869b264c236856310f10a561a682948087226c021417d8a8205f21f3c3e716f10456219811486cb0d94587443780da16b2162c2c5162d072e0e584371635112e3b1856e83e7166c0f944498b7a27b203ac075163511163cf8b22886b1294001880c8847001c5a0441388962c6a205cbd504b110263778ba0880b2fc412c440395262c6a200c6bf13d50fc63b58ac1177a1d545178c2f0a010d4631387c306a10f8e1d58b0887ab23bc5308a4a879b001c1ea40539a72014a142cb0f050a1bb4559896a86f71cdc1bd8b5b034b0f340d243d5830a2d02157cb0b00da0aba1e7cb0b00da360429843cd8bda000c39e43c19636202c33f430b86162c6a1d6c5ef16350ea62328b1a860f2c3c44d8a070d660c1a10dc21b163507ce0f98b1a800f001c58d439780061952043c08716350e562008b1a87271c1458d438f80061f521c6c00307290e1e4388b1a86fb000c3b0437b80061da21b0c0030dc50d765948b1a86b7279458d43578a922c6a0dfc1bf163507b60f68b1a8013002458d4355952a2c6a1a2c00311850d0e4af8b1a8683000c3944335868a2c6a02ec05d16350cb62fd8b1a863f174c58d431b8c5e2c6a18bc77316350c2667b8b1a85ef000c60f42dd80060b72174c6a7163506f60de8b1a83c7000c0f140a7814e2c6a16bc003199d0b4e3ec8b1a8597332458d42c187c62c6a071c0e316350ad66538b1a8567000c63142b1993a2c6a155cb5d16350a6e00183c0852f2c7458d429598f22c6a140c7cf163506a60d48b1a84ef1a3458d426b988a2c6a129c403163509160018c248487000c2d7422f97d22c6a10bc00306f508360018a70841722cc58d41178006045a0feca09163507de4878b1a83df259c58d41e596e22c6a0e5cb4b163506d64d98b1a835b102458d41a394ca2c6a0cfca63163506263868b1a830b1cb458d41798eba2c6a0b7c90b163505a62358b1a82bf231c58d41418dfe2c6a09cc7d3163504be31f8b1a825b000c2c2412988ca2c6a087c2b3163503fe1968b1a81f70df458d40db95aa2c6a068ca011635030e4ba8b1a815b2af458d409f97da2c6a04ec971163502464058b1a811b25bc58d407f93ea2c6a03ec9ff163501e65628b1a80df280c58d406b90122c6a030c4251611015e3818cc30a8a040c0f4806d1b01011607280fb032a071c50d8c5a80870d6444f8b6d1615000e0568b0f1b82000c5888e4b008a23bc02b8e6100c22aac5008a0308b62c1c663804306aa28bc3f28b0b15ce01b46748d81101e365c2358b088087010c0ec80ad00c227d458c85970b7a280c5008aab0926015c0018b11008a23bc3128b17161e37045cb8a311d3a306c2178375011611542ed85df160e331c1aa8a2f16163534055806d02da2adc60387fb02a62c2469c823d05b611ac60683a9196616b2021c0431d3a02b403089f516320f0c7908a0315563cc402b8e6100062c4402288ef0c4a392c6e08edd160e331c1aa8b0b00da1e546748d810f86189c38f8bc915f6093c0358c1b00062c44056804511de01845018aab06aa2c2c0b6806d1a9a28045878a2f0b7a124c6e08b091a721dac5308c4108d630342aa8cb3134216b2021c1d9015a01844fa8b190b2e16f45018a011556124c0018b11008a23bc58b8b0f085e0dd404584550bb6177c5838355145e2c2c055806d02da2adc0da8c070ff6054c584823d151a0b6c3b58a6108d634141d481290aaa010c30c406b962a3a7437a860d143a2742030c003162202b402288ef161e2114584405780062c44056804500ae2c2458780ad00062c4402285a9092615440b6855c80af2c2c2128b08808f226c5834045960e015c0ec8b1300062c4458b8b0f00c22c5421783750b36022c584806b06ba098c44081531912011c42c80cb019217144998079082e104410b82f7008a2c2a030c061161201ae0018b11015a2c3c3b58a6108ca1ab45558ac707250186035857300c22c2c0b685bd03de2c4a035c003162e01845858b13162202b45878b090ed62984035804500de27d4337406f83b22c5c58c8597059501ae0308b09161605b458985510b7a015c0ec8b0f00d62c6423b8597077e16dc510406b815a2c3c5898baf1529018602b81d91626000c58880ad162e2c3c3bb889f00c2195c2a9806f08ee160c2cb807d04c616ac03f806b059501fe02b8b130006)) (q (ReplayFast.packedGroup 6 0x7741fe400d80522c640068b0b09990036584800d0e722c1a006c029163202f456f8b11162e00345848a610ec604a458a85390546392c04585a7001e2c1c14b8a36801f370469c81eb161231545f18d810c4e2f242128351037e32cc5878b1701023b740148b1902a605440a7882f0306064c58484251cc62bec6c08a610ec604a432f80291a723a7c5838cc70ac209bc2f2806f0556037c3f286e5066d003658b80bd0102011c58a842f001a003c1fe40bd962e0dac58a40b797122c1a044c051161502060148b1900eb2c541b9829c808f370469c8b17198e06ac0f58b07019a2c240238169102e11a40e1845b1b2e36044078ae70a7e2c3c3b580cb00522c6458a85a7011610bc76e8e9f0fc6075c0ca8b6f029e2cec4b086c118f6083c06c80d70122227c6598d4d04322c045a48af100ea0a941718adf051613a420787b106460ea457c868f0cee289c5e740758052392c27f8336808f00a458c8b1506ea0b72014c08100522c241aa8b0e805301d406d8029161601b41e780470a8a0abc6e08bc904f62e7c584808101122c3c0ba876b08b6365c58a8b17085e3b740828e63011636046a68d391d3e3cc405b8b1506d62c5a05bc39f160e331c35681ab181a28dc440880f098232cc5738f1f086e18c46098b9b0816229453f89d513de17cc4738aa709ea02541254075961202040448b0f02ea036c58980291616296c03f854b162a2c5c217810501161b8453681cb037a05b415e80b70179011e58a8089162e10bc47a88f7020a036c589808b010201fc584800700ea03ec47086870746072c5838b0f140e1dac02389c10bfa119c18341058112020403f8b090aea085447b88f5020a001c07d8686820b020403f8b090aea00a4585806d162a169c0828b15161234e4040802901b602240cf8e4b1cc607b43f282150aea2c4c585806d1b0235340f5820711920a646cb845b04e504164b28d3901b602240cf8e4b1cc607b43f28d4d079e094457d8edd1e3e2c4c6c082af03d63a7c6cb854508b61c441398b0f173e0404082810702fe05d446f8c091d923cc45368eb306610a6658a8089162e10bc47a88f7010201fc00380fb11c20a52139cb1700fe2c3c6e0817515ce29b440786e1119508561aa8b0e833f036c58a808100522c2c0448b0f0b4e15d4589807f1612296c3b583550a960ea4563817505e224140e38a6d033e2c5c4b28a1b0dc20a9c55c84c3087107b658a8b091a7202040148d4d079e2c2c03680890aea094406d8edd0b4e3c7c7318d81055e01fc0f58e9f15f62d640f68e6315f622945cf827b03ce15141868dc283db27540f68b9704e6235c07e8107170e1fac22b86270e222e7c587817514da3acc798821484a32c3c03f830d0386331a0f6cb1501023b740f68b150aea0224040807f16122d5c5368175161d07b653f89ef0be505d61aa806b01222be2044c0db1cc62c4c58a8029161601b40458d81079e3534040807f1a722c2474f8b111c9a017c21e85e7161e370476e840314362b7c78f8cc7035630343138bc915f630240448575061a365c22d880f15ce1f944528b9713aa29fc4f785f316ae2a9c536894103b61b945808c9b19320864659839d02da186c57240899d3e036c5898b110bce39347318dc100520f3c585806d1b0234e40408b150806286c66381ab0c4e2f2457d8c0915be3c7c76e805f02ea2c440148b0b00da353469c8cc7181a06ac58b8dc11b02022424d41758fca22945cb8a7f08462c54588843d00522c2c036808b0102100c50d839f053e0a646a68d3916122c3c1aa80db1626331c6068b0702ea3b7458b876b1b82360474f8251154e01d40f682e5128220bc6598b8913821ab45c7819506ee21aa211c9ef13aa17ca201c08100522c2c58a806d01b62c445878edd162e370458985e71cc6017c7268d81079e353403f8d391d3e108c6cb854508b62f2457d8c09198e06ac606880f15ce1f944528b9714fe27bc2f484031d3e036c5898b110bce39347318dc100522c2c03683cf010201fc58784230a8a2f2457d8c09162a116c6cb8d811a72331c0d5880f15ce1f945cb8a7f00be229476e89ef0bd2353460685a71e3e17cc55389411e621b9427a88e6880717cc128cb111d3e2c54553894101121b920bbc1d508b1036e0408b0906362c3a014c081161200a418d8b0e80532c24040846b0ec6086c584846b0ec600a413186df161e227c583402996120204235840308b634e40f58d8103d215146cb8c55101e09c474f8b1308e62c442f38e631c9a2bec604805f16120204235840308b6094406d8edd162e2c540458d810ec6197c03f8a5b1a722c3c6e082c115ce1fa479887e5114a2e5c53f89ef0bd2129455389410dca12c46a587ad0f6a1f440ed85c71062113455c802902ee1732239c08108d62c243b1807f14b62c3c1d48ac70cee187c5834251961202041788355161d036e584808101b611ac3b1821a81b72c2406d8cb308c62c1a06dcb09010211ac52d807f04a21d8c06d8b110b0e070447b8b07161e19dc30f42518ec6175206dcb09162a02045898f310bce11ac201845b1a7207ac6c081e90a8a197c6cb844104e21e9c13d8b9f1cc61d8c03f8e9f1b822b9c5838b0f0c3e0c5c2e88c130122249472687e5114a2e5c584865f1a72365c2208b071d3e2c4c2f38e63010211ac201845b03d6) (ReplayFast.packedGroup 6 0x10143068397071a3d0442d8a1d0cf2151c4a0413b81d221bc37e41279b8234e40f5807b01ae039c6c081e916121dac0ec8241022e18e425c86271792098c6038e9d0b6e15d458c8a5b0006021443388390f86220465982691dba16f45ca89c307f62c2c6a6816d0962331c2f2853f03663cc40938e610576043409d80d71e3e2c641fd81970042190c32488df138e0e5c21b8258827704ec27a857d080a18341c6891d1d76064465d8eb28277035c78f83fb021a27546638021003e00641bd8397160a09644f78437197604ea0d9c07b16121dac0ec8241022e18e4585816d0b6e158c58985510ab9049e1c188d313c219ac497893514950196095812700ca1fbc46c864b138d051658485b70aea035c58c8a5b00060904042826310ce20e444084330a42324c0958065185e1ff441281d30ce212fc5894117913e051203dcb170702045c24887df091e0bac0ef807a828b1194585410182022c24384863b04c6219a06bcb0703662c2439c808504b6360458b8d39003e00640e58d971b82035c74e842f03c20c6c0f681e1162e2c243b581b31b82035c74e842f000627641c389e1041e29841ea81a911de1e642d4822f14e60ac40c28677112a0cb416980ab015a078c3058989131a0c9c0a2420f803e006458b8dc101ae3a7421780850b4e2c44152865c83db171c04c836b05a20f6c22e8b111c9618941c441458d76051449041e393b21ab40568ab283c32c5c6e080d71d3a20c458940d7961206cc39c8d3903d636040f481cb0a8a2f2458481b30e72360469c81eb03d21e9c0f380d7173e2c240d987391b0234e458981e1099a06620f0ce63162618c426683fb021a398c58981b316121ce476e8d811e622c5c69c81eb00062c2c6a588b50cbe078479089f102b2365c2e3880f09621b94202860d13de188c21a845302ea05ca0f0c3fb021a06cc76e83c31e62000c4ea88e7066227bc759860d13b206fc20240d7961206cc39c8d811a7207ac0f487a703ce035c0f0853e81af2c240d9876b0396035c0f68a6107521e642d48677030a05b42e381e283db2c240d981cb02da09040428b171622171c04c851d1456175c08e88e503b6075455a83590bf9035e0d981e11612072c18d8f210e723b746c083fb00062c2c6a5865f05fe011c72686e501be04d406b41e384821e5c04c8230823b1dac200811d15d9078658481cb0e72360469c80290356331a0e5c00305ca001c0b481850b2106660cc828e837f2c24585865f1a961ce46c0876b1a7212c437283cd0435042630a83f1158228ec517810883672c5c10b419f897623920b9c07f02e5010e010801914ba28ac0218a108323076c010801f0032041404c82410b7e20841198b0b02e21ddc35c417f86c200a45f94173858e11341c28a6d159901a648c8b89020a2c2a02dc05b00d20e042dd82c7089a0f820acc00300fe27c4186415580062764036886313f61a1458584471951051601c891a81cf01b40738b0a827f3cc41c6413b9d661f74414413581be0432091c83b0de9048600186770ef504663f28b970c620e5a083c0290fc904160ec85bf14b903ee58b8ba9172a243207cc123024219aa073cb0f0eee127c36386c5039a000c58c81c115a6156c39a8b7c81cb10b4427810c81af275439282d8813b3acc5898c1b168a3aec0d9406180c22c1a046c5c703c10186587808d00c20dbc0368b0b113e104c584406180da2c2c5898061039902360368b0b011a07340308b12811b2c4c0e688ef00da2c2c5898a7d011a035c58a80f917ca2c3c4318b1700da2c2c583889f1626193c04e80e5161e218c0368b0b160e227c06b8b15143627ec0c2878281cb10641f980fb023604d443d8b08813b2c3c03687771615023607c810501ae2c545f28b0f10c601b45858b07113e2c4c0e680e51436023404e8771020e171c12b821302aa1e0c07385170a2221d452a86e70de627744f385890321039e09d8b1a81cb01b4587886316162c1c44f80e50d8a1e0a072c0d7162a2c3c07280e717e9039606b8b15161e041c0728bf4820f2c3c4318b0700da2c2c44f8a2f0f050416589806d14fa2c2a07dc06d16162c3c583889f1626193c0ac80d7039a0fcc3fb83131286046416786c5027e05cc3b88a2f028a084a07cc2b3162d036e07c8b0681b339845d08b9b0889035e587806d16162c2443d80d701f62c2458980db01b22c5c1ba82c5020a125c28b8012820b2c4c58480d901ae2c5c1ba8b0f00da2c2c43d837d12a103ee43182ad160d036e584806d161610940e640d7960e2c3c06680d716262c2406c8a67162e0dd40368b0b0ebe1b1c36281e31632036c24382c506020a6a06dc06d1616073453e882a81b32c5c0368b0b039a178c17f40d796121ce458340bd9d3e2c541f5810c81031cdc5ef81ad034a3c8445e40479a7212c2014cd970d6d003e4078460800700a458c85b900050036587876b01561b3455a814f0b95000e6e08029163200345898b091622392c31288ef1e620f0c58788451dba2c3c0068e61008e0abc11d871f161601b422d8d81079e003c0148f211a722c2474f8b150972189c5e48afb00061f94573880f160e365c0c28168808f0034589802916322c2458a82ff162210f41528928801f00a458c8b15162e11dc106400d801a02f40148b1905ee2c5c58a800d017a0204023842f03be)))) (q (q (ReplayFast.packedGroup 6 0x23bc58789bd16162c24587876b00960b1c1008a8481ef1b1c36283e681631dac584404b824e01846c08b1305663704587838106822c6478f8b091a72185452d81eb13ee07a45838cc703560dc4313804b14fa193c0a2813b178205cc07b404b9b8201846c08d3903d607a466381ab0c4e2f241b88381024e0d0458c82b303b20b5c5878b13161218544fb8f311e3e176c121804b1cc23b7402d8b0b1a9a045c05888d70c4a034c1a98bc71c9a06740848eb3071d02c66e080611b0234e40f581e9198e06ac3138bc91cc20acc1c0812706822c645878b13161218544fb8d4d022e304c0258e9d057630341b88b071e622b043b58f1f1dba000c03280b111de23f472682790fca365c0348b971d66183431980f9072e04fc50e40b180c20e0409383411e3e2c3c1598edd0006360469c81eb03d2370466381ab06e22c4c0258e9d0c4e2f247308b19161218544fb8d4d022e304c15d806513aa30345858b071e62296c3b582450aea016c2aa80b110d605e458982b3161e3cc4560876b00963a740308d811dba016c0018dc10f3204343e386e504b218341b089ef1d662c14154837b0d0225b20bcce4d0fca2e5c306836101f23acc50e8109102904fe4bd8b7481f30acc76e813e81ef2c1c587889f01ee03e448c417396260acc58789bd1c9a3cc42fb804b1d3a01846c08e611dba37044f089231d6639e403441458efe12da09dcb0f0ed618545608bbd13ee23f413c410980061d545838b0f0ed60422093cb130566124c58782171632185458441179a722c240308d81162637045838cc719d23034014849b06ca32643448cb317c21792029c053161102c651a80b10639043658781c104f1012e58782b3161210fc58c821680472c2458b805b019603243df8023162e012c46b806d1b022c5c663869f03d22c1c0658dc1019a2c240478edd00060d14185879d063600342a28f211d662f2469c85d7099a06ac3f181d71cc20dc401480a9182639340d483d514c21e6453c8a730752166433b83990d822dbc74e404b962615441718ab880471264025855116260d1418d802280972c5c06580c90f7e05b4182400d960e2c5c28e8127022e0034726810d00da36045848d3903d607a40938cb30972189c1c3800d1c9a170c58b85d700062764047843300b6124c23d871310fa1efc2ea89df0fc623ac0598d97006a23fc52b88d116e621ac22d84cd0882012c2508e6104e2061c39583bf03b602b40f1871912a6038a086cb09063605b42668c91060a3984011810d003620ba093c117162e175c584843302f210042e3851d073a180c1e883c707a611bc541847b05de2fea08bc00d1c9a2c5c584808f00b6138c24c84e5173a2c1c41788611cc2043444085cf0d7e045c2a9832d06b632a429d411782f210040b685c7073a247c268410d91ae170c38f8b091966038e0368d81063634e40f581e90972189c7908edd000637040e58bc900522bec3f28cc7024620ec13789d5086e2fac5ba89ef168a1832006cb170bae2c24001808f0866016c21283d5045e16a42a98493021a126401b8b07030a1e6465486770726064c34e80e301561a0c00680e90396171c2d18b1e821b0c140b6410b83d607a476e8dc118aa189c5e4872b103a00a40e58b06820b0a942d383b70e2630d205bc1eb03d212e4313402380da360469c81eb03d22c243b5805b0aa6154429e854f16ca0f547308b111c9a170c25c862700462c243b582e5000e000c2c8806f01a202da011cd9708b6203c138872b15f604140858b1708662d942a7853d00b6008c0a8888b031a08fc1c585f10336068433385d70a3a110c4728c3311d60f1c210410b9922061a082cf211dba2c5c75981050b160544445818d1d3a167c2d1865107f20e62082c05b030e324206bc76b065a0c7c583407b8f162c4c50c8ab905222b440c3878b0e8101a60018bc915f6302403289d502fd0196086884f0e4d016e06b8b190006016c4f8807f02b2171c584876b04820c6c589835505e20b0452d81970042007c00c8b1702e6076c02e8a5d19c228ac04c8821161605c411a86db10de1e1c0fe405b80ca2c5c6e08f311c96035c78f8b191a7207ac584876b07f6065c76e8b0701ce36040f487a7047601ec5898e6300b620c474e81d9020a2c243b580d7163201945888b17160e039c03d8b1300b607041c081d900d22e9c52d87ff0ffa300c2af8bcf19c21d4c58541058a8a1c6c0828bc902e22c2c6a588b5173e18ac32f833b0052237c65987e50c62101c1cb4069810a070400180690d5a27e44eb407b960e01945888b090ed6035c58c81c115821e644de8279020a2c2a032cb17160e01ec5ca843301ae2c64584876b00ca033436286c719b2156c178861508421134589406596121dac0ec80d701ce090408b8d3903d636040f480850b7a370458c863904d2098c44085b70972219c6038cb30aea189c3e18e9d1792049c32f8191024e2c243b5807b03b2035c12081170c7216dc2ba8b1914b6000c042826310ce20e42b1858f110209a42de8b950bb6177c219819702da051420b841100ca035c58c8b090bee2b0432788fd0a02271c07c85f9044d0196589810b0aa221540328679027506466a584b1093614fc0c886b91046010a0c8cf311612197c76e80d71632296c78f8d3913860fec0cb80031cc618c4663810d0afa) (q (ReplayFast.packedGroup 6 0x408540d78002035a0e5c001039506fe00081be82b300040ac415580020552090c0010241094600083c08497000416040ad800202b20bac00102e908be000822e80df000403740d180020342040c0010101091600083cc835b00040d6424380020a0211fc001068508d600083ac84670004186421b8002086a118c00105cd07d600081f51635089e00085f4800f0004003422380021dea043c001010d085e0008330842b00041ca420f80020e62054c001015108360008bea841700045448b1a840300042ff41fd80020e1a0fcc00111cd07be000835c83db000457a41e5800221b20f1c00115e507860008b2083bf000467d41dd80021a5a004c00100110766000833480bb000402e41d380020a0a0e3c001063506f60008316836b000418441b3800225da0d8c00105d106be00081bc80ef000403b8b1a814f000405341a980020b2a0d1c001056906860008cac833b00041d0419b80020a5a0c9c001038d06460008a6c831b00044df4189800206a20c2c00104ed0606000826a82ff00044f141798002094a0b9c001041505be00089fa82d300040f74163800207920afc0010369051600081a2828300040c4413f80021e8458d413b8002061209cc00102dd04ce0008168825f00040af412d80020502094c0010271049e000877a823300045374117800204ba089c0010251043e000810e81ff000407f4111800219da061c001018504360008ca8813f000404f410980020b92048c001012103ee00089d880ff000403f407d800201f207cc00113e101e6000807881ef000433e40e7800219ca035c00100d501ee431800180022c5a034c6f50179003e6c08d9708b6003a025cb131cc6012a026c7cb1611012e5888e4d0e6100fe3068a7f1629002e179803513d20b6c18c4001800200fc02582e10b360dd448685bb18b61f7c0ee812c80030acc587804b007e331c34f80e71b0207a40058dc1000215145e4827b08b6365c10b8f1f01f23a742f38edd000601340348113005214fc03d80e513aa03dc4f7860d172e2eb41118b0081ef0acc0268f31042e3c7c582804b089a2c3c74e80f91b82039c01f8cc70d3e36040f480010a8a2f240348113005201ec6cb880f1a9603dc3ef800314261ddc0668b07113e18e430f845b0bce0b8c76e805b086a0dec7a08f4310b613d45e3896d012a28cc1a380fb175a2e5c1b08a1d1d6626d40848b07113e14cc2558c18821332cc0848a7d13c20442084c25d0eee365c74e8edd0006398c229824b14b223340e08d3b028e1b242b040fb88b6365c6638b010dca16c46068cb3110234ea03dc0df174a18c2034c0f70fbe012c331404d80962c2c07b80c9019628642d2400181f203dc06682b3009600fc58387df0002013458787770c3e1c2c2fb404d96160cfc0848b0880032c24587807b16161ddc07b80cd00962c1c3ef861f0ffe03e452d800105662c3c025803f160e03e407b80e700f62c2c0268e4d0eee033430f88230c5637046c08cc70d3e07a40898627179220941a88f311cc6226c10b8f1f1d3a179c76e80030c8e15a434d87470cda060453d84af050a014c08c400180d2156c00088930e9e1f8a026cb0f0eee013203dcb0901f203dc06480cb161e0acc025803f05c6016c3ef8551067e042403d404d8382013207cc0f701962c641a2803e81ef012c01f82e301f5039e025803f00da2c2c58382e3093e033407d403f807e2c6410b40a3960e28bc3fc404d961e1ddc0264069961e1ddc07b8804809b157c07b8c2e807f03e41598b0f0b76012c22682c700b6045c178804d16220e04159811717b60bc407380f9161e16ec025844d058e016c01f8551111e04340d880bb09a500fe588811711ee23d401f8068809b2c2c2a8804d00ca1e2c28e4069961e1ddc4028b0f160e03dc584406589b6264c05d403f9b82392c0738d81174608ec2988b0f05661ddc5888381022e2f6c2ed85df05e203e4731804b089a0b1c52c8f311dba016c001854503b2085c28e8bc91e3e1cac03284930fbe1e2c2b187e90cde00fc19e8bc70696331c12a8ce9028600a4261846d02ca034c3ee8119092207e2032c0f91cc6392c6e080e71b0214c42a28bc915f62e8c11d872b05662c3c10b8f1f0b763cc40258edd00b6000c1068e9d00ca0acc5878b11041a000c5098dc11c96039c6c08ba3047614c42a28bc90e56085c78f81d90eee045c47b88f501f2398c2dd88cd1e62012c76e805b00d2067400d8ad10b3a05940518bc70c12154c5838cc706b208cc4fc855b19d2029448c8a2f0052190436484c9071d01a61598b0f1622083474e8003142603e47318e4b1b82039c6c085310a8a2f2457d8ba304761cac10b8f1f0eee045c47b88f505e2012c22682c714b23cc476e805b01a62c1c05d8c090aa6224c5dd89f9123204cc6638ce9005201a43f28eb3172e18cc340896d072d01967a0885502ca034c604806513aa0dec58289ef0c1a2e5c3f280290226331a08bc0f905662c3c58885bb00961134163805b0a3a045c5858777035e2ef45078553091a05940b5883d0175045e0258a1914bd04362a885bb058e2b440b18571069902ee05d833c81cf2c4458782b300da2c2c3bb85bb0382043408b847701ce2c1a08bc06d16161ddc5078171160e16845be410d961e0acc0368b0b0eee070432b89f916fa2c1a07cc2b31622) (ReplayFast.packedGroup 6 0x1fc587806701f208cc7598dc1162207346c085310a8a2f240398e9d006224341bf838503b6024402285c71d8e0fd43ee83af09de2efa022c045162e2c3c0028b19162200c4486838503b60dfc0338433116e147403f80f90466171c163844d160e006c58585410a2a141c068874f153622b40598b09006a16d40c3846311a208ac67c404580960004022404b9dba39342e1872b1e622c3c00d8b0b0eee001458c807f1e3e016c3088bc70096085a018cedd039a01cc74e8e4d1622170c6e0801b1b0214c40028b1900fe2c3c03380f9046615145e4872b0bce3cc45838f1f161603340418cc7006200041ab403180b633a47318bc7006101ce58b80670b8e0b1c226801b1616001458c807f161e27243bb8b07113e01cc6478a0b01162f9c09b839b012d019e58b82c7089a2c54033800281b73a7458a8b0f160e006c585889f000a2c646a58b0904de07bc12281a081a3150450281fa817f2c5c07d8005163203e422680bf076226dc06840bf813209040428b0700362c2c44f80bf02621fbc36386c5050e06344d389ab0cd1034608b841e8173006c0814083962e11340658541190e0b1c2e381fb0ea20f7c30e407b960e001458c801b16160504099407980f601e40c84067962e323c2e385c080a72c5c2268613000a2c6452c807f01f2233400d8b0b024e27240a383790ca6045408f8af880632bec083400f998e014a004c20703090016587806700060b1c2e3801b16162c1c44f805b0eee003c24c80d10012154c32b849300de0bf426a80e9030e05c432380050dae043409c825110de2c22004cb171dba03442e382c700ce016c00784990d8600c473180091d66006c58587770006113404187a517621f7464780d3030e124c23c8e9d186e2bdc725818b05f60cf466380b919d20f5c1ee8b8b043e08b450d8dab1b2e244c0b787111b023314407827115f6083c79081c1024103462e382c700ce016c00784990d862c5c76e801b1a9607346c085311622175c17185e7086600c4731805f1c9a00240338b0b0eee016c58382c70b8e099c62d803511fe286c1458c9905fa26445408dc104361c0c18c854508ae129c03acbc9005202a2018cb1700ce016c00784990012006c5858777160e227c16385c70c9e29f435c80e9129205c423c847b05e223bc0ae87a515ee0ca447f400f96122c5c430806700362c2c3bb8b07113e2984089800f00de09142b0400f962e21840338a6100362c2c2128777058e11343ab87e917fd002658b806700362c2c3bb82c7089a2c240048757001e218432b897915fd003e58b8edd00ce2c1c0aa801b198e04946c08ba30a622c2469c81eb116a189c13d800301f600240ce800f0a7e1d5c585877700b611341e18f3101a211e423d87e300e63a740188edd00ce2c1c0aa801b198e04946c08ba30a622c2469c81eb116a189c13d800301f600240ce800f0a7e2c2c3bb889f058e171c1e18f31038a264403a8b3f14c23c847318b111c9a304c3f285e7024500c6069818701c205f44bc80311cc622ec7908c131c9609ca068c06700362c2c3bb805b0b8e0bf4147818680132c24583801b1616227c0048647048a0432004cb1700ce2c1c09d80d100de124c584801b1616002400180fb0eee016c44f82c70b8e037407487cd093221845e7844b012205d406d80ad13b62aca0bac00103ed03a62e38b0b05221352070cb17058e2c4443080e10866212c145849905420ec416f40bb961234e40f588b51616197c6a5849b096101d6001822300ea076c25183be80eb2c5c02d800301f2092c03f8031089212b2038c075162d01b658b807f161e1dac0368b15011610bc0c886ad0aea098c2e58177191216dc04b828d035e061c0b38071134101260b68b0f0ed60b544a681b906b2273c024827701d100c600181750445006e584801b006209e45454031899a2c6400d8159161d006e2668b0f162e2c645848663052e071c02d84930b8e05b456c82c70aa211343ab80bb0b8e2c2400d80310b822c5200dcb171dba01b469c8cc7038607ac6c081e904fa151413d81ab1b8200a429f801f1632006c5e385c702da2b6427b866309262c243ab8f311e3e2c1c00181c70496296c07c80a71cc6338435286911622393457d87e50e6623142f3812304a620ec5178e9d13aa25f40fc812702fe27bc0ed8b23134e055a14bcb17161200c46438cff162904ce58781330d8e074a0d0c447034109160488c3c83df01ac048840503de1c9210dc245043504b658b80fb024e02440358af902fe045c4cf812d0bb10406042810083f72c5c3a781fa8523123459e428f82fa160a140cb0701fe1924140428782320da2142c51d12fd041e08381228107171c1638082841b27544f78f21041a2c62139c7e50247000c41d8123172e275401f89ef03f107963f68f3103ca214c13987aa850726540ee428193460ce212bc07f129d005e12b8b1880232c5c0088017060224c20a7cb1716320db4143814f147909e658b8b0705f201cc066813284bb097458b427784c618e2139c6f103b909be584865f1b02370402386e484d71f8c5eb81db167509a60ed87d0815f2c5415184e311d202bc26b425d806631220f7c1ef1cc5052e0a587b884b7008400e8b19054228a212bc14f090224e212acb8d16922bc401f4253907601a20f7c1ef1c990036000800c8217))) (q (q (ReplayFast.packedGroup 6 0x227c02181ad1632017c58b851b01aa22e202fc667050a2c240c580608087004c587804316322c1c44f8a7d0eee017c58a8b09046201940098b0f162e145428685e10bba2c6403f8b07113e29f43bb85c700be2c545768a5b046201ac0878733037a17f45eb838502e2050c5758305134213dc61f8849084d01960358bd711710186122824280872c5c5878013160e227c3bb85c70a3a0bb421984750bae149c5848aed01aa22e4286851b059a199c14280b3006a23fc5c080ed0076098c2fe818702c6076c021405f9612017658b8013161e29f4583889f048a1d7c576808b0a3a1e6c02e8b0f162e065403585fd156901761058055962e1e6c1b5808b0a3a2c6400b814f034e03542d384750a4e0a9455a85e1085208dc2654053808a1a7c0f481ab0c4e37045e4404d80622c5c28e836b058a28142e381a701aa0db42d3881f0c2610a40c1865b089e199c0b5823d1026143c26c404b84be09844ca40478dd226b2022cd8100630014030401b800a3982009cb13000b2c5c00d8005163201fc5838b0b161e227c02282f91612296c1228541002603340de832f0061004e58b804500262c3c5848541160e006c585889f048a001458c8a5b00fe0be4023806b065e00c2023c005163203e403f8b0700362c2c22380e7010e286c0c080c68027006c5878b0b0eee001458c807f160e227c02380cd197206f404880c516120cbc58b804505f2004c2268658808f2c5467f804480632c5c0188012808b2c5c00d8b0b000a2c6403f8013161e272402281ad02e600c2022cb1700362c2c0028b1900fe2c3c4e4877700262c441a38acb112608fc5974031889a2ba2009cb17000a2c6400d8b0b161e01fc3bb89c9006201140028b19161e01fc01880791b02006c009801f16110116001805b02b203e407d81270b8e06340ed809100d6017430881a9162203144498a4f089a269c67081571175007e69c819880273b740258c99000a3c7c0098e9d00622c5431980451c9a370400d8d4b16322c3c03f80791b0214c40f085451792170c395813513aa037c07d80b91b2e203c093806b0122007c5e38b0b1612011c06d8a5b065e114c01f89ef03c5012e76e80051e3e004c74e8031162a18cc0228e4d1b82006c6a58b19161e01fc03c8d810a6207842a28bc91622170c395813513aa037c07d812700d602442f3801f178e15047988b0b030e2b2c584826f065e0132009cb17008a2c44219801f00362c2c0028b1900fe27242e380130b8e1702009c187057a0c841b385070a0a00d400988a702d60ae2022cedd162e001478f801b1a962c64587807f006201e46c08531161606b46e08b0902060d44731807b008e015c32f883f1a72066460986e51736102403489d5003e2f1c2a08f31008a034c0c3804b162e007c0188005163201fc07d80a70b8e2f74643851500a5012e74f804a809b3b7458b8e630097101401f89ef160a0774429841b16ea30dc7254045961e2c1c00d8b0b113e2c24122801f0a8200c40028b1900fe059402285c9013e012c053818108622be41b185608097170458a40459612171c2a08031008a03ec3ad8b1702ca0b0c5878b0700362c2c44f8245000a2c6403f803100f227243bb8a1b01f6030c58a819b0ac2098c0ca806b0ada07d428a8854808b05945878b0700362c2c44f8245000a2c6403f803100f206340f6857503b601ac43c8af90ac2134c1648044803f0b1c2e3801e808b030c3d1401f962e113458b803100362c2c0028b1900fe2c3c4e48b07003e013402f8b170a82006c5858005163201fc58789c9035a0ccc02a8a590832286c0cb803100f21ddc583889f02e205ac1018495147e012c0228325162a03e408a405f914e321c20e8325025a2c52026cb1700362c2c0028b1900fe2c3c4e4801f006201e41208085032e1ddc583889f16222e645f38137190e233c10888a702a615d40b882031596019a025cb17048202143bb889f01962f9c09b828d0a9a2c5200fcb171dba001458c8b0f00fe00c403c8021003e150400d8d810a622c2c4e48777160e227c6e08f1f0a2a17742f088a7106a05c435c82031cc60cf419980cf00aa125451c804b1622393402f85e700ca057c10d8d970a8a2f2457d804d170e040c01485b3037e1f94123894104a628c44ea803f13de078c05f81b680cf006c5858005163201fc0bd886f1611019658b816b0a2a00840028b19161e01fc018807900362c2c3bb8b07113e2f9c09b84150fc6233c03b8cd10525012e5878b0700362c2c44f877700aa125451c8a3f000a2c6403f803100f209040cb804b161e2c1c00d8b0b0eee18ac584404b96a2029c58a804b000a2c6400d8b0b036223244378b08809701145f38137142d011658b8b0f000a2c64018842f00fe006c5858b07113e107c50d8b09048a043c43784f111aa1e8a018cb1700362c2c0028b1900fe2c3c4e48777160e227c22682c70b8e019c0188a59035a029c449833d008a020c0258a1b070a014c0ed85150bba1784046806516a2065c0028b1900362c2c1a5810080972c5c0228083000a2c6403f801b16162c3c3bb803114b2224c0d685c7058e11344e4832b070614540324045962e001458c807f00362c2c587877700622964449844d13920b1c0d6833d00ce029c2e3805b03822b1c261812109a6286c0b289af113900c658b80051632) (ReplayFast.packedGroup 6 0xa242284003962e00ac58a808b085e000c1b58837001201c41e28857076a004409e8c4880232c5c5878013162a10bc1b5808b00120adc5888b0716121e64585889f048a090a004c013161e2c640088b11005e331c0138065000a000c74f801100121abc01c8b1708b600140228edd1e3e3cc40138b15000600ac663869f03d215146e08bc91d3e0044127803f13de2c140b68d9704ea2ce405e89d50b8e00242ee836b085220dc22783cb07922d5c5b5885304ca0a0a01cc515168d00be0d68b0a80232c5c0018009162a00ac1b58837011610bc0088b1500062c240178b151612000c02e8b150b8e000c004802b106e009c01c81f103fe1f841e48515168d00e65878b170006147458a879b184605b4217802b011600e458b8031162a000c3cd836b0a3a009c04580350306075c28c8a2b133900e60758c27162e2c3c58a80030056150c0b680271612171c004808b085e03ac07a803914ba01641ac8268807314541ce80a0805f0174585401187460ecc0218b0b0a2a2d1a004c0090006013458a400996322c5c58a802b000600bc28e80111616308c21783790ece0dac41b808b0b8e2944584831102a60ecc1d38145001100be5878013000600ac58a8a77035a2c42013cdc1162e009c64c8c9b1abe35740158b15011610bc0018b090cbe2c2c0e781c906d620dc227842905a20eec1d1402780622c5c587810900562c54045842f004e01242d38b0900822264028875f148205444798508804f009c017803880932c640098b0f0092000c0218d4d0cc9012658881ad1a9a1992020cd391a9a3034663403d9a7212c201ccb1700562c54045842f00060dac46e8836805f009c0098b0f162a169c58c8109000e2c1c0d989d300be046403e86c70501009e58a80391e622c5c5878031008a004c00d80051dba2c54045800300562c1c44d81090bfa29040178837085e0dac1d183b50766249c05a8cc70d3e07a41f58eb3004e3a7c5848d3910e61dac02981ab00c60104075885906e2126c0ea8151061e317c609825900ce2c6406c89d516ae27bc024402f961e2c5c0188b15085e022c4938b071136042478f8f21098217f45204027962e2c3c0848b15004e0dac583889b005e029441685c707b200f401c8b14807b2c2458b8b0f002600c458a8003005620dc217808b06d60e8c1d985c7160e17f4439876b0d7201045e6816d069100be0348b17161e0014022801b1dba00c458a80030056009c663869f03d220dc1f58eb30212022c2178e9f07d20ecc01e8d3900a606ac1b8849b1e62317c3188b2313de00bc78f8f210b4e24a423a84c1168e0224520402f962e004c5878edd000a00c458a802b160e226c1b58109011610bc74f89d50e6e2c140d285fd00722d8c0b0885316ae1abc017899d006a075c04b403d962e004c5878f431e822c54001802b106e0ed41d983e907ca0dac214844f011610bc1e184f7163225b401e804b008101a658b8b1506d6022c21783a300732c3c084800703e5009e0358013160e27845878109160e226c2fe8b17002600c45878003160e1a8444d8b090212001c0158b15011610bc0b08039006a009c0128b1103b201a416a8225043a07cc108406b80622c5c58a8b191a722c242d3842f00062c1c663847500d62c2c6a6816d0a8602bc036882f171e077c659406d8062054411082cc80d72c5c0098031161e2c640018475160e2c5458485a7021200ac045842f11520e44028874d192621640778a410c0e1c540a98151069e08e45a7813080732c3c58b8039160e226c5848109000e00ac0018b1500d60bb401b806d032a1d9403e89310346019a036cb0f160e1a840398b0f000604242a1806c80e72c2c2b481d280d7004c5878b0716122c443cc806b161e2c5c018801300062c240ec80691a9a29ac583889b198e34e40158b15011610bc0ca876502f201f4399828d0d462bb420f8cb3171e2f8438b81c502f60ee40a2406b81fe089a034c013161e05040514049962e2c3c0098b0516220424003802b162a022c2178853052a23bc56581dd040e1d14215402b961e00ac3b58b08805f2c5c58a808b150d00ae587802f160e00ac44f8b0b190a000a017cb0f162e2c1c015889f1616012458c889b06b2032c06480030fc6075c611816700d632cc2a187b9005e054c4b9863700d22c42035cb0f162e00140098edd0036011422d802b160e227c58587e302ce000c0648c230196075c6e08cc70d3e07a46a68ce906e23a7c44d8545179200a431880bd00923c7c4ea8b191b2e0d642a1814b1a7208640178b011736095412c89ef00d62c5c5878b070056226c44f80030fc60d6458581670192308c2a1802f0196075c034406b9622392c60d862508363cc43f681e510a6080412481dd0df213d404a85ea80d32c5c58a842f192a16d2024cb1701960324001807108fd00ae5848b1700262c3c01587e317ae01ac048850100d22c640018257190a2c2a015c013161e2f5c0848069163201ac04881db019a1b7c09b85011612095c0188b17161e2c2c0b38003031e2c540458519160e03342178c870b8e150c5158b0912e626840c3802b009101a658b8031026e2c54045807104d5019e5878b1700622bb458a808b08662f5c35684cf04c600d40bb828d00c501960228d3903563704014405f961e001c08481ec80872c5c5878013160e)) (q (ReplayFast.packedGroup 6 0x150c0b68b1108660bb40068207001200dc0e8804f1256142c01d8043037500260008003000a2c240b6807f0b8e260c00688c5001e00140018001161e2c5c03f8b090b8e05b43b58a5b0466001c00c8085002a00240a9878904c6220464287af03aa2ad2004c0050002000c5878b170466171c00a808500322c24003800b00121ccc3c482631102321455a400f840e150c4d08a5b000e130c0c386a501361ccc005800f03162c5c28e83ec801f2c3c00180010222021a006c005161e004c0018001161201fc2e38a8f059205b44c1876b000e06144b28733046228fc09f800d000a2c5c0038b09030a054c019851d190a1a4a006c4c30011002e0ea87b880132c3c00285c704662c3c120816d160e02643d78a2f033d001e23a80071922004c5878b09000e008400e8b0b0ebe171c24c82bf16ce13542a9817104262c1a003c00700122c3c0008013035a2c2a004c0071616010c5884007990a171c58b8c4904ba13bc0a487e316122c5c0008b0f00622c1c09e816d0a8611d404284a9060a12cc3b5849d146e24fa002c00101f2000a000cb17161e2c64003800b162210cc58485c702da175c0008b0f00262c5c0058b111632001c2eb85c7011e1474238847b0e2602ca000c001034e09b4293809301aa11d4114825d18922c1c4d88009006a021408e80f080030014001801b1dba01145878001161e004c0188b1700b600340c384ef1632002c588808f0b4e041432d828480033a740068d3903d607a458c800b161239342e180011d663c846e08c5506e2189c5e4810b0d2a03f4054802903962c1a006cb0f008a006c76e8d3900162c240008e4d0b86235c583871f0396370462a805700e9002e002804500363b740098b17161e001c0008b190c4a00341e7800b00262c5c587800d11de001c28e8b19034e09b4584876b14c2321404980d50aaa171c0b6835f160e11d4611825d1892061c18287fb09de021404c811d09c226c462583ef07ee117c12f802501e5002e02d800b161222fc2a980b10b8e05b453085a90c4e236c6e081b509262f241b882cd160e061c3cc81cb0276035c088802904fe341405484551c96008c213400d961e004c5848b07113e1e64030400b80260f8c58740079612011429880071b82040c3bc40079b820014587801300363b740228ba3161629f40008b1903ce1fcc003804300b60eac7268b070c9e23c40e280d3003e02a2003c0051dba2c3c00980451746079c3f98b1907863cc458580011e422c441d289d5000e004c00d8e4b15f62c44312800100160114007400b8fca20ec30b400793de020400380450175001e009801b1dba00140018b0f161629f43bb8b1112ae01bc0008e4b1d661f9404e80070006004c58783ff095e056c5834007923a3aec3578e9d042a06fc583400180062c3c02280050036004c76e863301f63c8458c8dc100023a740038b091a7207ac0f4800b001a2c2c0818027033210943138371173639345e4813504aa0832005c0131dba006c0228b0f1a7207ac0f4827d16122c6400383c31e62000474e8dc11e422c447258625047602dc38f88bf17922bec09187e5160e072c0144007808a006c0018edd000a000474e8dc101f63c84003800b0a620044081862706e22f2431880e513aa006c00980031dba001458b8b0b1e422c645848f310786009c5cd825904aa27bc58281dd10a6287460d825b01aa005a013cb0f1b8206fc5834017962e0bb421984750b8e22e428d850d0cce0b341428187006a2e040168b0708c62342008c00300262c3c002800b00222c2c0958b0713c2144c362889f0c9e19a40cb80fb14fa04ec0a689ab01ed004658b8b0f002600140cb800b16162c6400883b107721ddc53e80d5160e107c4f0864f113e057408d401184820264625400b962e2c640d3814908ea05b42a1851d04da0d7c2e380d5190a2d1c126884304ba0ef41e989b1027a13bc62540079612002c0038d390971002e0328cc6800f002c0038b0f000603ec3af821b160d001e6a68d39160e004c5878003008a03ec0ce8493000e37044f086a1008e12c4330849a801701146e08b0b1a962c24081865f007a126a004c543163211d43838abf030d0006022801b161e004c58c8d3903d607a413e8b091b8200240008b0f00262c5c0048b1916121dac2d3808b085e00341528b0b14fa14741b585d708ba0ee400582f105e9002e58b8031161e0dac584876b011610bc583889f084204dc13540019622392c31284250b520eac11d8b0b0926154c38f816d0b8e10ec434882f160e000406b8cb2800300040714009960e002c0048b17163211d406a80130c9e2c2c3f8400b961e000c0098b19161207540a48b6f002e2c2c588875f045e066a004c009001600245848011162e035458c4011961e2c5c00980031622062407d876b03fa2984477822f0f3a04a405580ad05122172005cb1716320a942938a3d098e054c06a8b0f162e0a9429382ed034e022c217800b162e2c3c584808b085e0044146840d006a13743b58c2d1616227c36f401180622c3c58b84df09c2069c58485a7011610bc22e8205018217844098c3b1362097c20080ee801718b45cc85e11362002a004cb0f161203345e186c50d8e002458786bf00a900265878003162e004c588818901f61dac0fe810d14c208bc088812f032617f40568877130e) (ReplayFast.packedGroup 2 0x1612000c0008b0f038e004a001c003161600145888013161e06b400040058006010c5854003801214540008b170012122c2448c870926001c28e88b90ece2c1c5888a5906f231645848b0f0006004c58b8001000a082458888cd046a0c0c08b8169062900260008003001223340064009962e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000000000000000000000800080000004a0100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000000000000000000000800080000004a0100060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000000000000000000000800080000004a0100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 55, 58, 87, 103, 218, 230, 235, 250] 0x4000840040000000000000000000000000000800080000004a0100060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
