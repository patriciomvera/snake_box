import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10e1c5)) (.fork (leaf 0xc21742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f478881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1a432863) (leaf 0x123816))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a2334648c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6a054)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3446788f)) (.fork (leaf 0xea19431825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xf617c2d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa25449815) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1151c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e478881)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xda19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a32462845)) (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1161bf)) (.fork (leaf 0xf61742d81b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x1622a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x16e29c4b837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722d41c835)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1c22844e899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1131c5)) (.fork (leaf 0xc21742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45588b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xd219431825) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1141f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ba35469855)) (.fork (leaf 0xf61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x108153) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c428831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227448821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x73066)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc4c839) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c698cb)) (.fork (leaf 0x10c16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466851)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x19226444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1021e434839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6704e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e470881)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c688cf)) (.fork (leaf 0xea19431845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x11518f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec598ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xc21742d84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xc21742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1da1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fa1e5cb3d0fd21cfc1e543cf8b462d321e6cb3913221b121e5cb3d0cae299c3ae43c985da0b9c10d43c7898a133405d84e904450f1659f817f0a9e0ab2178c2f705e10f060bf84d6877b2b5c56043bb87d20f9411143b983762cfa1dbc9e513ce08821dac47d0b550ebe3648b38875b177c2cf43ab934e26c45ac438f931226045ac438d871a0e3c10d439b8d9a2ce2178c2f104350e5e097813104450dee2f0859e86d30e241c3821a86cf0de41ba821a86c70df41bd821a86bf118423888ef12f10d5e1a0834704450d4e7f89000856b0ad4716434d856a38aa1a5c2b51c510cc615a8e2686570ad4712427d84fa351a194c27d1a890c9e13e8d42862f09f46a0431584fa34fa140c2811a710c4e1408d3686230a0469a430f850234ca186c2811a610a161428d1c86130a1468d42f9850a346217ac2851a2d0b8e1428d1485c3002c6864295852a32ea16fc29519710b7614a8cb685b70a5465a4287850e326a146c28d19150b661468c88851f0a3c63e4283851e31ea13fcc6d04fe0a0c62f42d784fe316a16acb3310790b4e59b866c85a32cdc335405d966a0172167cb3b0162119c09042cd8706086a165cb470a9a0b261628332858f049459d42bd9c7e390415bc2c7168d0ad671080011c450ab60db8b3e853b2cfc02b8b468537023c043429993d227ac1104291968a0c6c031832285172cf43b18bd50ec10a266498c95013f1a8404f8b48816b02d45a042859a22091c68942819a5a34bc0c0cb3f03022d0213ecd3b04c634f213dccfd19f633445c48cd2821b339c0868ce8801732fc0058293052a33dc13d8cab1976332c0058295050e33dc13d8cf919be33846688cd3198e32e414c8ca884f733a46738ca11702328a005c29b053a0a5465e8293195e0a4464f828d19220a2c13e8281050a0a2413d800b1ffe3ff4610400b801630ba13dc27b18790a261448c46850b0a1462a42818502319213ec27d18e90a2e1458c82853b32fc667429b852a0a4c1438ce319ca33446698cbf199632ec65682999936324c5bc8c9484ff09fc6248227189509fe13f8c4c852b32c41308cb285270a1c1488c9c850f0a4c14a8287050609fc6378c7118d2317462f8c59189a05646254295851e31fa149c28d19190a46148828f05163202148c28d191d0a3e63b800318f10a366428229190d0a2e13e828718e509f6140827d18c50a06142828118a50a16144828518890a26144828b1ffa3fec60f428b801630b2144c27b18750a1e13e828318c109f6140827d18a10a06142828118850a1614282871ff63fe460e4287801630aa142c27b18710a0e13e827f189d09f6140827d18810a0614082831ff23fdc60d4283801630a2140c27b186d09fe13e8c3f04fe0a047fa8ff3182d0a060058c2484ff09ec619427d84fa09fc7fb8ff5183109fe0058c2684fb30d413dcb351861002e5988c22801300245e9800a84f300245e8800a84e300245e7800a84d300245e6800a84cf00245e0800a800f00245d0800a800b00145b4800684c700145b3800684c300145b28006800700145b18006800300045b08002848f00045af8002845300045ae8002844f00045ad8002844b2cdc5998b5484472cd45988b5284432ccc59b8b5084372cc459a8b4e8433002c5978008842f002c59580088427002c59380088423002c5918008841b2c640054209962e002a0fdca9b001507de54b800a83eb2a5400541f19526002a0f4c861000d06d642f80068367217400341ad90b6001a0d2c859000d068642b8006833f207c0014199903a000a0cbc81b0005065640c8002832720440054191901e002a0c7c735000d0636398800683171cb400341898e1a000a0c3c6bb000d061635c800683071a2400141718d0e000a0b4c683000d058e33f800682c319f4003415f8cf6001a0aec679000d056e321800282b318fc0014157800e18f40024155800e18ec0024153800e18e4002414f800e18dc002414d800e18d40024145800e18cc0024143800618c4000413f800618bc000411f800618b4000411d800618ac000411b800618a400041198006189c00041178c26002208ac5fd0011044e2fd8008822315cc004410f8ada0022085c2e300090426170800481fb0b7c00240fb85ba001207bc2db000903d616c800481df0b5c00240eb85aa0012074c2d30009039e168800481c70a4400040dd8516000206dc285000103261408008818f09fc00440c584fa0022061c279001103060cb8004817f065400240bd8326001205dc191000902e60c78004816f063400240b383160012053c1890009028e0c3800481430614002409d82c60002044c15b000102160ac8000810703240024081818e001203fc0c5000901f6061800480f703040024079817e001203bc0bd000901ce05d800480e302e4002406f816e0012036c083000101ae03b800080d301cc002406780e20012032c06f0009018e036800480c301ac002405980d2001201ac067000900ce032800480630184002402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x178e24285370989136e26d8b4a85c3157c2f14293844e191a143c8fb11ee0882142c3e707c62d5a140ce9506b23a5a13ec977180a25ca005c6310c6609f4140828d1a560a140058cbf050e331c170827b19b5002e170827b0526337c67a800b1a1d18ce3128d548c63355c6b343098c4a354a146c3090c620b7467a828d05263382318cd0b05ba33c46738ce91a1233f45c58cfa85bb0a3466e8cbf051f09fc661428d84fe0a1c664427f85ba18c4319828d051e18bc13f463385123262318c621194d18be5a38b3f18d2016c633462d9c26001c70a462b9c9a001472746299cb6220c72e46279e3e11a479045b99f2a10547cb446d88da3f042dc8fbe88db11b45a642df9fc209e47f142959fd200247f54293850e333414a8621052632aa143c2df0c4e0a2414346278c4232a2144cc9305122ce404d8c948c4b35245a187491a95188e04b80931692262c59c422b84562d0212ccdc904b2372a310cca1016a328a30fccfb19fa1c2c38282248c3b074411141bb8c961b120dbcb4510e22644326889481472cfc0db80a30375186e13082228c2f0afc17e82968c2b2d3447c85ae8c27266c4cb8b5885df000417782a1052d183e32586468bff1b441d74245830202d41154243968208cc11580a9044609141218b568bf32d042f685f90bfb2d042ad85fb8152088a2fccb4102ee15722fbcee51dce0fac4b08b488beb2d3455f8c0715890b361bf82cc846b08d45a045f180de01cc10045ef810601f410045a58b4a2d32201cb4706ae088c02684028bcf2d3457a89dd157d17961ea80eb07b5178e16284d68baf27544eb82208ba71d7c59e45cd8e822d0a2e0c6f1044916fe0ec81db043516765a283230522133426281090b3916be56989cd158d167605d82228b331fb459e458f81d2088a2c5c5330a722d5a2c4c6cb1671161e2df823f040516060ed8086893b13a427582228937127424d821a8aff2d1c19e84688ae723a44768224822b001408a811305c915c602a83388adf24b45a4456d8b6a12142d5455d847608ca2adc22b0462029c29fc23d0445133e5338a6b05560c6a25cc25f0fa512ce7ba8a2b1eed120e4af8963044911ae2358483149911ae52689e31695118e1008b750409105629f8a691689101e2708b9109b510161b784b28343178423541838d2a1b12095c7710eda2d6201ec76f0eea2d6201dcb3f168e13d42ab8473066606dc07480a3044500e6487840480572d0c39c87990fa50096014802b004a089c01c803d00c2018c01d81a1080e04ac59e8b45169a060c5338b3916861fa439f87d5099e0ee425c8b4b15061002095c059004a009c59f846302562d020c1cb3f167210543068b4313221fa40c1846909e9060e5a1897712f221ac0c18b47044211cc39c84cf0fa9156643582208833243420c45519f8e17cc7e4441990d625d2203c0250056018c01d84070aa22cf45a28a67167e2d1c20183371696159443784188aa32cfc20380630056009427a446d9f7e3f042368ad91691152e3f487d28a3325644a98224880f00ec5a280391672101c5a344af971e06f20daca2d14622d620d0c029007200f401d8b45167a00940da84af1672299c4c880610006089c5a38b4116722cf428c81a08a8f27844ef82208a830cdc5a3451d9b02365227ccdc90482372a278c6f30dea12f20dac025007200ec59e806100522d0459c8b45036a2d1c27c8b42825304a459d44bb926a2d2225ccb3f03822e441dc440788d211644c8845284df3ea41348faa836b1fa45a141a196862cfc59e8b45167206940c281a1171e09bc0de855f0aae15945a583cb0e7e1f6c0b881890442277c25d41a1969a2cfc0e083b9030205fc2b28b4b097208940d081b509e228744f185e5080d13e628e8b4b167e13e4137873f0fa913e659f83b908e6159427c4535890a16a21f5cee507d63b9a28fcf751eee28dc51c82248a3b2cfc0bf81c104de2d0c39f87d482572cec135812a8a331fa45a1451786de168a28ac36f0b49049659d8b7d0249144e75c8ecc89ff3cb41338f2e89bb3f2c26e446388c600ec031802b004a13fc5a18b3d168a299c59f873f168e0cdc2b284008a1716dc2d144ff967e118c031802b004a13d227ec4850b4113e653389dd096913d65a38557066d13c60d081b503d109c61388fd489bb09c47e9447588ea2d22267c805168511a62348b46897b2bbc5728b58897721b4529448f88fa123a256c5a91732167a0f4ca21169506d65a281b503d2224a0d2cb390fd21b1a0d0cb45034206944494463807600e459c84ad168a2d1c22c846289732cf43f4873f031512de57788031635062e59e875f03161d720c6c18d167912d639f8a54895f12bc59c44b38b6a168a0c6c18f031a1d6a258cb470aae0ce2257c99108622d0a256cb7f1675127e2dd849383ba1692247cb4d0bbe101a23bcb3f03820ee4239856517222d2c533886f083111d61d18ba7074911ce59f8557077111c67ba84ed1eed11b67df85c91f8111ae0ee85aa84e33f3c1388fd088c726444dd845288b71e6c3cc822088a721bc4bb443b8d8a2ce2218cb390fd21b12212c73f14a910664ee8a56882b0f345a141c183822cfa206c2251062224a203cb4d03ba101a1e6cb390fd20f32203c5b70b4d1016486822088072d1c19d8bab066d10064378a5086770cec5a343fd84e2) (ReplayFast.packedGroup 6 0x3f7216bcfd71fb90a361468d7680170a340058d78851f0b5c6b0428d8eb20c241948313051e0a34694475985ae35923abc2d71ac50a567ed829484e33f34138446d9f7a11b23a8cfbb08d91a067dc86808e9f3edc340426f9f2609ba3a6cf9104dd18be7c7862e8e973e3431746219f1618823a4cf890c411d067a686278e763cfa1a6cf1d06990d2e78d834a89ff3c6427f86271e4d13fe27f8f348e771cdc39d8f130c4e3c8a39dc4ff1e611cde77e87359dd21cce76987319d7e1cbe757872d9d321996741862b857a39b2193ce3d064d0c5e71d8316862338e418846299c6a0c3a15ec32b0c5218ac71982bd1c8518ae3158e508c5318a472f42b59c060ad217ace0105e90b6e6ff82da8c5b37ec16c432b8e560cac3168df90cca3822316c62d1c2d1cae6f187299b9a1c9e6db87259b4219866c986599afe18966b5831585c6356a186cd0105110b8e2dc8625062a0c346918cff05c518963128d4c8b7333ac1a9ccc119a90a0e62c828285bf315c141429586a60a5416f8fe6852b0a547f7435386a616e416f8fe48b730a547f6426f84de3e9c2dc8f9c84df09bc7d8462f8c5e3e942dc8f9a8c5f09bc7d746218c423e8c2dc8f988c4309bc7d6434d869a189c795434d89fe3ce21a5c34b0c4e3ca21a5c4ff1e6d0cc619886271e490cc627f8f32864f0c9c19882bd1c950cc63158e58864f18a47334317862e0c9c15e8e48864f18ac72b43178c523992188c311062e0af472343178c563952188c6291cc50c3e1878311057a3912188c62b1ca50c3e3148e60856b0ad418786651c210c3e3168e1e85eb0d3417a86651c1d0bd63168e1c85b70d2c16d86651c190b6e3168e1a85b30cc416c86651c150b663168e1885af0b5c193828f1a4e0c4216bc6251aa10a261448317061e0bd469242898c4a353a141c2db0c420a2416c828305ae18ba2c7c65900862ce2191cf111e1e0c8c78784491e210c8e4c68b48852f00045a283230522163c14b455b8ab62d022c0c229015616020b2c247033605e40b245f79dca3b9c2fb866084f309e4589408784520234043465d9696177432e46178002185a391c229019a02ac04347218fa22d0a29acb4d0b6a14d2202c4051699183e113860e8e3b08a405780868e3308a42c045af8b5e2d322aecb4102e61572363c001054211fc14b418383062ce2345c2290d1512de3f48b428013002425b461985d62d1a1c5c27510110dee5a6838b06f5154e2a9800908be182c30c45a787be2dfc1ec45a396721b1c5ef839a82532d342d38bbf0b45049609281288e2f1f545a140cb84c2032a38ac5a71699167e2cf8b4c8b5316a45a644d789ae2d2a389c76516790e7e1cf8b488e1f0004410426984d22a72386ca1d16951c2e5128b4a8e0b287c5a546ed94362d2a375ca231695184613c8610820b041459c46c58d8a2ce2374c6c716711b9e3eb8b428db71f4c5a146d992662d22368c001052d1b364988b4884cf099c4e446cb913a2d12364c24702c90e761ce8b4887430e845a443a387462d221d3c3a7169111e61338478874b0e945a446c38452021a07fc0ff167104060808b388207040c59c4107820e2ce218dc31b16891b061138036837b06f459f431986322d12172c00505c9136626c8b4a89c313845a544df89be2d2a2bac2690ae906e60dc8b3e80eb000c03a46bf848e1c3a117c22f168108c61188b40845b08b45a0423384662d0219ac335168d1af61918b4486430c845a2431d863a2d1235dc76116791ae63b18b3c8d6f1d7459e46b5912a2d12359c27916251ac644c8b44867b0cf45a3433386662d1a357cac516991aae55f8b4c8d532b1c5a646a795862d32352cac11699048e0918b3a8243048459d45a18b422d32351c2290d15196e3738b3a89e71f545a144ef8fa22d0a17cc0090c310b7627784f316ad010e0218b450cb62cf2147c2f905ba34146838cfd19f609ec35182dd1a0a09ec67d8cfd1a0e1bdc6748ced19ae32fc14746a3967204dc6738ced19ae32fc14742dd85ba1a8c35282dd197e0a3c66c8cc105b6188414482d9050618bc16b8c5716da3162352c2dd19a6335c65f828e8d47334466b8cbf051d1a865a187e900550f8e1ed83bb07ce0f8c0e581cf16ad1a7617e830304351a665a585ed169605fc170469381b2035c10d469196721f9c34f83ae8d1f2cfc0cd817905591a3659c865703491a264b98bfd12f11a1e1b583bb07511a16244821a824f049c59d4337968e0ccc19b82b900ce088a341ca5517fe2932317c62f18d511b62368fc48d0311b47e142dd85ba33ca144c289192d18863108ca48cff29e452a467d968202c4135822a8cf7225c5a2420784062e3410346799f3e2a0c7d046739d2a0d2474b466f9dca2534773466d93662cea335c991083225d443882208ccf220c17f89748ccb381c13a8e048cc737646de8db48cc3256c5ac431f863e2d1232fc98d130e2d14175831a8cbb0b14270465382fe137a326cb450c930c8c5b5831e8c8f0aac1cf4645871a16aa321cb41046608ac26f8073093919065a483bb16920dac21983a6837f06fc59f463f871e25e231ec2ab0b8e131231dc949128a2d621d6c3ad169918e615585b5098918de2f6822a8c6b193c44a46338e761d0c1104275968618cc13a8b3e8c67201459d44ad895a2d3219cc339168d18c63a287470441))) (q (q (ReplayFast.packedGroup 6 0x16e216cc2830626113416c8eb085c70a0c18982e28cb30c4c141865890fb0a0c18986251bc915a618982830ad10c56189828306290c361898283061909ee189828304f51d6600587588e670c4c22682830e651e4e16f879284df0b7c137475185be1d42317c2df0c5d1d2e16f874a8f0319e43c0477f8cf21dfa1a5c32306950d361918f0d069921ee33c8f44856319e47a342af855e0ac45a4487996920aac219836b073d21de111849d054e131a43ac17f046521a627c8dd690cf14b47c341279676119c09382c7015a014c10d486591fe2404110486381ee088a430cb3d0e262f842e941c183722e540e0485f968a00fc3e443f79b92095c6e543ef87de0fdc5ab485d968a0d1c020832090b72d2404c85c7073921662f68b4089272d342f0849290af33f437b8cfa85132d2475e83eb051121565a085ed02fe08b2429c283062635a42b4484f86860d145ab484d86ae0aec19e484b90e221264c3897482072ce40818b75020d211e7408b471d463a94422c6731d1239a4739476f9af61dbc59e48439d3e3a843398e690e5120fe16f8f6f105a1e443a8874b03f709c43a784dd107d07de0fb81fb0dd520f6234833290031fa404c8b388e2315fc15b400b8626355c41e800a8cf33cec24c8f3c8627347c0b78d2085bf19e45a58313167d0a0e59e82830b1e0b7a226c71110022d22191cf111e1e2104191844d168921062248b38907f3f7c14a483d851e0a32024c049004a1b02170c2e1169515862b0854f14a120ee220844b16ad20de23489b307bd20d667e813719f506b60d686ea90672f7437446f58de61bd45ac4047804a011c36041b38cf606cc35a4449906626942248b449067268c5a441ad835a1bb21a7c34f044520be7b7879105ae20b67bf8f8108e23d7c7b4482b9af607446be48259ad21982144cec504ff3b64777427b84fe09ec14448239d3e20867398e88903f35ec3b58d7c8203041402c810087f73b941fd8ee689b72d2c26d8bab09bd20767a98f6890372cec05881209033299c59e48178b6e16aa40ac9e91029120e77284831dcd15be5338a4e830f12ec0c3856e902b209c387481386020bec10d4811814a032a400ce2f056238c2226cf0f089a3c42388ce2f055e38c2273c4e71001054638886be829733f467d814b02a2088a2bac1cf0ae9203e76e8ef282c71adc0b186b8901329745328b58900f3d5c402cf6d1efd0c4e7cf85611f410b5e3c9874b04e21d3c16b84dd062520062728b568fff369c6de4655800208820b4c6550cf605a42e947fd8d5a1a8a3fccb390d3e1fc436247ed8cfa1f7c3f1c1810dd91f7e5a085ed02fe19f23edc59f0bc22d023ecc0d301aa086a3ebc22f171e08c23eacb4905520f941d3468b8f361f343e5845a895b2d342f084ac8bff2ce434a85ff0d151b9e2778be50dcd1f4e5a0823b02e61eca3e8c45d01a210b23e6c73d0e7208823e5c64f05251206240847f043512664f68b4d0932278c5a547198706034c38c47c9863a2e9419047c7968208f4054822e8f8b2ce434d86ef075d1f0e59c898b0d361bbc3f483ae8f8320a438747bf84ba2d5a3dec5e10be61aaa3ddc1c503960eea3dcc21b0b7e05923dbcb3d0b9a152a04fc09f16711ed613a86e68f672d041198b83046912be59f84af077117262dd85c90d491ec639f8a6314b11ebe17980d50f391a1624386848f5b09941368b568f571fec3f087168f532d242dd8091073d127e24f8b4c8f4f079c0f2821a8f4b0a8c36847a384ea13ba24bc497092a086a3d0c099073d101e2038b4a8e3302bc04687188f3f2d3456989d30d491e7601f819d0d811136226899f16911e5e182830704351e5604c8b488ef322044b947418e8226342248b488e83264c5a24199832a066437642af855e20ec5a2473b9de63bd41f58ed91d763b1239bcf4f1ec90cc67a08f1506611cd67758efe8e670c3c76d47319d823b6a397cec11da91cb674d8eb08e570af474247299cde3a12316ce6f1d1518a631686288e4f373c6f247259b9e37aa33bcda31b7119d66d18dbe8ad315a46ca46659aba35ca171c2e31ad919866ae8d6c8c57189c7bc87411ec5189e19587411ecd0cae313832b0e763d0a313c6271ea10cae19583310e6e3c5a195c32b0e6a3c02195c32b0e663bb2195c30f0e623b5a187c30f0e5e3b0a187c2d90e5a3aca16cc2d90cca3a7216cc2bd0c563a1a15ec2bd05b20c3c1958e36857b0af473842d98cb20b643958dfc8cb318943948de68c4b16e43938dd08b7316e43928dba8b7316e43308da48b7315a432c8d968ad30c543128d82862b0b8c18a8d6e853708a4009836305350b8e18682e31abd00de007800d044e014c1e4803688db270c33b4353952219d2194cb0b108109de585877880bf09dc02f41d78ad2075a13fc27f06510a2613f8ced051216e4681430d84fe0c341a98cee84df09bc236474d8e9a11b23a8c26f0ea11e4e3a687508f233dcc7c2478f9ee23e123c6cf731f051e2e7b88f828f033d247ae477f9e923d6a3becf0b06991dee7718ef88ee33b8477c476d9dc63bda3b4cee11ded1d9e75c8ece8ecb3a4475347639d263aa23b0c3271cf50ad66f882b48ebf37cc15a475d9b8a376a3adcdc71bb91d666ce8dae8017002c6c6432999da0c3213fc32904fe3312194ccc119b10a567ec829486273f5c14a43099fb2) (ReplayFast.packedGroup 6 0x19bc768872e938b2cf432889c493a3026c1cd49c9853a0ab24e3c37311f22d224e2c16110c126ee08e89ba938710dc5ab46ef8dde2ce20d9c18503651bbe34d86ef0b1127067bd862e937f071c0e783ba937b24144d98972937718cc30749b796920e945bd83a68f032d342db87148eb71d6c6e08db48eff220452741858dd2061436246438022005c16682bf08b20f522a2c5550a890d363218b4a85630d341584311869a1dfa16dc2db06210a361468d8a85630ac43c044ff85623d62193c4ff1dd63c1218bc317089a0c9c73e487b862e39e23fbc3171ced13fe27f887a86973c241a545658aca2cfa12fcb3d04be1fdc59c47898f121cfc3f286da8077230401d49b5967204c447081068f4b1a7410d86850f491ff622c846913511a5e47786970ff925b63a0896c8f432d242e387a0902b21b440a47db8f0e2d343c487da935f1e1434b86a28f571eac5a1479d969a2b4c4e68ac085ef0bdc3ce46539696177c329429b801a0a6a324c64916891f0648687c089db140c27649ad890e0db415186168383070459f46e78dce2d0a3e4c7c916890b5615782d48edf1dbc6be46658eae19924d4c98b12f12696440887f0441268e57a86a8933f14f429d8b56932f2b5c35349938f0e1a924bdc055066525b64c3898b12c22d124b5cf070695258659c803f020d25665a28a670cae1ad24abc6570b1e0c6a0d9c1b30449255659e864b1125254e4ee8b4c84cf2664133495195ba1aca4a7c48b091a086a3bec77d0efd15e62bc8b3c929b12cc5a5405b80b62cfa4a4c36f1d7524ee4c5897880df01bc0398202926f3bbc49ac87b1e0613fa498c021003213cc13a855b014a2d023ebc02100322d0426f80a50fad204617588110ccd16666bd803d1af9074e6bd81d31af915e62cc8931127607e42c185790b262d0c39f8935126e2d024a3c13b0dee2cea2ccc93b126207e42c185790b262d0c39f8598927f1f5c5a0493b8af2164c4a285930af201e449885830b2624ec0f9809300de2ce45a1873f127d251603e8083040501e603c807f040524fe3f4892a927b2ce41d78bd50b1124ee49b8b40873b1d044c5899116920e741558b44926f008400c84df0152032a2cccb43010601dc2cc4935968601fc038859984061664495418f831e089229fc021003e006426f853e9267008400f8cfd19f6052c09d8b3910ae2cea494c92d12ea262c494493192622d0248ec079123924c659e85790b2617c401080190b06137c102846316721fdc5a1873f12551cd6238851f16950cc639a8330925b23f4496492f84fa24b61b78b48925713cc13a823092530dbc5a44925916215664388558924312cc7b48f4b1ea5247603f82008e2b2d342d08bbd0e29246e4c5897e92332d2c275817709b5245e483822110fe25ca48ac0fd0445244e0ff807b040924466de8dd2911b2ce4669888c900f1d2c15888069023261c5a2453f872e204226fc23b0a7d03be26b80ef09bd242e5a685df03ba04a2483c903120e0882484c03f06350b765a1845b09dd04ce099813505ba0e5a165cb4705d60b2a425c98711f2212c20c82208adb0dbc2f0856c920324144d9868891e32d1c19c8ba90a811e9615f836d0f49212647c88488527192c14948ed9672264432b86e891d723e4474c98b12e9239e5a2831f17460c72472c50d0a0a0ee23cac09b079a261c3ca48e38a6e2d12031c06300ce03fa323c7411322262c5a2864716912336466897891c30334067821a916b165c2c888e089db13b42808b4b044628dc45a444388862d5a470c16b167e05945a048df85623d5a46ec9870f2a233a46dc41912ea21c422d48d9854a088a46bc09b040123565d183a291a705f426d48cd92ea11a4466454f9696153c26b48d182422e1409148cf8e82261c1d145a7856e169a1ecc3db17520f62466c8831181232e5a483a716ee0e82464cb430f9a152a45fc11d023222fc5a148c788ce2d1a462c05709e9230e3a08974915f2cfc45788c1968e2cfc02785570a8201a4239409f8fce1a7c362409b8136027a45fc7e50f9a1b6a45ec9790afd22ee3c38ad7159122e600183f5044522de0bd84d68207010408148b580060892324c0f701fa1922459c8510e1d15162a282848f8327643e041bd967e06f45b781be916326444ba48af80ae00ea456c16b09891f0643587c0913b111c44e477992e61de443f845a9157097c0ff48a994ce1ad2453c26b168122963a08987073d0ede11083b710a221ac38743cd9672195c1e648a38162048a450c4af1681227e16380710241170637785c0913b2d1415585370635226e4c88976913307fc05c8202912f2d1415286bc912b042c1114893967a1c6c53186b689fb2d342da84fc80b7016c5a348918a6e18f2446c27b061a20d4673488b9692222c1ce485b9692026442d85c711172ee41cf44098b760e7a063c74108d210244be40c3818e030c1dc488984c60892417c2df105d0b5e16f82d68e9b0b7c3a64627864619e4141844d0626189a3bec3230ef90cc633c832306611d2616f874886570c4c33c8323050611341958f6a89ff0c8c27f475786261d5a314c44d0c510af6189844d05060af47454311889a0c42312c313050618946f54317889a0c5a3b0c44d0ec10a3e189828e851b0c4c146430f85061134189830f1da91cae1418313089a1caa2dcc3130506)) (q (ReplayFast.packedGroup 6 0x2cbe394872c965b2d1421c831a9657234459d4993969a2b5c4c945bd8b7a213a594cb4d06ee2a32593cb430e7e1e1c36d4b258fa617f2591c0a504452c8657286a88d9305ac3644b1f934a23aa328c6510de2168a3e8c38108721f42084c23f04722d144af8108963b2cf432b8a670315082e1058202963717042d14b1996861cfc36d49e9870227a23d8c9cb0f612c260ef86da90473a045a38b451cd619cc4114ae38c5e07ea50dca13046527de1fd822307eb3b941fa8ee690873a045a38e751d12210a4f9cec50e76270676c896b1dde237c49a8f6d1ea63dfc7b489c103f522e67728ee707f622e424142539b92094c6e54853934a26cc4bf483f84c20892417ca470d49095e12b8b09075d0fc677283f11dcd1d3e5178a3516b119e61f58eba8c2f0da430b462b96963d7c7b48a1a8c4f1d3c26e462191de26cc4d445518b962b4c262444d8aa220ba191c551107d0c4e5718cbf10a50b5e2a882d685bf2b8c65f89f313ee189a141c9f315c632fc4fb82df062619e4191844d050618ac310432b93e62b8c65f89f706551cb64f9872c857b2b8c65f89f70579189665f8ae30c491d9e4f987668a2727cc289430f93e632fc57189f7061d1cae65f8ae30e5516e665f8ae30b710b8e65f82e28cb332fc571865890fb32fc571887c8ad332fc5718568862b32fc18a427b997e09ea28ecae30a391d66571875880172b8c0058d9d1b611cce4f98ae3197e27dc39942718aa209c226ec55109b92c5e4f98eb4962b2b8c6cd4b1395c63662588c9f31d6d2c2e2e585b70d49042635e82910212137a348c7e70d222c2c2d145a9969a16a45cd85a0961f262c4ba4b0d814a048a585cab31613112418d42d995c627cc65f8e8105b107ee2a8875103f52c1e27c8db2800f001c5ab4b0594c61cfc5274b0387762d22580cad301322d2257fcb4d11f21e7a50ac5ed14292bf63dd81be95f72b8c65f8d570ad1093e1278b5695f326ac50c47258e4a0b6a57bc415149d287e0b58a1e817302e43d94af38216030411149158102019c48a4af188ca0be2576cb4102fe1eca574c5ed168115462a88b408cc7370c33148c5918a2d1a4dfca6709691eee3dd89bf0509095e1d78bd70735094e12b825304452b8e6c781df1b2121a65a08db51b8221a20efc1df16812b865a683810bc22a1227ecb4d0c1a0ddc27e4a85969a2a142cf44cd899a2e342644adf89be081a534ceef14d12b661508692950f17845434ac584be13ca561c2ab129e009c18d4ac191be3db255fcb4d090a10165a685e10809242622389089553111c55445e38556178a55ac7270c512abe1558aae9567163c59e4aaf8b6a13322a1c2eb109e2d5c2a1833c955b02cc06087b295570aac35e4aa980820c92552c72f06610f761ee8b8307bd2a8e1dd836f07512a7e15f8332953b367c27c8da71221270e22389c2953733f467d86ff0dfa2d6254cc221120e1c3a54bc5e10cf92a565a3855705d60cca086ccbf021a050467e8314952705ac0b2488d968e155c17f8332846b137c11a430d997e0c34446418f9b5236f40c745158bc21452548c987050e25d2547c7f71d192a362da848509fa2e6c2d4480792d6201a436c86d10e6088224fc5e106de16ec1e78bcb093d2a2e10d8a89815e0f52543c4850c1a0e0440b4a85978e1692541c7830f0a0882540c4850f0109361ab824d109d29f60b68200861b0c3413d885719d129ee3f484f294ef2d1c15c8465067922de5a58497058a22da1c6c19b033a0e3253ac05900ce0c7a4e1cb490556216a09dc12f027624f24afc42f138522261fa895f111129be16d8dd31bd10db61b6821a94d702f41114a69926a3d4a529c3d517720f5a525c289126901f61cf807d074d0b6e4fb82da8c5327dc31442f593ee0bd23afc9f70ebd0ad64fb82b48e5727dc39542d993ee0b62524c99112fd2226444822294831a1429b852e905f3d7c5a584ff1eda20bc3c88f5305ae3d2c2598f7e8cbb036402886c089af2d2c162865d0166135a519c369079d0dce1b988fd169128c60bf84e2945b26cc13e4a2b87be01dc1ea4a2988660dac2164a279672267432b86c4908f3a3c42343bd969a23e41de4a25969a24143554a2383c60e240568086944319bc7684a1f8b8e07fa50ec7410872111c4ba88f9169118466bd87731af9063e27c8dd282c7058c0c786b88b6716cc3084a1b9ef63df42598f4b0e6d13b67ba8f77147213b2140ce951d2e0a041a74a198fc21fac5ac4a17800a089205dc0bb099914fe049853e89632d1c1ab84b0942b2d2c0bf854e942708fc11c8b56941f21bc4c38974941b2d1c19e8b710671282e74a85731d2d280e5a3855f13fb015c1994443889e110a4fdc86f10911f163e28b4a93f315942838a548f8b157c1e04707969a271c35546ef96721bbc5ea87c48e031c04383851e93ef37dc12f8df4851b0a346b48d7093e73ab4755837311fa2d22276cf7509da3dda2b2c565168d1bee2e58ad307451be637c86fb044903160ff80c5040127c65cb81fc93df10d446143c19696177c1e0429b91c20a6a4f6cb4700ae118419940798446137c04b806f80f2251403780ca89b3295c5f38a4c85c32d2c170855f058a2f0c26c49eb968a10cc155829091d30a1c47449e986de24b44748b48904f209c4f2c2870e1d278e01c897293b724d44ecceef1de2) (ReplayFast.packedGroup 6 0x306c60b8689168a308c011802101ce12c2611cc230aae2fea611cb4103ba2f22610cb410bbe05fc1154c1f8bbe28c243acb410bbe21d260ec7e515061b6a60dc557182e11a42758b4103ba2f245fd8bab168930660ee8b4097932f245a04c17982e2d02488c0e701ea15fa29ccda712222d52227c539089d305e02a842d181d304633288251625303e0ee85b7152628ce2f08a32885b12142164c0d88d200ea413cb4b0bba209a275c0e701ea0cfa26dcb4b02ea13ac26d471f84762fca0a8c71f02a1301e07380f51419301659d84670b6530062ae8c0098072fec2fe4c018bfa03dc2fd4a41935618fa216c42d148216142bd859717fe300459c4a41885a23e440885571481300639f88f917562d141538bfc97ff1cfc3f486a1163e1e6c36d4bfd968223e45d58b451022155c5fd84df127e02a4111855d02da1e8c3c3846297f7013c1a388f0948323e45d58b450b6e2e94297819d033629040f185ab16812fe659d80570bc22cb405886430d25048659d819d0336086c349812094830a845208bf78336086a5facb450cae299c43686b497e705b42314bf180aa1eba216c9bb1681072e22c842c838b07140e5822297df1e1c3f286da8d4f1a9c60a86a497db1f9c36d4be79ba60bd25f2c499149911ae47b88fb0c6211aa5f1c141044506a60d482c697c33a8c3b34bdf969a11f42ee83ce8fa30bec56e43f985e61f42003cee707f2001a5d6cb471d0219cc5d6430986120a525eec86f14a116ae2f083690b55167e0ef87870b3d0b6e6da82da97b73bbc1a54bd990f63a32391c1e70e451b6634d86d8830b06141124b7d8b760dbc0d041e5968217840f28b7c9513178454446f999fa1be467d4bd584f619825e9cea316292c1e1c08b0697a333a43108cd2979f16ec04c820285af3b7c39882d6960f17742cf47499eaa3da47c0874b04de0c2414a8b690e9211c47bd49db8e62276a03ac04d00e9242e76f8ef289bb3dec26e48b788fa16dc48546259b3e16e455a8b070c510d860528b2a84b326cc4bc424d94260d84312424b849a092c427424f9b92372c12c824e904f004c00788b68537004c00a829a8ebf21ac0a18826823f046408f43178ebe0c5a15ac2b5062d1d863af876096230ad43b0430984e20c223b3cb110ecd2f065888eca962b2c44764428d851a2c5217acdef05e92c4e6c38b12977717cc5a04ac395862d122a1c543168d1a1e21a868695b7077456d4b3783be1b6a54bcbc1169920164028b3a8a2f145c5a646518ca22ce2546ca97168124264848b44942b28545a54a87951a2d3224fc49f1699145628a8b4c937707745434951823226ea3f9c7f312a100de06780369447033451149f9882a27e240ac8ff10290b4e02d82d28cd3016c59b866885a3016c168480b90162d0233cc67905112bce0418af2831f063c5a042d79de63bbc16b4b0d99fa33ec5dd814a8e9f1d3c7bb487d8b6e1682159c2b30da1048605581208b0302442c0462990fa18a24ecc097019526864ec8f7492a326844a849479676251c5864bcd845601cc1194b8b8f362692392cdd30e49202e6da818e8c4b2e2c26f42db8c4a0b6a04fc09f16710d4e1a9880a97931784592494b93661cb236cc94b0db12f0e28e867497832b4435448539316214a5dec74b09b90fc65d8873084ff09fc1a5400787e2001c2fb4b179d422c5a37fc49908fa264a340ccfd028233ea26ec26f0e9209c4340830909ba0a521eac46707a9047e08f88e8889b0c441a5844c8dfb33f467d86fd0dfe12f2226c32708992cb65968b3a8e4f1c9c314461b9eea3ddc28f85030a02186a5ddc0050df116ce2d98b3a8ad709ac090405f80be15aa5a7cf6d06461e447a98f4b09662d3a5dcc4ff1ed92ede55986c48e4f2dc439344c989922f1c2614bb19cd62d145a38e810ce62cba5d6ce8917252eae4c3886f12e92e9e20a84cc974737b417a4ba19b0a2c4a5cfca51181e2932545c2cd15152e761a0889687ab0e241ea45178b76145a544c38915112e6e2bc8356973308ac0ff80b501361a8a5c9ce9f162d2e3626f8223012607f2596c26b059d142e0ee85e10a15230e59688c306352e2e1ad8a128d0f026434341e183c2078c10d4b8980e6020c1ec497d88d2106c4be4b859d8a3b625c1c34105c90f5605683d497032e5c1164b7f968207645bec1790cf927664ec8f7696f714746d44b79927e179426f4b77856e1bb25b8c51d0ced2dbe1dd85fa96db2d842fe48899dca3b9c1fd888896d71d245b4c68109b92b6e2f08ada96cf39d4744488992c622225b2c67715692d8e74f8b171d89210e4218b1696c32d1c15c834106752d7e002861e96a3237c7da8b5096bb3b147a98b5b9db224da2fdc3df07b60ae42fd4b559bd20b6a5a9c3df145622525a8cf6d169f3dfc3a581fa966b2d1c11e84df06ae0ae419d450b893227742854b33969a13c437a8acd0d51017602d805c95bb0afc368482390462c5a56dc94f102d196632c8628900b035c056812085af0c441a5878b11be201416b49d98a02140c11148d1969a253c3c047bf84b61efa33ccec71db2276433c8eee85ef014406782f68c2f185c10d4037807e00da2d9c0b111a1113e12e844f0b6526be597872e915b16dc456472d930e21bc4bf472b95ba2b6c5ac46ad8d5a26ba16cc72b05b21cb4598c6731cd122ee4ee8af51175)))) (q (q (ReplayFast.packedGroup 6 0x2ce43f48b1a811710b45a6808b11060bfc17588491689022e2168557011612640768b3b00ae119c27581d7027607d425384ab16822444058826b1672048c5fd826503be1f4c48e822283eb2d3447c8b3b08ce015c5a2898716822444058826b1672048c3f488ed11b606343de81f484cb1fa458c41f582e608ec11641d781da022c06e81af9676015c2448693165a2d0209dcb4d0f0e0ef2076c42d169a03b40d7813b0aae10b40458499054e12ac2538b4d11f2264c5a081d703be118c5fd84de83af04ec216808b09320a9c25584a7169a23e44c980dd0dce09d45a0855717f6137c23181db0b7e2fdc02a80a30446024c0fe825f163106be5ff8b38827710b45a680ed11f2283c5a240ed855e10b4045849908f62d2c076813b054e2d3447c81410956129c22c8b390d4223e43f48b410e7e310c36d84f303be1e6c59c898b0a4a309c46086d709be235c49e413b96721fa45a288ed10de2d1432b898b169a23e452486b5137229cc5368b328223116402b80b104d61a4c09640ed811611ec5a584ab094e122422c8b4101ba12642168b4d0aae1c6462587d90d0a2fdc5a2805500921b0427584df11f2050423181df0f7a1b9c13a84770aa62e3415680a304b62dd412e80ed043a088c06583ef022223c207ac9a50f61022e2168b4d1682022c47c813b085a2d3404580f5167206bc3cc879b163d06be3f48b1882772cec488805708ce02c41358b3902461fa44c58975005604ec3cd8b1e8277262c3f480570f6e1b6c43f803b0f9a1a5409d4141969a1e1c56b86a681eb0504045842d169a23e45a086990aae06bc0ef878717f603d402a8c53054e0a8439f821b09be02bc046893f040e2eec57485eb0baa097c12d825d09e61eac427827510061ecc0c089dd0ef22a5c35489ab0e222b345ac8a790dd903d62ab8141085a2d340d78bfb0f0e077c5a080f511e20d141a1873f035a075626f87d3044617f404985eb0baa1efc10341ad84ea09b4132871704be06b42e185bc835f05042168b4d11f22d0434c86a70b962b5c15382a10e7e12e40d685bf00aa022c2ab814116821a642168b4d11f21cfc25c87a305420aac15386a7159a2b440ed8c3f0b7e2fdc37386db0f5600fc15680a3095e200c3f4821d043e2fec4788223068a0c2c04980ff028e24541ec83910726075c0ea803d0eea29020d6c5570e3e2fec037c4df00de088a0a0c42d169a022c47c8a0f1689022e5a084590116244459d8057165a09ac40280b102462ce43f4814118a62b620c6cb3b128e2f8a0a0cb3b01b2155c02b84eb167209ac5a2899d0cae1ba44f689470282036c11183610d25022e39f8b4103ea077c2ab8bf1174a314c15382a118962ce462187d3031a013c02a822309be086c166808b0f661c740d7842b0a5d06360c6842d169a2fc45a081f518a60a846258b3918860a9c34c845913ba183c1c1842d169a077c3e98b390fd20abc2ab8bfb06660b2c59a85fd0f660f440c08c01035a1bdc612845a8c1f27740ef82af0aae086c5fb83c5044e0ab422d8181035b1f4c2ab8bfb066617f415b8bbb0e1e290c376418d97e210b45a08b4d03ea314c1508c4b1672077c62187e918760a9c3cc8865156e2ac432585a30da6183c3f1804f09be17e43d98181148628fc37581ad031a17023f1c1df08b21f4c2ab8a4317f60ccc1658b35056e1f8a600c0af0fa62fec1998b351802088c1d8808b01951f8e3f187b2946317b45184bf1885a2d340fa879b0f320abc5a28c37168210b45a681f518a611642ab871917e130de61e8b3897e31e6c3cc886d186e0adc06d881517e130de199805b00aa086c000868a97e3086c113845a83eb1cfc5a08c530db61fa459c871903ea0a845f841f5968210b434c8c4d0db61f841578b4514ce07d25c6c4eb186e028c10d8049171907d65a686a715a227740fa85f498a707645494c51968a299c0facb45130e1cb443789ab0d9629640fa84bc94630b145184c4f843616fc5494c4d885a23e45a64c4b8e322fc65f8821a98931fa436d4c478fd21f72513c4630402026c51343c597ee086c02a83c4988b07241114c4384ea30ea620cb4d0ef2179a61fc1df0bcd2b16027854093e309d4562499b933621c24cbcb4d0f0e265a455c9f1115521c656886b28c6b2d144388634987b2d144ce8bf48bd317a4136855298771fa438b4c39916a1a7261bc0db066530d652e8a58986709ac1e24c3193661a22617c9b30db609f43c189a497ef06745fb4c2d816602fc0de4c2b83020ab212ac7e51155094612a8251044508de0b9823697e7355c60844d79696177426b49119676015c1358c0486c3059c3dc432d96760cb41b0835688f304d423c45b99ad216e22c9c1c90381021e0f18086885b10b42ab8bf3167230a447e8c2b0c1a160c2c989291352220c48888830fd2155c39f886f09e62d1413a8bfb164930ae2168485184530a62db848518362d02613c9a512fd309632585a281eb039c07a8338982f0154156406f812601ba5f9c48517e618342168c2297e72fcc5a0842d11fa12142db8c1a8bb317645ab4bf3982e309415382eb0aae1cfc2db8275168207745c785e10f8e13cc3f28bfb09be2fcc1114c2597562d1260bc485182e10b447e85b718362d02611cc190f01306e0ee85e1079d305e2428c1695e31764578465b80b6015c32d4c179022) (q (ReplayFast.packedGroup 6 0x29645668a7914fe1bd210acb4d0f361e643f488ff10ca1f3427986d310e61a2a0c2c04916721fa439f86da82132d1429b8b410bd205fc27284d3021208ca024c049090e12245a0836101da012424c8b41169a116438c8685044e01540c2845b0a3a22320c2c0ed169a0acc0248489090e1f6424c8b41030a116438c868500aa2fdc36085570dce09d447c86a715a22c2c1dc858f15ca2bbc39f8a67097200ec11e809303fa05bc39682150d750d866258b44842b26ac01e418581da012424c8b4109122d342fa87190d0a089c10a404981162d046298049168a154c625404981da0acc5a08c53169a022c2ab80490e7e1eac1b08aef15ca154c22c8719030a1f64625821b14ce089c02a86c1111a15042c782b7102a116c3d183b90076098447c86a70aa205bc35d87750ed61dcc309857308190d8607682b31682314c5a6808b0aa61c6410d822713ba08542fa404981da0acc5a08c53169a022c2ab8361071a17cc60a855308b21c640c287d90436089c02a80490b26116c28e83328b27022c2a98b4118a6086c02a84590dce09d43e985fd004200ea1c6c0ed1682314c5a6808b071a154c38c821b044e085228ec2b70ebd0e3607682b3169a27742fa4361856603b45a081df0dce2d341b08c150116154c2df822700aa0e3428e82b301da2d343538c150ff6105418585370e7e314439689270dbe1a8a28ecb0b0dce09d42ab808b030a1bac22c80ed169a0ccc01d82b70126147440a82208a3b1ce401586bf02de062a1c6c0ed11f22d321b0c0ed0566077c5a689dd0be90ace5a5847b0d322d020e1c16d0386130a0cdcf751342128c0cd424b8cae174a10ac45b00022d0440a82b708b21c64307888c8337024c0c541858aa61c645fb40ed86c210b459c80ed0f0606141b080ed16821e1c0ef860d15c106164c587f90c962a0c43f88e881db03b459d8057085a2ce43f4836103be12142ab85b7030a262c0cd8b450a6e1cfc125855703362d1439f842d167206144c580ed1676015c3f4836103be06742798b4104ea08544bc8469118a1f8c1a38bc8849714bc303860109e609d43758b41052e25d44bc8a43148e11a4462833306860d1412582b70a3a21d437683571776157214bc8fd11f2306a10ac48511f2303a0cdc42d167206144c587e906c2195c0c1819b11fa2eaa0cdc5b7090a16ac60d8b40830b10b459c87e906c212142ab860d0e7e0614242860d01da2cec230873f0b6e015c2168b390fd20d840ef808b033a066c1c686450b42229c5a081210bb60004159845b0c96168c4a3829714ce174c35b859302de0634513821502450a5e5a28537052e2ce43f48449086e1b1404d859f09e90a5e2ce82970b2621820c2c52f082a14dc5a28657133a2c741e58183031230f4436883102d206122cfc357049629f2076c42d16721fa41b081df0aae03b44c5859f168a1cfc2798bfb17fe09d45e48c2906820ae447e88bc8b3f10b459c80ed13161fa41b08657030616ac2cf8c288b571e6442540ed885a2ce43f48361090a155c306873f01da121430685b706c2077c0ce819b0c8a17845a040ed8a5e105429b8b450cae26741e5818301da06244188c3c885b10b44888b408b0705ac231434f86b20d3a216c5ab06c2077c242808b0aae10b447e83810fb61f943c18785168217445a2844f0a6e1cfc326852f134a0d0c1a383410c0e18042c188c309e600fc13a869506d11f6e21685ab06c2077c242808b0aae16dc5a0871f0b3e2d1429b864d173614ba34ac179048517464c3855912e9167e1c088fd17550d461a8893e885b0d840ef8485011610b43f287830f0a167c5a087db0c1a18042e885591522089c46b45d1968a113c29b873f0c9a30bc2798343068e0d0413a85e1048605cc1ab80a9171208c2216c5ab06c2077c242808b0aae16dc21685b706c212144c3887d168222ac60d442d968a1a5429b842d04b61cfc326852f068218343038b41109e17445fe83ce8b3f2d0430385db0b3d1a562db81df0d2a2d022d5c19b033a0da42d548d79682261c242887d181e22ae55e88da8b5721f429585b706c2077c24285ab0b4121f64dd8b4086c30d8459c87e90e7e1b6a05dc0bb09891f8e3f188c4838702fc05981c2904b07745a0436186c21f9458c4361904a2d04242808b0b6e306443e8987115623f41b048ab9682261c60d88f906c121f634a873f097120962428825184616ae242855711f216aa412c9bb168120162a087e381d20cca3dfc7e90db51c4615b83328dd709d461546b594f229622d5c6b5183216dc242819d033616ac5a046b58a5e283c47146958e3e2d1429b864d068e0d04037459382e6164a347c9cd1695183e02a821a8b87077c46445bd88b61a922a9c37f0fa107d61a081f48a67144c3b4451d96822cec13581dd0fae02942e8812302722d5a275c6951279129e0ef86da889f14cc1a2864c885b180422743ef88d2118413e424b86820d1c12543bd8b76026422383630751063e6da818f104a14721c9c27b18221fa43f28cd31b3e2a741898b550cee39cc55a88470c5a2c545c98edd1d8a3bcc4e0439182e6088a1b0c60d10de25d21a8c4df06a2284a185c7eb13350b2e3f2871b0d7109461368af084970944125426580ae19b20fac2b9067905a60b48b4483af09ac347418b84be22aa09dc1e110f903b659c87e90316) (ReplayFast.packedGroup 6 0x22d4178424d847609320dec0a70379093611e824d06ba0d94111462991f226a2311c74116920eec22783a70c462362309cc07119603f40758a0c8c1f0f9415c8836876f24141db45e9815e30e22ccc689168902b60568598853702b414d45db8b2e16642e8c0ad053516be1cf831b01362eda2d0c1730485167e03e859c8b3322d410d4593935612f22c7cb4708ce27f22b9c275009e088c2ae456b9ebe3d547b4862b1f022ef22a8cb47007a2cfa28ec2a51545022e0458b4c852f23e414b8b4c83af2cfc2ab805703ad13c65a38565053a0ccc269cbaf066912466098a4e88f70f2456e444f969223541d043a99692020c46a83a8887b21bc44d440d96721a7c4c583ae8753020c03d83a08727097c0ef86da861f1f2c110430b85560ea216bcb3b04361a4c029889e85870c343ab8d711742202a159cb4b0586124450a41fb8e9607ea145cb4d11f21a9213cca63149d09a645c8a68800f001c77242339b6a18a2116c74f1ee906ae59d80ab0ad506a60d581a8842b1a1462741f7968e0cd45d9833a83e310f442041e9962a1db416b41d59af635f459f882b188906be5a081730cf906b605080b70379066e1b9836b12e906665a689050bcd049659c8b3b11c2119c59d8057024a2d020c7cb4d15ea28920c2c9c707ca232a0a5c89d168904ee02784ae8257367c5a08db509f20c3a084ccd316722cec67488350c4903b66cf8b411b6a13e45b2403d807a0bac5a282ff110621245a68485007a0bf418182eb168a0bfc4418849169a204447e85290275022e2ef83ce807b03b45a6803d0fca2c9a024c49d0576138201ec0ed169a012401e8b390e7e1efc350879b163d00f65a0803d1676229c02b8c04807b1cfc02480ed169a23e42ab8109093211ec0c2819901160614084849901da11ec5a58b41090e01245a688f90aae21244c38689110e221446d812b08d226ac4dc81f517f60c2c35384b90f461ef458584df159a13940ed85bf17ee0154257803b007a024c0d781fc811739ac0c2867302121264076847b16962d0427c8d9f0eb236d43ae8f5f178a121c0248b4d11f23bec7d9808b0aae19342278347068206b40ef81db0b7e377c3df86db0e421e7435387a30bea2c2c5fb805505ee00fc4848b1119a61fac0cd880301463d2c5668af519ce197c75d830d029627dc76889790eae3a044d5828d1aae1d942cc8dab17e6063c289886905ea1da43fb877d0f160e4a0cccb3911d6262c4bc8b4117f62d3447c8b390ffa07d426f89b91356310c3f487ab0f7e30ec0ef86d709ca1ecc2d18bbb0302192c354845b15a22b340ca819916b207c438241af82de1aea0c2c0ed00922d3447c8bab168904260768b4d009204245ff8b3882572ce44bc87e911da236c36b8c468213022c0d78b450a6e113c32681ad03be3a040d78b450ce6022c29b864d068e0d041298d9f0eb2155c0768049030a36d43ae8e6b1bbe2c443b281d5035e2d143398e811cd6155c0768049030a14dc2338ce704f61d5c146808b169a23e423489791aae30446d68869168236d454e82f50fee3a347518ddf16aa39cc5d68bc10f5619341a3834104a6367c3ac875d0ec21d943b3898913021d043fe8cd304fa137c1a48efb1f6631043bc879f0212277451f8a43105e3b443d18f4b099a2bbc57284bd1ad22c2c4918edd0b3228bc2ce8ebb0ef61cec7bb8269126602a43be896b025618a442a88df0f1a10320eacb4d0f562d0426f81f711f23bec3ce86a70db61c843df8f4b099a15446698d5702de05b4186828f0446052c4fb8c11051a02a46d68869153a2e8c5aa87f71ce6211c5d6876717821db43be8bad1aae200c0768b4d11f21a9c5668ad10f3a3d2c5a087a31ebe36d429b86731df63ecc04585e713ba3b443de8edd045a1cec0c0896b11be3db43c8821513561b945ac8ce714f228bc0f48f77056e07541c942159df6155c4bc827d0c7e260432f8923147e28bc2c78ebb0d763ddc09584d2835b0d1c1a18341035a2d020eaca531d7506b60d681d483ef2d040bf8a310bda127405487c710aa077c3d141af809203b45a688f91755061634c8b4082132d3447c8779148e17d2024c0491676015c04581090aa62d045968c530d25042624381ae80931cfc22c81f703be2d040248185168a2ce42ab8c43021217cc2724109856603b4084849903ee012459c8b4d042a1aa45668ad10f361e643f487170f56200c4d2898b184e26ac5ac88090d69085607688f9169907de024873f16721fa436d418581da0614159804916721fa432b85a3169a267413c88f90465061639f804916721fa436d410980922ce42ab8b4108b206140ef8215168a1cfc62181090be61392084c08b0566012459c87e9042a2d1429b80ed0aae2d3439f84f3030a077c62187ab0f361e6447c85af099a04245a08b4510062ce45a6873f188611644ee8a970d522b342a8816f03ea2fec26f87b3030226944c5897f135620245ac81f7051513963e981f51805134e5fd8bad111227ca206cb4517f62ec444486790e5e0cc449a8f550c5613fc7b7882d15c508560768b4d030a0acc0248b390fd2195c4ce85a304f203b4159818500922ce43f486570b460854119438d8ab2292213ccaa1182a1e6c3cc87e90e7e299c13c886d14b229e42784361968205fc31b4233969a1e6c3cc873f13ba299c54b886d0d52))) (q (q (ReplayFast.packedGroup 6 0x2ea425840c39686026c04c83cc815b2d0c3068025167612e459e80ad16721fa409380ad16722d1c00a802516762cfc2ab8b3d168600f43068b41097216542bd85850b2e180430382eb089e030c3c3820117f60492061cb4716862cfc01e844f0fd2155c5a087b50f6e030c0998741018904ce4bc846913662dbc0b98afc824f2d144c8868911da236c36b86e6824b08ec1dd40c58aba156a061cb4705d62cfc2ab8bfa815b2cf45a1873f1686165c2bd8b3d002a09545a3802516762cfc01e860d168212e42ca85850c02181c36d871717de09d423180c50aba08f4056855d168e155c22382eb17f6156a056cb450d12236c46e860f0bfa15cc14240a19686165c2bd8b3d04aa2d1c59f85570c1a2d0425c85950b0a18043038c310d1211a430780a1167e1e1c46d8463119e137c3dd813a81431ed40258b6f02e606fc05e87b280972cfc5a38b3d0b2a161430086070036013c46084770bd20f8a012c0a1167202640128b3d16861e1c2cb857b002a028459c82550e7e1b6a01fc03d168d00965a185970af62cf400a80a1167209540128b3f0b2a18043038bcb08c603142a880ad054600fc5fb8723168100fe5e586070c0215ec2ca8b390b2e118c0628b3d0c1a2d0c2a880ad055212e459f88a7007e1d044668364807f2f2c30386010af6165459c859708c6031459e8b430aa202b41518b3f114e0e8c2f78545007e22d402589b500c20ee2056c4c5098e0e7c298811308822d5a022c50d0c562fda01fcaf3098e132c154850d0a0a088c05e81bc804b2cfc2c285970fae2cfc2c28597015a22d45a18b3d004a1ce439e803f168a2cfc0508b39097216542bd860d008a030c09288a70d1211a42d98b40824b1a2437286e68187015c5a3405988d21a22022cb390f36116c2ac8b41000216ac4f78058804b00fc5a28b3d14e22cfc0508b39002a12e42ca857b0b0a165c5a1860d0c02181c5e586b90d6e193c36d87870f361e6422d84630ab22d040008a930fae1c7c391826b008a238410a80c3024a083c4de85e50049030e3e082b71052050c59f854f076e2d1c1ea80c2824b1f0415b80011672049c5a58407026604945a341278f820adc414800102860edc5a385a700ae119c093891503ed041e0e881b881872cfc5a3869d085a155c02b86130c3a06e2022c8b5097216542bd80c712fa261c1cf82a300b1009659c8223072e0114012812d018e041a01fc0a1167216142cb8099007e2cfc056cb41016224fa01fc59701422ce414d85950c02181c5e588b505e22d0411c823b047e093401f8011053e1b441de80eb09be14dc554403f85e22ce422388e10436258401f8135072e162c152832480b32ce411d805881432d0c59e87e9018612e430680a10b0a165c5a18275167a1a843f487cf12621e6c3358b450c322d1c23380ad167d030e39f84f2815b2d1c2ae83571189028659e8b430e7e1efa03bc23b046d016639183a3073e086c07b8223004a26d2018c0590062048a00bcb430d421efc3cd866a802b01dc00b801509722cf42ca857b168618343008607167e06bc06188a703de2ce43f480ad0122025c1ae8bf7116a086c02881f3167e1eec1cc8395038223942d782910142188a0f9c1f30e820aac4db40ad967e229c2ca857b0c02181c22787bb015a01440ce8473168d02b62ca857b089e2cfc45385850b2e180430380ad05ee012c0b683ba85ef2cfc3dd81c101420eec5a0893f04720a1205bc0a1016e07020f9cc0d12f107be17b85da835f2d14061c015002e01dc59f84b90b2a15ec2c285970c02181c5a081af016209ac49f81f301862cfc025801d168202c449f823904d62d1c1428467119e199c1a840c397920eec1d080e7118e0f8203bcb3d0c1a2cec5a08017002a12e42ca85850b2e18043038b4700ee30c434484690c1e2cfc2ab80c3168e155c25c8b3b168618346188b3d168216142ca868908d215ec2cb879b0f32236c49287410f2a0e8c45a852903de02bc1d9897b043507be5a38b41127e2de40f786b481871b9c13a855d1792013c1a885270bd20f8c2574077968e2d0400a8b4505d62cfc2ab80770122025c5fb88b50436015425780b706ae23c203bcb47167a185c59f855716861fa45a282eb0c1a005c25c85950af616142cb844f0d4e16542bd8017089e2cfc5a1860d1682005425c85850b2e180430381ef127e01dc45a8699168e2cfc2ab8741087e25e423480af04362fdc1f383b300aa030c2a14699873e03dc34c46a78d4e2d1c5a0846917f60f9427284df0f6a1e1c10146a792f21d041cf86a7128a03dc34c455b889e0e7c07b855b04450d4659f8b47009e155c5a088c111e22fdc1aa80af06a11ad6031804f09e91a9e5a1873f17dd1a6659e86990e7e310a34ccb470aae0bac2ae8bfb0445185e59c8b45002e165404c857b088e0aac1cf455b803201dc2ad4017967a2d0c59f803d168d00561518bcb002a005c5a380110c2d1a564d58b588cbf005c00880150c2e2d1a322c099073e1d0422388db168918ae15184c489732cfc5a3855716862cf455e890d121e1f343df8b3911f22d2404c89050b2a15ec2c285970c02181c3908bef09722d0413a8899179e08f411c89ad0c5601e42b9828507b202bc1078bf705590a1659f8b470aae1eec142847306aa149c478462b91f22d24154818486cb137c5a0435d8122) (ReplayFast.packedGroup 6 0x16dc2d4420b96861cfc60e4207816a0d820f4c1e1102d04ae15087d081db2d04440887f0b9603b42f98aa102562d044b8888110fe02145a3886f168a108c5a186e71632081c59f873f183a09d412f87d9048e07640b5817917322692095c0e3167103b62e58b4112e2220443f8085084610ac5a1845b03421aaa071cb430e7e116c62440dd983a2d0a042cb4710de2d143398e811cd621fc440842312e210ac20e8411110612641058b431bbe1cfc22d8c1d0dce2c643df8d9f168236d413a8b3f1ad21f843f58b3919a613e43ac80d101aa034c186875d1676339c3ab8bf31622200c1468dad10d22a743b28ba316aa1fdc7398847175a1d9c5e0808501a6035434240859f0e02145a084f91b6a367c24c867314c629743a98f4b1afa355c240894f05162d2c7d986ab15ea1bf476882d90bee19e40958edd0ed23bcc226408594aa159407180850b3615f41c8408588b612641ae879f0b962c041cf818b01ba0212071c565168e2d143398e811cd636d46cf8759168213e43ae8b110eca1d9c3f587e104be12647a58481129e0a2c5a58f5f1f661aac53c8af5142217cc37e8f7715f617dc27280ed0b7e2e5c5d880e31d8e07a419e8a2b1d760d5c0b688010fca171c0fe4085810a1f62105cb4d168207742158ae082e3159452a409d967e05c40ef809d1686108c437873f168a2d1c3df8b41167207643ec8207857e0bba0b8c1711686220c437888110fe1cfc58c8c1d0f7e2ce45a0825f168e2d1404d841d0822081c11e823b06ae0d4c3e480410572088a0b8c09d1686108c215888110fe116c2568b40813b082c04e8b4302e21e0c4d2420b968602743f28b18813b12645a1809b084625c420e84111106027410581df10de220443f873f16322d145a387bf16822ce40ee87d906ba1aac06e80e30b9617cc42e835303160d0423f816d1696088c2f38a2a841702741b28b430136108c215841d110621bc440887f0e7e2d145a38b410952082c1cc8b430e7e2d045a3886f168a126420e841111060ea45b989f9095605b414885e116d90ea6254888110fe2d0c39f886f168a108c215841d11060e421cccb4d08b62c643df825f1672226410187d9047a038c1cac35706a5082e5a182750f4613cc22d825f041616921c8cb41168e124c0fa8bfb1792116c3d1436589322d0c21189710856220443f83650b962f1c1ae4365968621fc440809b03fe097c58c8b4108b6124a1aec5bd1699027624c8247013a02145a1809b12e2269439f81710db6097c58581fe837f06fc0e08a6a86a72d1c19d8b7306790d463fa86b2864b2d0c3e68c1c85af118416b42f79ef63ecc57142d18c62088443687ca853f0e2c1a982d085372cf43f489570d6d0a2e5a482ab0f410a1614f839e84ab2d1c17f855713d9093659d846100ae227a11bc5c70c55080604b8200846b2f5c358420f91de252a0fbcb430fce2a0c36d40c381862d2a0f9c4af037e013c1c841ef8f7612ba0e0c1bf00660ab20dec4f317d213ba0d7c49114a1059604b83e90745050e5a3855f00ae134c501413b88d21164344413593a62c12099c2351681049e569828a824b023c39140db968a14dc55540c585821b1a061c2bb0f8902de39f856e815b3b7c3bd877d0f161e4c18486270e963dfc7b688df12d60fac77940a1968e11a42bf8b73067501661358b4080971cfc59e4049816e07f405e80a7038101165a585df11a5005e41488b2802b2cf45a18b47002a2d2401e8b3e802b2d0c00b8b3b167a15ec2cb8049002a01245a38045167a2d0c3068017167612e42ca857b0b0a165c3008607167e00f402c82750b2e183400b8b3b0b0a2cfc2ae8b47168212e42ca88830a4e0bac4b989bd168a11a40258b6e802b1b9c3c38015015a05bc5a280c313221e542798b390b9a028202cc275167e15745a3855700b211a43448b4517f6188a02ccb47167e155c13a805909ca183c2cc4049968e011459e860d002e2cec25c85950b0a165c300860712f2199c234860f018a2d0c30684b911b60122062c6e700b309d45a38b3f0aae15cc5e48a9f06a101260568b44808b16142cb8b3f168208f4054893e807f0abc1d0403b969601241114017802e2cfa012c223054e0f1a00bcb3d1686005c5a4803e802f005c5a280ac802f12e459e860d002e08a401280170b2e1742012cb390d4219aa00bc8b5167a2d0c01f8025167a01145a185970af605bc38d80c30972165430680590076149c5ca85cd002e1b6c59c864501b6163a02ccbf7007712e42c285970c1a2d043eb8b4704d61a7402b8059007501160568b45002a05bc25c857b0b0a165c3068bcb008a2d1c34e805716821f5c1358059007502b62cb801502de2cf45a1857b0bc61c6c061801502de2cfc59e857b0bc61c6c2ca859716862d1c01e80ad012e0ea448e85ef0be2032a056c01502de2cfc5e58b3d168e165c5a081650af6178c38d8595015a2cfc5a38055167a06742cb85851686031439f84f2815b02b404887b9053e11ea056cb3f168e2cf45a1803d168216542bd85970c02181c2278201049a02b402781248187097c40081fe815b2d1c2ab82eb11e1005659e8597179600545a08b47167e059405680c3168a0244093829f0cbd049e10d8bf700aa2d0c2cb8585167a02b440080c3168a025c5a180c50e7e13ca062cb4705d62cfc13a855d0076)) (q (ReplayFast.packedGroup 6 0x5fc2f143df91de246a073c0e701ee0f7a342cd71174113ae59c898b09d519ae44089508c872d1c01080230c85199e47e838112e917ce011801d0be50946304825089772d2447784ba8cbf2d2c3828c130e1919665a5855f104d05a65a2886f167a2d14533816887b726542e4424b9b82375a0d9ca67049505a659c8b451322195c58e8169036501ce039808307b502fe30880be81db0dac076464588b207d2321c459072918ae6cf84f90cb1188e4c5861d8d3e1b3a30cc44716921d0447c8978891302a4244461784fa262c440828712f10dce1b9836f13522d22212ca630849184e22c833e8be70eec1528b828bdf11945ab44b58aca155c25a41c1977617843574175968205fc0e08875184201cc0ba45458a8a2d322f4c9f90a81178e2f18b3e8bcb1fa439f87dc8bc7157c15645098932142457b4567968e0d5c2af8ac50acd176e2b2833c8bb3297c3f78995159e1aca2e8cb471d020a043b2418f969a1e640c745cf969a1e6c0cc45c992ee30244ba4559932215621c8c391169901b62b289c880d72d245a282ab178e2b0c036806b073d170e7ba84ed0946244a1cacb4705d20e522dec565137e2d120dfc1bf0f6516ae39f8c468aa72d241dd844e84e7299c1394039807222c22a5c933103e2d7c0ea4207901212d206dcb4505561af406d82068537282414d432180c20c8205cc173017107ce3dd81f28a5f14dc2ab852e89571af4224831e84af12ac12b431f863e2acc32686e8890f0a8c2a9442d87022b6a1a6c7fd08f50b765a689dd05b9061e566818685e32d040bf834c85671edc5a141ed8aca23c20f5c16f0c7106765a1873f0a95049e5a081791519038e5a1873f0845035606a8b49167a2cfc5a1803d168d035659f8b4301aa2cf401e8b4681ab2cf45a280d50556077c09384871122038c0ce41279686077c59e8b45055614dc0ec81db05e216fc4848b390e7e1072071cb43088e2ce439f841c81ab07740ef89d3024e2d2459e80e303da07641b38b4503b6086c21981df0002274c59f81dd0566063c0f580d5168a077459f81db03b207b410d82b303be07ac000890f0b86169c59c40d58d4a17243de80d501362c0459c88c90d4602d43218b4683db038c0ef81ed167e01545a341ed968a2cfc5a187af16722cf439f841c81c707b42d58b4703b62cfc0f685570b7e01545a281df03ba274c0ec82f101c62434352887f12e60c1c21640e383be07ac1138b450b4e2ce40718b3c8b572d2c5a381db03b2077c19782750dce2cf2216ca070e1d07b659f81dd03be0acc0f58b49135a2d1a0f5c8f90f3906760f581ed1115014659f819d00a210b22acc55912ed16a606889728b4f270c5a44187830e12ec4ae822487c30dbc1dd83e08b37253c10d83690b330a8456e43b58bba0ed2293c1190ab2149a2cbc8af168d09ce437858a81672d1c59f8273016516565a1873f0b1621fc44080dc8b1f0774231458b8e7e06ba2c2c58b0c66161444081ae8b17277c43f8a568b0b18cc2a38a5488df2eac7408e6b151d02fe40f883f03a902ce59f856300ae11bc2a08357017e02cc0dc439193a60e420bac1bf02ea088a1c8cad507210a6614c8b4c8afb2d0405881328af70e04383457399fa063467d456f968e119c1628a028ad72d342da847d011515a65a585df08fa24622b3c84d0445156e20a8537035d154601e8b3c80e301c449f454f970208aa2a2caf505ba2fac355454383221c4a298c93507d63bba293c73d0f95143605489d88a0b1c0411644e5967a1f3435b44c5904a2f22261c299016d12e62f68a8a896300f459e44ad84be1c5a11acb45046a1b2a255cab3073512a601c8b4c8923173c2ec42018b8e08020f4c2c503d1122600f8019138e23e458183d882a705540a988350df22cea240c4f9168106b661681ad098511fe1468d57051d11ee2728b46878b1a4459c41f383e62cfa187c559061d063637b818c865f0f1459f432d865e0cb223bc8ef10a5095e12b8b3885af0b5c59d42c38ad20b0a0c2c8f9030905a60b48b3c88e731245a1444d94662d3221fc7e9168505960b28b48885b30cc59f4017939e005a0fac1f5168d108e5f78b42883b1efc5a1441198362d32203cc3b16850f8e5f68b4287ab2fec5a343cd8db22d221decb0716990ede3a4856a875323cc45d43998aca159a1c8cb4d0d5e302c35241bd837a2d0a1b2cac7169904961be812486c31224629430788d21c42182c8b716990bce47a86ac85df025c22742dd93462d32148c01d00320752142c023003e07520f4c5ed07ad068613a822a825704ac5a282e9168d04ae0d0842715c22d0c441812b03d2277405b8b3c801326e453f8008840f10540d741e9967e2d2c0bf85ed05c22d1a0d0c1a106022d1a0d0c5bf05f62d1a095cb43060e0c142df8307060a2cfc0958013042904ae1798b45083e10a43cb8719015e1b0c04d83cd167903b61dd83dc806b0cf401a833281ab0a145a440c5939a268a04ecbbb0bbe1a3c5644085810a108c2158b4105222d044b8809d110221fc5a3886f168a108c44180ed053227745228b4b018a2d0c07182dd08b62ce413a86a3167e03542df820681db2d044b88085084610ac07681a101da2d040428b4710de2d1443f8881084625c421585f3025607a4440887f01c507a659c80d5168607a41ae41a18d5216dc0d04291969a) (ReplayFast.packedGroup 6 0xde16681110cba02242338ab3006e2d8459c818d096e168a044c7751689019e1c08059169604b407881df169a27743e98b4107060dfc02b846717ee2cf40d280890fa6277416783bf06660cec2b281b100ce26fc368857c859f19f43eb81b1066d0226088808916fe1ecc1df823d06660e542de41a591060ba43b1412d84d62d02078c059169606941c08b4d13ba0e141c1805708ce03c45a1857b0bce2d045dd80b116fe153c096881302e606c459e873f0db61fa459c839705720cfc1eb40f180b22d2c07881a587022d344ee837f0d2615ec5dd8b7e81e30e045a68059169627741b58b490706015c2338b430af62d045dd80b1059e2dfc0968813059a197418686f7131603c455981a516790c3659c8037167a2d14437803d016d0166186805910b22d0421dc0b10a9d0c3602b83830ad90b460ef827509dd07c61868b131ad219820b3c73f1679059602087c8807f20a45a4836b102a1484295851b176a18143058167007e205430586050a3614ac290882902ce09d45a4836b168e026421a8b4103e611d201fc16503e210cc5a08b4316721fa432b827516922d1c39f81f30db610ec350879b0136171c01f8bf482cb2ce45a3845904ea230459f8b4906d606740ef87d30b8e1f540b2822283e707cc59f416796822d245a1882b167210d404c8b3f06d62d1c39f87190f76016c02780550e421e643cd82d100021ee410d81670b8e20ba3ddc82b16722d2421a8099167e0dac25787bb08e920be1dd83a290572d0c39f8406905320545a18b47007a2cfa40ac8150e7e2d0a413c93507c919965e18a6f0cca1fbe27c87ee904b355c13d43e589fe2d3a076c459003a0ae407641f387d20f940f948179aae166a40ac9dd0f99202e59d826b114519165a382e90c8920062b2855714a906ee3f481ba84cb099432d47f9969a177428b42cb85962cf23fbc61910d11fd641c89870d951fbe6d98b708cf72d1432b89910cf5132e1538b82898f132c5d284c68fc72abc05d8894878f26843c687930612189c3a58f7f1eda3d7c23e83c68fbb2d046da84f91b7a2f9a170c2e116951d6647c8b4d0b6e0a5a13dc27b162635a45ea46c78eb21b1a3e8c5f30c321d6c43487d085e30bc45a547db9d4a2c523decea517811d9e75287668eaf3a8c5e0468f90f61a3a360c87b1d1d19de3fb868e8ceb1fdc74742f59baa0bd2332cdd516a911fe23f8daa801711fc005428d851a36aa30cc28d1b5917ce146800a86270c4c33a459b862619da2ccc3131b510c3618686648b030c343ab427b84f61992177c2ef169105d60ba8b3e8adb2e445a382c902f6204a16dc3c90b350b0e16182da8ab315b455f40c5818a2d32293c01f0d8109462b182508913241424444e5973a2d12211c2e70b310fe621c861886e70e041b943cf95022d3208dc11b0a4d0e362c08b4286f3035c1bc438988462d0a0f3cb4d0bc2079c1c483ce86a3139459c430f857217ca15aca65132a0d4209fc9b3120e25fa08cc11919a60c345f98ddf0232334c1868757051a04fa0cfc9071861005e4358903002d04663ed8b4d0eba39ac08c8ddf08fe04fe3de82b482330fe459e87e717e609ec673838d023206743ee87830f9e1b8c372855912e20c3c0cf813f016d1f7639f84f2871b2fcc13d8ce7033a1e143f387dd0f061b941c647dd8e7e13ca1fccce904f62fca09fc60d07f1046608c813f04151f6e5a18423167900e643780388f972d1c17482c88d8f1d6c36342b5856a1f2c5d147d197460ad2363c6c705691f36533886f149d1f2e6d688688f8309ec3ab42a59692111c152888a8ebb377c588847f0eb9092e5a08db509f2092a170c17f05c11efe153864c8ebb36d45a0800b09f21d723dec00b1b5a1d6a3dbc799163d1ebe2e585b706c91ea617482ff04e62d123cfc03d16791e7622c842f08f615240d88a1a8f2f26442e445818fca2c9a1bcc3790b0119fe59d84610cfd1e560ee871e8d131a245a3452f85d62fdc2974791968a2d2415583770b3d1dd643680b68ee71234456476b91060f243b1c0b7168919fe59d805703550cae52e867e85bf0cac16f8f7c8aab2d14358867b055e229217cc55505f10e9601183a48ebf2cec02b8b2c8ea709d4373437b91f20dea211c73f08451ade76882888087010c35b450d847a0fa4286456d802a15b23a7c2bf0d251d264968739938e2d32394cb4d0b6e11f40ee808a8e472c5c74087288e230d041a384c48e1b07745a046bb84da1aea145cb49088e0a2a160cb4b05821f12383cb430dfb00f459f4589969a16dc5ef45878132161a272c8330b11047659e811d023229c432784e48df329e452d8a58848309045a046eb9dca256c7734577969a23cc4cb43e19d022d1c347876516621fda1d2c01d05720f82041c07d010615dc1184083810601ec1d242c9968e116416446df835e2d2a36cc28712fd0956145885b168a0abc45440e9968e095417f846100ae03a427a46d196c22d1228ec01d0a391b1e4348ba28b4b2d1c22c847a879f16945e583ce8d87220c09588ea8d830064010807885df0eec1778222817302e45a046af8bc21aba35dc56315e11ad65a080a900e608c2357c36f16dd1ab617583d4867f245419f46a790a22a62351cb3d0c96218234cc73f16791a465a4837d0f511a3e3b18e811d191a2602b85570665198618686608bc7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c3e8867717c23b4476e877b0e760c447c38fb50f9e1e143c187e7080a121c21982ab0d321b4c06880f90f0a1e0c4d240f98a12255c31140d1968a0aac2da8ed1168e19cc3ab8edd0e760ba47a586b70696237c4d2850913d60f1a05ec67d0f0e2d3403587830f0a26944f48efb1ad21b3c6ab8bd5167a3d2c3e088251bbe1f443fb8ba31cd619dc5a28ed11f0e3ed46da8b41168e3a043398a8f17c202f433e87830f0a26945a0869f0c2e23a44c586e1122206ea05ecb4907d61da43be8b45168e19cc7af8b4b1da23af41458bd31b7a3b7425b867880d719f43c38b4d16821f3c3c2878303be09d43f3805b00d6177c05e847d10da2d040bf8b3d0cae299c2b085d3035e06e40e882f0817b016c13a867d03be1e1c5a0806b169a21d42ef817f179a03445a2847d025216b42d88b470abe0ba40dc80bd0192159c1ab845f08a20ce42738b57133e0aec2ba822281a319f403587850f061e1c0ef89a50b92262c5a48b41169a24a42b540ad96761a4c33f821a80d702b433e8b4716961e1c5a687cf0f0a1e0c59e806b0932272c2a38c1302b6294420a8a67168a0ba419f847702b2056c068820d07bd01ae59e867d0f0a1e0c3ba867d00d62d243e787850f0603e40ad8159149a082423b80d081f319f40358b490f0a1e0c23b867d150600040568787169a09d402d869881a31f9c068829f0326188a068c98b06d901ae5a28b3d169619f43e7832b015a2d1c0d28787169a1f9c02d8377086601ac4e289551126109413c8a6305a62a0c5598209032e06541658671032209dc14f86d30dc21b740e482ab01a209344ab40d1968a1f240f5835680d72d1459e867d0f9e02b45a381a50f0e2d343c287830fce01ac068822702b60564526861d041211dc5a38b4116760574245848d0dc6253a068c67d0f0a1e0c5418477000219f43c38b4d0b6a2d141558433167a2d1c5a0827500b62cec23080d110fe1872068c95701a216742468693026d01ae5a282ab015a10cc33e8787169a0ddc5a38b3d034a2d2c5a087cf0fce0e7c04d806b0cfa2cf40568787169a0ddc5a28433073e026c5a382ab034a1f9c0af86d3029e0c6c07c825682bf00045a6827500b61a62035ca83044e056c0d7861d099e0cfc03580f9129e057c12b41c984c607243bb424d968e10544fc87f30c76250c57588f116b20d241334137826e0b1a068cb3b08c209344a380d10789057e369867e829f2cf45a584150b2902b633e87830f0a26942e4898b16921e1c5a081df015a126420240ad8a8619f43e78b4b0f061e144d281af167a298c7a58d690d9e355c5ea8b470c8e2d143398e811bbe1f0441287f7174639ac54785c913163af45e98b490fa20f845f08985089210541ed8efb1ebe3e1c3c38fb5169a36d45a087e7149a08240a7822702b2057c3fd8929045a0a2c056415f969216d40ae858d129e0e7c047809b02be19d41cd414f8f9e1e0c3c289a5149a08245a581af167a298c7a58d690d9e355c5ea8b47168a19cc7408ddf0f8220943fb8ba31cd62a3c5e987d107c22f842e48efb1ebe3e1c3c38fb51b6a2d0448b8a830dc21a9c334867108da0ca440682d50716053c0aa876f0a3e2dec05645438fce19f45a087830f0a26942e4898b16921e1c5a687cf0b6a19ba0aec15d0c720a7c0b78542815b02b46de8ec5096e208a374cb930f791b4639f8a6714a104fe4c8886f027d175e53085d7149d19d60c9829e8c8f21bc3cb454b8e7e30d226dc4db007514e64e886468517152c1458cd083d70aac2da807c811f2d24223808f073d057e0af86750dd2026c323416197b214e20aec16102ba1b44389841503d504b6739812c8dc71a4c33f454b96f6152c2cc46d182c205742e9451b96f6146a33ac15f0ce91b3e67486e319cd0b865a585ed05c11b1617f81a4890f122c2434699967611745a081e50d26206a096c6c1025919f659e87e7163104de4c587e7026e027a1b6c15f02ba0db233cc8231de61adc4b588268ceb05741cd43a796920aac2da83a682872d1c1628467028519be5848514893f077424f465d8dc22cea1cfcb49055616d41cf462d85d22d1a270cb4b0bba125c270455d977615742fe461d8a6e105434c8a4e8617171c185460b8fd2192c367460591f22b222decb411b6a13e4393457b8c1a2ca209bc1370c4515b638087350e1208b229ccbd3108a1f6a290c4f90a71146e6de84b789f229ba239ce751d02210c7448ec50f7a3b7c3bd83111de63bd420bc66f1da23b62204c099081101fe1d388cb07422ce404d84490fce1b1200fc021003e006412f87e50fd201bc59c407180fe01c2205c93303a90f5e3a28a4e872f220c234841712e50e0e2af8b3e86ff220c3a0840b12e90dc6739867486db1f9c30e406d96820d5c036884e867f2d145a485b508661e42199ce750c590b5648f888f05a90c361b8836c82672d045918132859f3b4433c42cd94162d143398b4685030a045a34249968a088c1ab816588720592118cbd516e106c605f8b70825b1f6c088ce811d1103c659e80b7168502265a283410f7d01b605485d5049208c2033cb470686115419e40598f3611ca01bcb43167a019c1c0836b169201645a5812d01e2077c5a689dd0fa62d043cc879b06fe015c233803d034a00dc1c0812d169a27743e98b4116fe05e41df806d0f6626fc11e83951689) (q (ReplayFast.packedGroup 6 0x2c3ad87610cee144c3b4877d0f1e09bc14a82711fbd0a2621b82e90f390886353822084db1a743b54107820e2d0a095c26d025501ce0398b4083d707ac5a442778bc62cfa133c4091691093653d8b4281db008c076405980b22d0a10ec2d3168d07de17f8b4283e7127c5a641e78af62d320d9c54f168106c60cf831282c305845a3419f83e216620a5c1b3167904965a6806b11e62d2c03585770dfe2eec08ecb4b0abe136a071c5b506ee11f407181dd0115041e3f2873f0db5030e13a8bcc8183144c3b64051969612541604017802e2cf4531873f00a2272c2c5877f10fe0372028cb471696157c00b8b3d14c61cfc165806b04ee2d042ef817f00a2077c3c18785134a2c1424c8653018606f413a8bcd10ea0304111804f020d014639f87e50db5005e00b827700d5005e00b89bb1681010e13a81bc802f2cf43f2871b00861cfc437811d024a2cf43f280430e3604740358051002e2a0c39f86da824b175c3c28b1880a32cf402187e50e36047439f8b41168e00f45a4806b04ee014459d819f0f061b6a028cb4b00a2075c092814a8087010c39f8b3c82972d2c24b82c10435010e0218b3d10fe22041054043808606c4021814a83632d2c4e582791679052e59e806b04ee2d045cf856514c606bc58284990782177c0ee817f037a0f4c0d04043968a2d1c59e803d16921c6c3f282eb14c61cfc021814a82d322fc34b8324813f2ce44c5809e829f1414381856c826f1cfc0b441118e7a0a4a035c06b071a2cf2035c11116822cf40358b4d0bc2053c5a4803d168d04465a3806b16822cf43f2803d16922d341b785570c02181c2f085b5135a15640f3813717ee077c088419783622ad20bac45708f1053e5a6836f0a6904de3d38558825717ac17c411984ea05d2088c7b500aa07cc156821d07b101ae5a3806b05c22d0205cc87f041501ae1678b47167a2d0403589111b6a377c6b4873f0fca3ed45a68f871da209cc2ca81970db62d14735841514ca29747a580d10f061e14339811910061fec4d280b9168e2d040358b3d01a209d41398595082a0b3c5a681dd0bc204ac0938089164902e677d8111168a2d340ee805b13d225442a388e91692023c20282ab091a02e2088ccd30b02099c3fb8ba30cee04441b78749125e2d2475d846f0dae1b942fb851317a613e467e8ce70ed23b743be8ef3026e25ac6de88df14de09341914111967a09cc5a281191cd6160413387f7174619dc77d8b4712221fec40186731e9629745328415059e36d47c38ed1022209cc5a281191cd616043fb8ba30cee3bec3398f4b169a07747c38ed107d610141558d571d0212642468661151e2f843b4877d05122d342f082d507d626ac307822d03aa053c0fb428984fa023c05c411196923aec2fb827d0a263a044d586d70dca1da4547822d09f233f4673877d026e36f45378e73022109364118b5c8457207c308824c83ef39cc08840b9929e1dac484406b968235a40354073967607945fc406b99a216041338b39059e2d342f08ddf167a1cfc3f28b471f6a3e1c768827307c60bfc5a28e6b16121e143fb87d10ce626945d189e9035e19dc20a8a631e9601ac77d81bb16923af41f582d50ad616d415585130ed23a047af877d151e2f4c76e8ef312d6237c1f283c7126a0a441448823029e355c330406b859e2d3417f8b3d0e7e0f8c3c289a513d21f9458485e1035e298c542841514f6016c13a8273168a2d1c22c82510256180c207807312a207dc169806b0a8e0adc26c856507aa088c0b980b9155a08ac26483b3055e27941d343299356260c4bb406b85d211641698353072a0d1c03541fb9da20ca2088ce891e963ed47688b9302223b74779896b11be1e340fd8f7f1eda1ca47af4073815201cc49f434988d2116413e433988b20ba451443298e76044476e43219da21dc43b48edd07d63aec096411182221ef212bca6104ad0bfe3c1874507c50bc639f8a65035d06ee59c869f131606ec47442d581520fa41ec42d38572190a0a0c381070a0502167c38d16790b360ab8b2e853f2d1c2af87ca8483372c1208dc88517008c010828082af05140a682cc82ab05540ab82cc850b006400d828084ef2d343c3839084cf355c0f842578fea2d12126ca1703a908c61678934841b2d2475e83eb154908260ef8b1883932d1c23484d3107906961428b0c832f298c2ca4195967a355c40f823082cb0a1c396415f886a1f6417f81ca82b72cec22e815a82b32d040ac8b3a82bb1c8c762415b967609ac40d415984d61a620a7cdb50a362d0209bcd570b31049e5a282e9068e059207cc0690641034639f81bc817b016c59e873f0379016e02d8b470cfa1e1c0ef8551169a12145a084051691016e33e8787169a077c02d87df16761b841b986d316821e143c187e70ad602f45a4405b8cfa016c3e78b4b0f061e1443681af14ce2cf205ec9a50c46262c0ac86d880b72d2c02d89cb0cfa1f3c3c28783134a09e459e406b86860d142d0405b80d619f43c38b4d017a2cf43c181df168e016c5a4869f01a219f43c287831349034606886d30dc2262c4bf860b050d03465a08b3b024e2fe202dcf4b1cd619f46ef86cf0f8235a441287f717463a045478b45168e19cc6ab8bd5167a2d046da806b04ea077c3c38b4d017a0e042f084590d6a016c1748b6103aa2dec6de84b71046) (ReplayFast.packedGroup 6 0x2ea0b1c367061504ce5a382e9068e17a44f5412183be0672074cb4b00fa2d0c1398b3c80172d0c59c81331d0233442c08d9f051a092c6ef8ba3168213e46da8b3f19d201f45a589dd168603a44418d69104a369c6de8a6f17b20f1418b83e1167223ac75e8513059a2d1c17682e70b7e2cec2338efb1f0e19cc13580571ebe3d2c59e8d5704e61364735882309e239cc762800b00fa2d2c59d8b43168e2ce4074888308ce0b344ee8b3d09b213c430e827305da2d0417385bf11d62ebc2e382ab167e24141bf81210631002e768832103f60fac15c87d31db21df44b589370ae62b047a981bd00160a442624133969223ac440887f08b6067459e412196762d0413580b105721f4c1e1803105dd03a616682ab07d62cfc5a38b3b00ae0b342338b611682202c66885811b3e0a3412583c51bbe2e8c18b83e116722d0c77d807d169627747c3867304d613e46da8ce91d022cf46ab82730fd21cfc350820904f639ac02c87d31b4e2a3c58f83c7031a15cc6de8be11d7a1874255859b14de2f4c53a8711046d02ee5b087d3044501f659f8b4106c22d1c2ab82cd0a6e0bac59d826b00ae2cf405d8461168603a427a803d068e2d2415585c708660de403e822302da04840e140bb967a2d2c4ee8b47167e155c166853705d62cec5a0826b00ae2ce413785cd0a4a0acc5a1843f0aa2077c5a484670556171c4488a9509ea201405d84cd02de0adc1a383570aba04cc13081810dda197c51d8a3702c509be59e8b47167e0b3459d8b391686119c5a38b3b00ae2d0413585370aae00f45a485c70556070c39f82eb09ea0d5c02c80a5012e0f1c0918915073a113c4e3897480fb2d2416b837500f908de55a88231d8a09ba090cb3b08c209ac02b85250a221e7c090823716910b3659c8b43167a1fa409b40eb81d60cd2137cf4b0eda1df47af8b4b04de0d14166861a87b717c448e812287a707b45bb835284d339ac7a583210efa3b447408e6b151e3d7c5a58f4b1ce6208c04781fb1d8a3dd47bb896b1db228e4281826901850f1e3f4802b13490f1614682ce87170a141c543459e96242c398896b126e2b047a981bd8f1e20b40de426d9ce6203c744896b17262e141364225968a0aac7ba8f77068a140c51b8a39028a2d1411285c104c20d5c25543b78cca208a1d7c5bd07e10ea65668b20874f123c5a643918e6a170c12f865084db1db449b877d04d90ce6042833887172cbc192cd9f0c360a4419242f597ce1fbc17a414f9672147c0a7822d0d3626641d74363959a1812136cf5304d90d167ba84ed0946080611e820086871a0411942799efe09e2192cb7109022ad2189cf5506490a6e29b82ab053509b6192834b04d90bde30f859a85e711c44a642e5804e0d8a038cb4908661084213807085bf1e3c1db427986460bda00bc017168509461ad82e480f73b441f5807a8487274c13c41e7969a24144ee854480f71da403d41bd8596079a0d0c295061105a64d082810f162e4c14181fb0789034626080d082832b047bf874b0eda24dc3be8f5306963da426e400b85be002a092cd5703e104767c3874a820f0f6c5a2408f9cd604b404740e396e2102c40b40d1897e1932038ca6314ce10542cf4017802e01c45a3803d1679030e7a580e280f71df41e34071967a005c035838b136601c413e887f11022a0c0b440719682005c035838b041e2d1417989b311de2cf439f8b47024e0ba408e831307521e240838783134a309c2c58415011201c45a3801700d60e2c1078b4505d22cf408e82f3020e1e0c4d2858b082a022439f83130f120ea40938b4102e604940d0845904a20f4c1a981bd06860d1413a82430c062b82038c223024a01c406887e5018605e40a080a915c224ac215807b0e3a25b416d41258bc20c4a083c1071679047600b806b0716083c5a38127167a2d044778b4b0dfe05fc08e8391020e2cf208ecb4b024a177c08e439183be1e1c5a685df018603420d0c1a101a10e16398890b07090e2e5a389111681023e411808e870b1e2c5ed8b5086272d343c38198802f2cf41c6801684df1db44858311072109b6165838a83cf0e1418440e3862620b43a5827104de0c2200bc01716822d2455f81df0fca2c62047cec505f23b643be82ff03cd005e5a48b4d06de005c5a480e307ca10141398b45088e2d341d381eb011e2d1c13684150b2910165a08b4d0f1201ac4d987e5169615ac497888110fe2a0c58c43e5968224445a3426d968a0aac22385b504da1f8c1edc041068e0c62136cb4505561264246894f04da24220abced902ae2d8a1eccd5704f5079e3c5896b16a1038e5a480e303ce2d02071c0e316922d341bb801704e62d14155808f0c5a0f6c4a783d9067d0f6e48483d9882a1652071cb49169a2d2c0718b40878b0f1418443c7901e0e421e2c80704e109be13783c18f1e0c8c2388f5e873f3d4c189439b8b9a1b6a1c8c78b12d60b2c560838b86123dfc1c2c74b05290c9e777832686db1cdc7be434b89fe1e32192c4ff1edd0c8e46f878c8627237c7b742ff9dbe3bd217ccedd0ee10b4e76e8ef4859f17cc3ad42cb9f661e4a160cfb30ea10a567d9862685073ed43c942719f6a189a005c28308fe0a3c6b886611626369c3318ba3151e2f4c76e8ef312d6237c7b68dbd14de39cc7448b931d8a3b6477789351ea63da47c0862f16d2))) (q (q (ReplayFast.packedGroup 6 0x1c0a7847317620e1203bcefb0c4209a2039cb47012e2cfc5a5800b167a00445a18b390fd200f439f84f304ea01cc4ee8b3700b204f42b283c709b101ce59c8b47007a2d042f08711131601dc3f4873f166e19444ee88eb0c521b0c00488f9110221fc23489ab08b611ec2f285ff0aca27e43fd86d7163e0c7c1038151055e0aac0c3407196822d1c22c821d027a1f4c2f0850b0bfa15945b986830265004659c8b3d1686002c04b8b4905563af40238cd10b02367c1468d5703e221a46d385b7168e19cc5a58e81167e00446ef86c7174635a43b286610a262d046da84f903ba15646de8a6f1f0e09cc0b0873f049a09d4388807116920ba420788790136058a038cefb02b226cc0388f4b1d7a2d1c04b86731d0233442c08d9f051a07c436387650a262d241f588691746369c6da8dbd168213e453781610eda208c762890b062207742ac8f870bc20aac2db801100163d7c77d807312d6119c05880c3074a3d4c0ea83af126d01c60ce873f0b22241435080590ef22694038858a80e7334459c885719ce06c45378e810b020a3436387650a263bec4348ba31e9601cc7358a8f17a61db43be88231d8a242c4b58ac101861e3c7a98283126e0c24398827117621d2c55a8f7f13420a442dc40479672002c0238b47012e33442c08d9f051a355c0f888691b4e2cf42db86731ebe2d2c7408f4b078a2d0c39f87e9166e1c541e78f8704e639ac3b0876501b604345a084f915c2124c77d862112923b446da87dd0a2636f40478ddf14dd036e39f87e9166e16dc5a48515168101de533886f1756047c0d788f70c65011e5a18b3f16722cf45a380970e7e310c3f48b3702822d2c4ee807701b600f45a382e916820e0410e813d0bc21aec26285650a92136404281cb085e10dc1448a13008e24fc057842c80ef002c59f8b47012e2d0c5a5800916722cf439f8b4118861fa459b89dd00ee00f447586290656220c440887f08d226ac22d85e108f617942b284b50ff6081c532815a80ef2d1c04b86731d0205047358d9f19a2355c0f88da70b020a344348b3900162cf45a187dd151e3af45e98b4905563bec1e287610eca2f846da8dbd0e7e2d0427c87e9166e16dc2ac80111f0e377c20e8a6f157a1de46b488231366198403b40db967e2ce439f8c43169210cc17487110672036a0b1c73f01b61f244b48ab30861056e25e836282b336f47358e8100ee03a4411414196962cf40058b4316722d04533886f0b1626444dd80d6827b2d1c1748b41024717842d2410d9672262c377839081d329bc24040bb96862ce459e80bb033903667af8b4b1e9625ac56080c30f1e3d4c1418231061209c43a58f7f1342000c1c540d790de2ce420c843d0d1a1b5c36a868b0b55025e59c8b43167a1fa409b40779e963d7c5a483eb1da2203c75e8ec51db22f6c560876906222d2c0a08a4b09da268416f8145050a0cc419289ae80e726cc21e40379db20a145b140319692171c04b83e906d60e82008cb4906de025c1f483a0801700440058b4d168e2cfc0398b3d167e2cec0058b4d16822d1c008875f1686077406b873f1f0e2ce43f480370ce63a0466885811b3e0a346ab8ddf0d8e1d944348ba30bc209ac058807708ce015c4058f5f16963d2c77d8273126239ac6da8a8f00622f844118e7306423a240fd877d12d605a40618291021a3d4c2de8bb1046100c66cf8ce90061035e01e8abf169100de59e8b3916861fa409b401196822cfc59d8b47006e015c0ad803700162d340088b41177e16dc59d80d701b2253c20840bb967a1cfc59c87e90796267432b8a670312060c05d4011967a03a4091801100162d3459f8037168e2cec02b815881d32cfc01b8b47167603a4230805703562d02091cb3916861fa4005873f094e2342074cb3b001600dc5a1873f16721fa406b80d9094e234205dc86d035d00de59d8b4708ce00da03ecd9f00f900de0058b4d16962d1c59c8b43006e02ec44182eb0b92262c2248b4905561a441e48b3d0ee610542c540bb967a2d1c01b8b3916862cfc0058b4d0c8e1cfc12682750fd2129c05d803d11de24ec5878b41168e2cec02b8b4b16722d843e98a8d10161c444a0818d030207b41e984eb147a161205dc2750e7e002c5a68b4b167e2d241558b41168e2cec02b8b6106de1314405850b07aa27e453a40818ee60f2203ecbc305e900de59c8647168900c613d8da71b7a29bc120400b967e2d2c59c82cd00fa2d0c005803116962d040748b4911e6058c5a18b3d0e7e2ce43f48b4b13ba2bd40748b4911e61ebc5a38b3b0016118459f8b4104d6015c01b889f128e0f6c2d1816b00b21a8432586550d2500de5a382cd167e2d2c59d80570016118457a82e913ba00dc00d8347072a15042b28122806f2d1c1668b3f1676015c005846105d22d0413580ba80632cf45a38b410ebe2cec23080571016087401b826b024200c400c80810afa0f740bc874e80632cec5a0826b0fa61cfc5a3846100ae202c058875f05d2277405d839506ae0cdc018813d057e07b42b1854913f21a4c4df8b7f063a17544af416383be07742f34123856e0f443f640e996722cf4090800b059a10cc5a38b3b08c22cfc5a0826b00ae03a444f80a50402025c06c812302d602040b140e9967e2d1c59d8057059a2d2c4ee8b43001611840748b3d0e7e04cc1748b4104d6) (ReplayFast.packedGroup 6 0x27ac0c3856b099e139404f81d100fe07ac2d7833f044626144b28967093212342458be504c62cfc2b28a7f008602f41498a8310a200a41038b390de21bcc2e086f50a3206d457589430e0a17841224029967602b401481ac83272ce45a18b3d0e7e0f8a05dc20716861cfc4d281af14ba0bc459c81f90fce2d2434f898b11de10341ef89b1134e02ec0c981fa817302e459c41f9968601ac59f41d183a22ce2028c2b100a1074629c8350830f002c59c8433030d04763c5896b158206240dc8271061103e608e839f1ebe0f0423880f8830f0ba44ab405183f2014208ecbb90f1e061c18482950372248408e415d86660572028cf4b00a105e62458387084505460a88a2102f101461cf83c10312014418441a189da074207cc18703720682028c271037204742388f5f103900465a58b470022014432c80f881d31cfc62140b996862cf407480b90e7e275406e40b996862cf407480b91609081e5a38b4105c22cfa048cefb12d607e449b8ed916c6052c75e8091176102c653080b083f72d0c39f824c812f3bec32386211cd62ec475e815d013607ec04b896b056207e2100cb430d4206745c581348393157c0e441fb87d6030209fc3710dd2208474040b1816221bc1eb813e812329845d5886f016202420fccbb90f1e0624184827105e606e20f8c88304f9072602781c883a306e413841cb858608cc73a82bc823f084410c811e83873e04160411d9f0204720decf810c5d06e67bf811c83573d547b4419f9cea1b020c6cf8716d506267c38282830f3e1c16541839f0e1d320bcc76705f105a628982f882c72f843b441598ece1da20a8c7670ed9053e0cf866282972e4c763414184be1b6a09ec2d9168d04de1d48b4c80b301645a14133969a2b2c57386a8800b33446ab86611b6a367c002411f875626144bf40e9967a1fc4074410d8f361eda07cc2c508b212e2074c74312a9038e76883eb101d036e768820c8017002c5a140d9969a2bd44e68ad311e60d9201ac2c50069035e6748b3b05220d0a05dcb490c7602ea061c9d707ad02fe76883eb04fd02ee39586cc81631d1c4398a4e81371cc4298409787d6242a048c3d7050d01e637e8b4680e300645a080210f8e2e3c5924005956a01c40028078811f2ce43f4865080fb02442a940719b3e2d046da84f900e101e66ab8cd11672065417b407181c62ad202cc7990e8a1b6a018c5811b3e0a346ab81f110d2369c59e807d17ce08ac49981b0800f2cfc59c800700b200c459e8b47058a2d0c5a685b70abe1fa439f84a7049a2f7c13a89e906e61c44441857e8063016459f8b47000e157c59c8b3d00620ba45a1873f08b2101c090827515d211ea018cb3d00622ce45a187e9163200ac3cd8b1e80b32d0c59c8b3d0fd204da018c00700622d3423e8b49167a2ce402c85cd16861fa425387f880b3001c59f8b4700f2013c59e8b3916861cfc1268b4104ea09da018c007167e2d1c2af8079009e023c5a48b3d05562ce401882e9086601642e68407168609d43f48b4102fe02c40dc4059967a2d0c04b87e90e7e02c2018ccd10b02367c14680071692023c6ab81f110d2369c59e8b3f168e01e402782851d7a157c2388e811e962ce477d809b0b9a2d0c6ef8059083a0f1c3638ba3168236d43b284f91b7a144c53780bb00e226f47358ed1058a0f541f581c910ce00c455e87788177001c0478b3f02862cea058c1d1029603e204dcb3f168e001c59e8079009e157c59c8b430fd21cfc5a0871702fe09d41564097809e157c450408f80162d0a03dcb4510de299c33d407996722d0c0038b4900f22cf45a38b3f00f61cfc5a08c43047a0484576407b967a127439f8c4302420c3c2fc407980162d0a03bc2c50bba138a018c16104d900465a3855f00aa0c04164400b96722cf43f48136800f001c5a68b4700162d2c59c8b3d002227745a187070e7e1a8402c84070f560cac4018b4d13ba23e44c5803107521a54613403195a20ad2008cb47012e00441748b3d000e2d345a58b3f16722d2415585c71686116401889dd02421cfc62187d30c820d5c02781ed026613d44df407394f2152a008cb3d000e2d3459c801116861a8458f873f00b1004659f8b47012e001c5a68b3900163bec66885811b3e0a346ab81f110d20f146d387dd062e0f846da8dbd168213e459e8f5f16963a047a58b491d7a171c2898b431bbe1fa4537816113ba04840ce873f0f36310c1e3861d137a3b441f587d305f2203c3be896b158201c4411801114963d4c7b481bd04f23e1c7ba8f77044a155c280889107aa01e41dd82ef03f20e740cd40719672264406b40479b3e355c0d880e880233d2c7688b4907d6203c4b58ac1168e19cc74085811b3e0a346ab81f110d20f1473587610eca3af428987690efa369c59e82eb1f0e01ec0de8d691eea3ddc7a98661146e140452580bf076d001e0398b47012e19cc7408cd10b02367c1468d5703e221a46ef8ba31696004459c800b16862cf459f803d017639ac5478b4109f2369c6da8dbd14de208c3ab8e730d8e1d945f080471ad219843f4873f09e61fec4018275166e3e1c3288f5f1e961f4c2f08007168217845a386730eae36d47c38b4b1d023d2c1b783eb00e21db477d86210efa07ec16a80d8800f3aec76280770c0618245df821d027a142c2fe854910020cac1488a650b7a)) (q (ReplayFast.packedGroup 6 0x24e20a8a6701262d12088c9051699031648280c4820b11542f740dd8d521a940ef8bbb00e103064f7888a8053367c01440a3874604044a288628073339c01c402996c600a405e409385d20222041c0170001012602480a30b9a0502025c04b0281016e5a28e6b0ce61d743b24057812604bc08240078002001a00ac09904ba1714101400d839e0032000cb471686009c59e81231672009c06e80010c1a001459e873f03ee03042e48741037607ec13a8b41033a1e140ef86470a1e14ac00a800b05d6081c59f805b0222245c08e8547044211a459d82af0b2e075c02b831b014a227c172808282472d2401e8b3e80032cf40138001169200f459f400196822cfc59c8b3d01ba009c005819d03f607dc1c6878500b62694088820b00021214543837d0a5d04760028907134a009c4d984fd12e5037600281e7040d036e0b08e808197058c42281588183220443f80dc806f038c01b40bf8182242c3be896b0f162b040c481b904e20c2201bc8211da200da00bc017167d02f65b3815d16622d8a05dc49913a60ef204bc96f035d00de04b814d006d02e60578636816323bc12c403b9696177c23e849d0ad200ec02283570aca0f2410d840110bd02b620a808880eb04c403a409f9db23aec5a48efb02d20bfc3be896b00a22b0449b878f1dca3b9c1fd818912c60684184409b9da23aec77d8161104205a401b877d023900de7688ebb1692203c1698037111101d6020834700e9025e75d812d10423aec5a4880f05a6055c241403b923200ea04ac09b005502464c88958811f02541ff8149019501fe5ea8bd10cc101f676883eb16b501ae485841705fd00e617180388087339c6ab8bd5032a00e66738b3b16e2069440b400d838e088a002cb470016009c002846705d62cfc4628b3d16721a242ab81f507aa00345a1803d02422d041358b250fa617ac1df822305de143409c85c500d900ae06d8bb900fd00365a48b3f168601ac0038005011e2d041358aff03be025a002c0ad1df62cfc013808f169a2cf459c8b430fd22cec5a3800b013e2d041b089ad0a6e3a0401e8ebd10ae339c668858107b218646ab814f1bbe2e8c035804702c2038c3e883e117b2010c3398d6909f200145b38b63017e0ac46cf8db50b3600ac2ab82eb07aa03a409087d300fa0034113832f00723d7c04840ad804e2d1c59f855700160bac1ea809f16722d0c59e812101d21f4c1dd803d06d610cc15589b6813f2d0c59e8b47004e2d2401e8b3e812f009c5a3855700160bac1ea808f169a081c59c88f90c2a1ff40fa855c81233af41f58b470ce63a047688e6b10422d8c76c8937177201fc06d8bb1156a0fdc129835705720c3c27b8a77112e019c222824e80fb009c1b085c7001601f410a402985160554014819680fb0c3403e407f83561e3c0e18309052a06f47bd807f06d9023e013808f002a02445a481f3168102460138b43167e2cf401e8b46811f009c242808f16922df45a0408f804e2d1c59f84b1168501fe1798f4a80530a2c1428252804f2d0459f802904d6081c01380071396002c59e8a6300fe009c0038b3d04022ce203fcb4d03ba17843e987d7168e015c1ab8b430b1601fc2124029804e001c0148b4d167a080459c40439da20fac5a3867302c500a66ef8b3b168e023c5a180271b3e33446da8ce71672215c40b8b4109f21604146824b07b21ffc5f383c5062e081c00389cb016239ac33b872506e202447408821008600a400586730dd2077455a80971ebe0dbc2b54043804e2ce4103800713962d0c0058b3d14c61cfc0b887e900862cfa048c0271672001c1008b3c811f002c5a386731682009c0ee8cd10b02367c146824b078a13e46da8ce716722cec42b83d90ffe2f9c18b8029167e081c00389cb1da217841f58b43102e1c943478ddf156a067c0b1808f013e145c59e827314c607ec2c5873f1cd62ec413a888302e204fc199814b07aa038c05f84c505620c3c04884d11ebd027e0138b39000e080459e408f9686009c59c8b3f040e001c4e5800b167a298c39f87e902e2010e021827509e500a60148207168609cc59e40299692009c0038029169a2bfc5a187990f36269409a8b3c80532d0c5a38b3f0052015c5a0826b004e077410380071396002c2f087d30fae0d5c59e8425160a01fe44181ec80a325ac02840299d76002c5a48b43168e19cc7358e81004e367c6da80290ffe2d0427c8cd116722cec42b8ce7102e1c944108b630b020a341258be7151e2f4c1e287610cee05440ee8b3f040e001c4e584b30bc201c403f8efb0c423b4476c82ff12d60ac459e8d570e7e298c58287c3011e35a44008883045618ac1ea8bb111121cbc49b833106960c4c0dc8183061209c447c80e9069901fe5a18b47167e081c01380071396002c59c8b3d0e7e298c400804304ea07ea021cb4705d22d040ee8122805333440924027968200a45a38b39168607e459e80430f061e1403f8b3f0ebe002c0148b47040e2d0c59e8b3903f21cfc02187830f0a26940d78b3f03ce02e405d81bb0b921d0420a82ab049a016c1498a8300021dcc34883c90436009c267407f9366245c59f80bd0cd5010e5a18b39167a1cfc1f1402983f2081c0f38b3916861f9c5a08b3d0e7e2c2413980b900162d1c17481930f0e1e0c3c289a5035e0bc420a8a5d01760aac2da83770866) (ReplayFast.packedGroup 6 0x355c1478d9f051a0b3c39f8efb1d022444054823d0a1a14fc08d8329011e051c6738ed110d200545a38b3d007a2d24000850d07d202642ab810100521ce45a4809901e611d2014c15f0b9600e42938753135a076c10f85bf17ee305a00ac8b112ea04ec669898f03d206c418a803116963d7c18b83e112a61be42998db51ad2166c39280db01c625ac158801503be1aac3d58056802b01c400a85d50bd62d5c6ef81d3039604f4014809482bf17b45a58953004200640e081df15bd053659e814d05c102e659f825f072613cc5748071168209d40bf81bf01722fda069c0d3125e04320adc98d087202c208ac023004204520acc0230a39047e1098217023d04de1b5815e8207040c59c40b981722d0205ec50b12a5007e00f818e810702f45a340258f1604dc0dc80250611005e0418d9f08fd000600b800082ab005c0004025852a0094138400980122d320a6c009169902fe01280be813f009404f409b804a026a028c02500a104de012818880b301645a64135804a0e9a094c02503e500fe01f8b4c824b00943fc411b937a2d3208cc0250b1104360128728820312245a640f98bb22d32078c1851699022e012808a81c3009420840d9804a1132069c0250609032e37d8b4c8157278c5a640a3804a1e02042c9011699020601283ac80f30094094406f88322d3202bc4bd1699010e4868b4c80732a9c5a6402f8f362d3200fc9e71699002603c801f004a2d04051838909f2367c4ee873f065636d46ef808111f21f340048137168a39ac5a38e810f560e3c339805b005e1ea421c812700de2d6454d86eb135625fc440887f06ba116c59f8d690b962b4c36d85f503321074025875308fe3d2c5dd8ed119a6092c052812517461ffc5478a6f01962084374880f0622021475d8b631db22f6c07c83270e5e2ec455a80431b3e36d45a0826302e610ec01c40438492015c021402f871e23e4017408581320aac343816d031501be5688a650fd61aca00fc0a313ba1cfc19580250f5623e40048137071e00bc39f80a30f5600244ee832b004a23e409b838f010a007c178859312fd00be0b4802f16b22024438406d84ea2c9459f401f804a02045c3838916821cfc4ee86ab0f5e077c3cd87990e3e1dd45a38b45024e1b14052824900de137c054801f04ba096c25680e1125609d43e485eb00d902965a3809302e21912051c025168202045a38911167d02765a28b47043a0922040c00501b2001a019c86d01e100be50c87e102d100965a1814f02aa009c0128b49013216dc0198081013a00bc11481e306fa2cf439f87cd14ce130c55c8abb023627bc025869108ea03dc44c82af128a088c0db810101a60334277865d12e500be01781dd168100be0408033029e05540138025169202642db8b3d04e61cfc3e686d116962ae455d856513de012c0ff8a1f02de0f2c052821b06de053c5a480990b6e226459e826701ee028c01786e7023102965a48155004e0e1c1518266813b055401380250b4d02060aa8027004a169c5a24033804a0554013886f0b4e2d12012cb470102009459d803316962cfc2b7408181022d144fd8033169616dc20f8301084e0bec0f083b4810300cc5a58025167e050c59d40339686009459d8155004e2cf45a38033110221fc22d86e704ea2d0414e8c04806700cc0aa8027013a277459e8b47168a2d0c0a78025167604d426c861d07de2cfc2b284f1053a229c5a08b2b168e2cec2db8795014a02ac19682230a820a9c0404033813a2d140aa89dd167a2d1c5a1873f004e009459d88f90082049c098834700ea00cc59f88a7021a2d1459d8155004e220c38687c907f211a42a082c70346069c4fc80cf019a19344a782a10d922382086cb0f143a1874081831d019a0f240f2409d82aa2d0c1398b3c804b2d0c59e802502aa05645a28b3f167a1cfc47c8ad30486274c5318b411106220443f8171168e077422d81870ea602740ba846908f500960128b47030e04340ce402599a600940c38b46804b2d040ba8155168e053c5a081dd1b3e1604146824b1b6a2cfc59e873f11f226ac17085e113ba0cac03887ab004a220443f845b0db61fac0ad8162804b05540a78159168a009c59f8b3d0e7e2d1c4d987ab1bbe0b844ee832b1da226ac4dc84691d02016c3398efb0b6e1e5427c8f4b1cd623e46cf8a1d029a187409287ff17ce2a3c537822d0bee208406586e90efa203c4b58323020e3aec5b18ed9126e0e7c0dc8183061206347bd881d1ebe0b140e4847d0049061e59f8b4102b205540138127168a053c2db8795030e2cfc5a08b3d0e7e16dc0ee8021003e1c5c13a84c4830f0874111417582aa23e44bc898113121de45a38b3f167a1cfc17089dd00120cac3d5815b0c7d041e5a286af0556041a0b4c2171481058e3f0873f00120cac57c863e82b32cfc0aa820f11f22eac5a0801104e62cf20aac155168103de07b83a282ab2d1c0ee81550ab22d220abc4690d5d055659f8b43007a2cf20a7c017000105364c489748293116c5a6414183b2160a081c131020500d65a3854d006903160628b4c81ab03545a6413f968e155c3564139888e2a8a097c587107503de07b8266825b2d5c221835b02e9048e15c8b4501120d4c2328455133d04562db82a711062d1c15c835706a6119422a849116ae13ec1f9811507f904761f682a704a1)))) (q (q (ReplayFast.packedGroup 6 0x1341a3801d00360064441886f0a820c7420185650a0e2d2c4e584251679005e2af8369058a0bb42b84015968236d42904013804e004c2d38b448027004c0008b428027004c59e873f1685004e59e8a6710de004c5a481af149e2d2c24c8124802707745a0400f802e092a006c2bb0abe13a460f400b851e1a146ef8a6f0ffe36d2003cb3d000e1cfc5a382b9001e00344378b450682002c000814f03ba16dc044853b0a7a00a424c80130146119c5068a230676045c02982db0282005411f8239021604b2009c00d0016003c0038021000221bc5a3873f0572091c009849913c21f1459f4021934a08a44378b45168e022429e853b082a00040bc814f0b6e1cfc15c83410042008c0ee8499014600ac00085e103ba16dc03c8b4705720d043a0897901422cfa015c85f00760b6c4e5816b028221dc11f8239022a041419e833b022e0e6402f805c80532d145a380890a7a14ec20a814f0b6e0ae41a081710026019c53b8a130281004e5a28b47011214f429d8415029e16dc15c834103ba05c405288bd00ce29dc3a08a1310be118c25280d8800f1cfc5a382b90002003c006886f168a0d0400580071692053c2db80890eb2105429d853d093212842528171023a163c53b8a12801f2cf40038b47169200f459f400d800e2d245a3800d167a00f459f400d80162d1c00683831696003c1398b3c801f15945a38167002500360038b49001600340074013815a2942007c00f0e7e2cf2007cb4700020ae45a381dd001e11a4063872d04fa2d14209841b0682004c32486bd01f6132c5a24013882a14240d780811695003e5a38805067a0d0407e8b4517561cb400789b316760a72007c38107b900365a38023000223ec47e88f711de18c42f082b906922d4c07385fb001a03f42ed400b800e2d245a3800103ba220c014800b0aca003c2358758801f002c0008b47000e2d241c18b4b001e00bc018400f80022d1c0038b4911060774014800b0aca059c5f280011106001c5a48b47168a0774014800b07062d2c00785650b6e059c1538b9f0ab61dcc06c400b80022d1c0038b491106002c00081dd168e001c5a480290026220c0038b49168e000417482eb04fa11a459f891113660ae454483c9003e2cf2009cb4504e62cf2005cb4b0576004c5a38b4b0576177c441802311fa23bc1a483dd16a62a24005802d09c1004e1cb802b002600c45a282e904fa2a244d98a23167500ae0078b4b092e00ac1e48034801f003c1768035968a00c65d5841f0852204c0578086805320442918028805f00040ee8013001e00bc408849b005100be1398b3c805314a41bd401f8b16105453182a70ee5001e00f800100462d1c00380990b7600a40ac8b4480572d2c2ef817d01dd00a6000812900521cfc59e402990de00042dd802909320a5c0158377175500ae0ee881901161b7a014c0b71679005624c80451396005200fc00100462d1c00380990b760dbc07b401582d6131a006ca51173e2f945d34007886a001a005c0fd01d5001e3a08447168a21bc2e4815712ed00160ee85b7026a043438f8579044500065a08001168e0b8459f400180022d1c0028b39000e2cf40048b490b4e26b45a2803f167e04dc1b08b40800f001c1398b3c800f001459c8b450b4e002459e4005800a0004003800b00122cf2005cb490b4e10d41b58b450f420abc01c8b3c800b003400281110b9e007c4d2811f12a604cc16e80f9167a1cfc3f48a6301ea01cc53f8b59001606440fd400d9692002459e400b8d721a8c5028220800b254c0008b47167e2cf439f86c514c620040068005009e0f5400a400580022cf43f48009167e001404c843506d6254c005804312e2259c58c81490c960952005c00b168205cc11d812101d21eca00ac8f106b201ea006c0ed1681002e1dd822301960372000cb3f0002002c5a08027168e2d140a685a68017000459e8b4704e60b845a04001967a1cfc5a3803d1692000459c800b040e001400382eb0b9e007c0628a63134a17243a0829a80032d1c59e803d1692171c5a08b3d002a00045a3803d1692026439f802b16822cf40008b47007a2d2404c85570e7e003401481df03b2076c168804900aa1e92015cb4501aa04fc1528223005322644f887d2801b005401881d5167a00a40428ed114ce00045a084f91b3e355c147828d049636d45a3803d16920fac04c8ebd0aae0b3c39f8efb1d020a04111813f009e39a43b085d10a6600d4157802f060614a417e852d0b7e35a42578685001a07143ff8be7151e2f4c071896b056200e4669866100561d04229806f0c6a11a40a4812b009604ba015c06100ca2d045a480991d7a03fc6ef80b9096e16f47af8083165e01f4015402f967a299c4378b4711e20d3c36586b1046a1d04327806304be012c02c802f029212a40558299060e1c3a01acb47002a00c4111804f027e2cf4533886f168200f45a480990aae1cfc4458741088227bc225845300de066c23488cb07ce00d42ab85290a5a04ac0f7403591e220f401a834f06aa01a41d983b1169615543d689530c9e06cc1dc8149095206041cd87550d7d00e64378090806321bc59e8b47007a2d2404c8031167a2d1c01e82a9169100c607880c080532d1c4888b40802b2cf45a3803d002a169c5a2401596822d1c59e803d16920fa4437800107ee24cc1fd82611d7a) (q (ReplayFast.packedGroup 5 0x30c0168b4b001a000400b8165050e2eac5a3834f058a2cfc32c80a11026109c11481e3017600ca003cb47167e005c0038011168200d402789cb06ae006c4418b051679006e4e581ed084a2cf2003cb4b002e00441ab8007168200d4027855f00260b140e481f111e1004600d80390002008c26280310f45001e0008007167e004401483410072131401887a280532d040038011167e00040ee80170bc20e0410e806d0446137c0b9822f016a00a439f8b3c80532cf45318029012e196a01cc73f167900461748347167e013c4e581ed084a2cf2003c2e91696001c1a38b3f009e157c1628612800f2d040008b4b0bbe009c0ee8007006a137c0368177045e02d459f8b4b053e0994008403183be00040a78017004e00142db8b4b005a272c59f8b3d14c62c140b8888316821e541ab80d108c608e411f8030806b005c0138007044500c61ab83d50246088a00bc001002e00145a540178012005c59f40098026002459e402f94321fec279402d84e62cf2015c6e902a100a60d7888303da02f452a402190422d8c0b080be802f2d040ee85e100e100160098005168a261c43785b708fa2d0433380e0801b2d1443782570025001600281dd168100165a38005068e04643a482c5167e157c02783d5072e0cd2002c14f0b6e001423e80a30232005c5a3849d001a05b410280a700ee157c59f400d88fa028c08c8017093a2d1c1ab800c802f053c2bc400d88fa04645a38b3f0abe005c0bd8076800b00145a1816704be129a002c47d1686059c12f8b470bba0b145a08005110613cc0698275167e00340e48b24800b2d045a18b47000a2cfc2af83d4800b053c01380070009007600988ef004e25cc336801991de0064441837f005200045a388ef08d2013403a834711060dfc17682e7161e078408180cd11c2253c00e88ef175639ac7408b4706fe220c58781031bbe00040a78d9f136633a43e0828d106a334c4348ba3151e0b9c470816b05da03344a782eb0b6e016c77d8469050a0a4401084c7167e2cf46ab804710421ba40a8865909aa162c7af84151ad218f43128ebb17620574015401d866a2cfc0d181a70d9100660b38001168e23bc5d5804d00ea0d1c0208131003a006c00c87c90e82056c4bc835f0676100c2a082b7005a00bc27a8b3e805f01d4087856516961d04223802f139605c450089ff13ea12ec49c870a805f033c066894f0b6e01d400c802f02d60b6a017c0df01ca053c0fe84c70192044c0598442805b06a459f402b93b601ac028402991de2c3c2d4810280430104026802100522d2c59f814280530d1c4e580290aca15041758b05167900a63d88b3c8043) (ReplayFast.packedGroup 4 0xa047a5822307ea02241538093003e3bec1e48021011a04e475d402399d23a045a38e6b1b3e004c0138cd302122ec40a5806b00a224dc4888db30e65006e5a3800d000e009c00b89a1024e3bec5a28041052213b400883571cd61d742e88009000a3d7c6b4828102aa355c7a580130c9a1f2447382af131a3aec5b1806b013e014476889db11de02c41e681091761002e7408b3d001a39ac0078ba3151e2d1400b8011168e0d5c013875d0ba2001c00480051ebe35a414081551b3e355c7a580130b16220c00c89a109020a44020812700161f2477d8821088e00ac3748ebb16c601ac04f80511da2276c03f8bb10b7900662408db51106003400b8027168a2d1c0048b3f003235ec6be81d303aa0734044853d022900664418e81001a39ac0078ba3151e2d1400b8011168e0d5c013875d0ba2001c00480051ebe35a459f828102aa367c6ab8f4b0026002c410802b0dd2006c5d88ab516e22f546738b41006a000c02081270f920064223809a80370a047a58013004e052c0358311004a2b044b5809d1df500460138155002200242db8795168100465a58005000100360168001000a2d2a003c001000e2d140168a61169600345a38b3d0e7e11f45ee856509ad00360038b4514c2004c4c38839001a18d459e400d800e2d14530801310de))) (q (q (ReplayFast.packedGroup 3 0x2c20a80131d022cf40068e6b0e7e003c5d18a8f002e004414080270eba174401586e90036220c5a389a1024e3bec7ba8f77147213b40a28483167e013c14881550902054c00480051ebe35a46ab8b3b004609341f78b4104ea16ca001c019000635a400881551b3e355c1478b41002a00d414886848007208401586e9003e005c013800d168a39ac3ae80110ba23a045a38007001200147af8f4b0026262c5a080350006049c00e8977013611a42238106803f334c00f81271df61df40128ac112d601ac01b814b145a035c5d8401f967a00347358e81082a005c0138b450eba00442e88b47000e00240028f5f0b6e) (ReplayFast.packedGroup 2 0xa040aa8d9f1aae3d2c009800f17462a3c005841500063a046b4800d1cd605546cf8d57051e005c4d082910d0a0064410801480332d1c59e800d004e005c4d081271eea3ddc51a800b14ca297420a8e811cd61cfc0078ba3151e1d7400885d10502004c01586e90036220c00c827d137226ac017822c8033)) (q (ReplayFast.packedGroup 1 0x2d02001c00500062d0a002cb4716862cfc01e8b3c8007000c5a580050001000e6ef8017004e0034735875d002217447408b47000e00240028f5f1ad2) (ReplayFast.packedGroup 0 0xb430002000c5a480130252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000004040000400000000000020008000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000004040000400000000000020008000000420100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000004040000400000000000020008000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 87, 101, 154, 174, 182, 206, 219, 235, 250] 0x400080008004000004040000400000000000020008000000420100000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
