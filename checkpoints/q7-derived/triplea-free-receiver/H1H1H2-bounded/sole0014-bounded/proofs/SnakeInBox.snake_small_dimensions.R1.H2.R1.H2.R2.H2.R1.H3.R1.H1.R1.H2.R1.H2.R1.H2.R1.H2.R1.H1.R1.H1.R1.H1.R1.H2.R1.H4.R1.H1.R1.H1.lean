import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b633c668cb)) (.fork (leaf 0x1f21e43a869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10a20c02803)) (.fork (leaf 0x17a2d459835) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x104e02262))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d86d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf21a42c849)) (.fork (leaf 0x16e29c4b837) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd214424845) (leaf 0x2023f4788e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xb7d68236)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11518d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x16e25c1b817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x14621c42883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x19a31446885)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x64048)) (.fork (leaf 0x1e22c454831) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xbcd722e2)) (leaf 0x3883906a0cc19031461044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e434839) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c23644c859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x13624c4581b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa2043e875) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225442815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x1d638c35863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c230450899) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11c888)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [73, 69, 13] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1131a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x14624c43883) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc688b1)) (.fork (leaf 0x13a2544681d) (leaf 0x133836))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xb4d622c2)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1762ac5182b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2cc51893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xbfd7823a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 81] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 1 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e434839) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea394718c5)) (.fork (leaf 0x15a23445885) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3a05406805)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1622b45288d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x2023c4708d1)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e238468851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1c22844e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xb956b2d4)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d474879)) (.fork (leaf 0x1ce2dc53887) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22844888f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720d414825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3846e8db)) (.fork (leaf 0x11621441803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2f45682d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11a884)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b817) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1c236450899)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11d88a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2a453887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2344280d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2c45682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xb0559232)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba35469895)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13225444885)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x18e23c43883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xbbd70238)) (leaf 0x1ca35462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 3 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1c2344678cd)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1021e420839)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xb6d662ca)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1622b45588d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c4688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213424811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2a452885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e80c)) (leaf 0x3a06c0d019231844048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 1 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19e3346584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b452885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x19626c4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x9211404805)) (.fork (leaf 0x16a2cc52835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a444829) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023e4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xb85692d0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 2 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x2023e47a879)) (.fork (leaf 0x16e29c51827) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c42883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2f45688d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3d877) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c43817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746c8a1)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x78070)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xbdd742e6)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1d636c6584b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0xf35df258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x119802)) (.fork (leaf 0x1121bd) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1151df)) (.fork (leaf 0x12e23c43883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1e2304588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xbb56f238)) (leaf 0x1ca33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 29 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 3 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf21d41c835)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14624c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xb5d642c6)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe2043f85f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1622b4558a5) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x115197) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x110189) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a29451885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xc0d7a2f2)) (leaf 0x1d232462849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1d63346588b)) (.fork (leaf 0x1f22043c859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x15a29442825) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e21c07807)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23846c899)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45282d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x2023e4788e9)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43a86d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x16a2644a885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x42004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1c22844e891) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xba56d2d8)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 2 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x15229c14827)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12621441803) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1d62b45582b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c49887) (leaf 0x130830))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1c23745089d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2364688a1)) (.fork (leaf 0x15226448889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10e1f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0xbed7623a)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 4 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043e841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb155b2b4)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x19231444885)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3185309611021c41006) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x43)) (.fork (leaf 0x1822c454831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac538a3) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xbc571238)) (leaf 0x1aa31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e2384688cf)) (.fork (leaf 0x10817b) (leaf 0x122894))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213424845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x18a29444885) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424847) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11b886)) (leaf 0x1822fc50841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec3783f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820e418821) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b45686d)) (.fork (leaf 0x1422644b889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d638c51863)) (.fork (leaf 0x19623c4688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1201c02803)) (.fork (leaf 0x17a2d459895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a452825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21d434859) (leaf 0xc1d7c23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 5 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ca2a452885) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5209404805)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b235464899)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18220420839) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x17a2b45582d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f43d85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452829) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0x1e23a464869)) (.fork (leaf 0x13225449885) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xb8569236)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16e29c51887) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422444788d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f636c6989b)) (.fork (leaf 0x10e21441803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1131ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1d232454889)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444885) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6604c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c62cc558a3) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xbd5732e4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1d636c6588b)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1111f7)) (.fork (leaf 0x15229c51827) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x17a2c45682d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17626c4981b) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3783f0600bd1742d04e03c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235469895)) (.fork (leaf 0x1fa2043e85d) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2f45d89b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x18e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x54028)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1822844c821) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xbad6e238)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 94 [93, 96, 90, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 3 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x14624c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xb55632c4)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ce39471863)) (.fork (leaf 0x3103205409011221842008) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2cc51833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161f5)) (.fork (leaf 0x15a29451885) (leaf 0x13683c))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xc057923a)) (leaf 0x1d2324638c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 1 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 4 5 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1b63346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ca2b452885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2d452895) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c236464859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x2023f4708dd)) (.fork (leaf 0x17a2d45689d) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1131e9)) (.fork (leaf 0x13a2644a815) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744c821) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c2d6)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e29c43827) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625c4a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x720dc14827)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14624c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e23bc768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xb3d60234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe2043f87b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b817) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1822f45089d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7c078)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xbe57523a)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 1 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 4 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1131cb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x120810))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x17a2b45288d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1422744d895) (leaf 0x108609264))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822fc5d83f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1181fb)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x15229444885)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x14e25c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x60040)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d45a875)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e2344678c9)) (.fork (leaf 0x104a07) (leaf 0x122814))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1d22a453829) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1021fc2083f)) (.fork (leaf 0x17e2dc53837) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14a25444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11b806)) (leaf 0x1822fc5e841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12589a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15623c4688b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2cc51893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11e88c)) (leaf 0x3a06c0c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11221404805)) (.fork (leaf 0x1ea2d459895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822f45689d) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1e238468891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13a2644a885) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1822844e899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xb8d6a2d2)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 2 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622844888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1c628c31823)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c42883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11a804)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762b45582b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x1422744c895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c2374688a1)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x73)) (.fork (leaf 0x16e2d459893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11d80a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1d632c4584b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2944a835) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b44682d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17626c4581b) (leaf 0x132834))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x119882)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1141fb)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13225c49887) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x14e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xbb56f2dc)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(up h 101 [117, 69, 37] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 3 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x820fc1c837)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x108a0f) (leaf 0xb65652c8)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c64899)) (.fork (leaf 0x1fe2043f83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1422644b895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c51863)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xc157b2f4)) (leaf 0x3a06c0d019231044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1d63346584b)) (.fork (leaf 0x1f22043c839) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15a24446885) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd212414809)) (.fork (leaf 0x17a2d452835) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23846c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x17a2c45688d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17626c4988b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a85d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4c018)) (.fork (leaf 0x1e22c4578a9) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844c891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c808)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a625449883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x820e418829)) (.fork (leaf 0x17e2dc59837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14621441803) (leaf 0x12789e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c16d) (leaf 0xb45612c0)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1fe2043f877) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762ac5188b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e25c49817) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1622b4548a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1922a44c889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1111f5)) (.fork (leaf 0x15229451885) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xbf57723a)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 1 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1ce2a453827) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12621c42883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x17a2b45282d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822fc5b83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15a2ac5188b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b817) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x15a29446885)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x13222443885) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc3)) (.fork (leaf 0x1e22c454891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xbc5712e0)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1622a452829) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23c474869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1151dd)) (.fork (leaf 0x18a2944a885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xb7567236)) (leaf 0x1822f450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17a2b45588d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2a04c02803)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a452885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21d434839) (leaf 0xc257d23c)) (leaf 0x3a06c0d019231862088))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 2 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 5 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5166348c72817b02f40a2c13b186502f605e814581fe308a05ec079017b02f46094079826a01e603c8c00826b2fe409acbfb00c7018c09ac51d15a1018e03181358a322b32009c0b50027004c67040b599a602d60828cd480270064009c0fb002731a4009c013016b31d405acc61016b318c05acc53016b311405acc3d016b15dc56740138202004e00980b580f202d605e80b581fe02d607d80b5827602d666780b598d202d666880b5997202d60a180b5994a02d664580b5826a02d660080b5982602d605a8145984605166198c46828732f40a1cc9302872c9464a40b580f202d605e80b581fe02d609d80b5997a02d664580b5991a02d663c80b598f602d663980b598be02d609a80b5980202d660980b5984602d661980b5988602d661d80b5987a02d605a81438b362b4209acc7b026b31e409accbd026b2fe409acbfb026b02dc09ac59d15a1004e0808013802632ea080ccad020304046574013802604d607d8135803204d66548135995604d66498135992a04d609a8143988a050e63181438272050e645813d98f204f65918c7a827331a463a4135992a04d66498135987604d658f8c3c803303ec00cc019189503ee07d8135827630d207dc0fb026b03fc61240fb817a03ee09a8c14802701e400940bd80f202f607d8c0280f301e405ec13f17dd01e603c80bd803e02f609780bd97b202f65ed80bd979e02f65e880bd978202f65d680bd974e02f65838ba88027004c05ec0fb017b04d405ec019017b04ec05ec0ff017b324405ecc69017b31d405ecc8f017b31ec05ecc79017b300c05ecc15017b309405ecc35017b312c05ecc63017b311405ecc47017b30ec05ecc3d017b30cc05ecc23017b304c05ecc01017b2fe405ecbfb017b02f409cc59f15a1006600c8139827630da00cc019027303fc6134019826a006600c8c16826b03ec09ac143180d03ee07d8135827e2fc207dc07901f704f45ef4079803e01e609c8bc2803f2eec00fc0fb1779004e009801f98d231da009c01f0027050c009c019002704ec009c0ff002704fc009c13900273194009cc6700273144009cc53002701e4009cbf10027301c009cc170027309c009cc3700273124009cc4b002730f4009cc3500273094009cc150027300c009cbef0027004c09acbc3026b2f6409acbd1026b15e456740139776004e0098bbc80f304f403cc13900f32f7403ccbdf00f32f4403ccbc300f301e45de401f826a007e09d801f81fe007e00c801f8286007e09f801f827a007e09c801f825e007e626801f989e007e61d801f986e007e613801f982e007e602801f980e007e5fc801f97e2007e5ee801f97be007e5e7801f978a007e00f8145974e2eb20a1c13f0287050c5f9413f97ce04fe07e8be8826b04ec09ac135187104ee615813b800630b209ac0ff026b04d461440ff983603fe07f8c1c826b006409ac135183100660a48019828600666048019981600665fc801997e600665f3801980322fa209ac135027705246064135827604d609a8bf6827704fc09dc13b17c904fe0a2813f827e2f320a2c14b028b05145dc414b9f3a052e7cd8ba4829304d40a4c14317e904d609d8135826a2f8a09dc13f027704ec5e5413f828a04fe09f8bb6828b3e6c0a2cf991745050e09a8143827a2f8209ac13b026b04d45e4413b827e04ee09d8bb4827f3e6409fcf97174104f609a813d82722f1a09ac13b026b04d45d9413b9f2e04ee7ca8b9e827304d409cc12f176104d67ca81359f262e72097cf93025f3e445cd412d9ea204b65738f4c8017002c71a4129801638ca091c00b1c61047e0058e2e823b002c716411b9c56002e56e8e2880130024005cb51001504560048115969e002a003c009000f2d340054005800a001e5a58006821b0014086cb49000d042e002810b968e001a082c009020b2c9c0054003800a000e58e800680030004001cb1b0005040e00081039632000a080c00102032c5c00140ff800203fe58a800281fb000407ecb11000503ee00080fb961a000a07ccae901f32b7c57d40f595ce03d656e8af881e72b7c079cae915ed03c656e80f195ce2bd2077c961001503b64af800a81d7257400540e992b6002a073c959001503964ab800a81c3247c00540df9236002a06ec9170015036e48a800a81b3244400540d7921e002a066c90b00150326484800a818f241400540c59202002a061c8ff0015030600580c191fa002205fc00b017f23dc00440bb9146001a055c89f000d02a644e8006814721ac00340a190ce001a04dc85b000d02664198002812b177400540878bb6002a042c5d90015020e2eb800a81031754005407f8a46000a03ec4d3000501ee268800280f3133c0014077871a002203ac38b001101ce1bb800880e30dd4004406f86e60022036c371001101ae1b7800880d30d8c0044065801201961ad800a80bb002402ec3550015016619c800480af0cdc002405586660012029c32d000901461958004809f0c54002404d86260012025c00500970c0c0034049800a01261808006808f0bcc0004045832a000201fc0f1001100f60778008807703b4004403981d6002201bc0e7001100d606d800080670214002402f81060012012c0810009008e03a800480430154000401d809e000200dc04d000100660258000802f0124000401380760002006c0350001) (ReplayFast.packedGroup 6 0x5ec080cb9702032e54080c18d02032e9c080cb01175100660808019803206c60d681b198f606c663c81b183620cd6649833596463252199cae5066735bc199c6d91ad90cc657783319c060cc61328e00865f3b14197c10b1d8d0cb6576832d865a0cbe568832f9dda0cbe1a58eee865b3bbc196c2571dd90cae78a832b800e3c5a191cf2706472b94191c2371e490c4e796831380123cba186caed061b3dbc186c16b1ed90c2e1858aec83cf2bbc0f3c30d03cf0c4c57541e583ce079659481e48643150c079431f83ee1162095c133025704ac578431d9c6e0c763e48e38863717dc32343198e962b5a18bcad9062f164c18bc6ed04b10a361468ada862b1b4415e41c38dd2070e0e18ad686273d6c189c3d71eb90c463938ad4861f3e047c2430d9eb60c361058f5c86173d4c185c1f71ea909261248ad8856700bc07841258b0a2b3a090c12502430484578413785662bc2093c127026f04dc07a430985c60c265b989c8860f0e9407a430595ca0c1649e82ee86073144181c56918a50c0667b83018c3a33e217fcaf305ff186417fc4e10ca10bf62608acc85f7024417dc08d05f72b3c17dcacd05f7158417dc4df0b090be612a8aee85eb24f456942f3843e0bce56982f384420bce49e8aea846f24fc11bc23715d50bc609f813485df271c57242b79c6e0ade3eb8e3885573934155ce4f05570aac15bc2b715e10ba617482e085db2b44176c0cb05db033c176c093015d0bae2ac82eb8ace03ca0d2c061034b023406541a1834a06860d08ada85d32b8c174cb6110550b8e4e18ae485c3209c57142df81960b6e0468acc85af2b4416bc08b05af029c06842d396d61f0a168c74d15ad07a60f48ad4815f0294057c0af01e10b3e57582cf911a0b3e1058a30859b25ec166c84313850b2e56c82cb848a0b2e017824885931ac4164c6ad059303a410242c592fa0b0e22e8aec84d7200c135c80d15e50996132826b84d60b0e56d82c38f3e2b5a039c87700e7220c079403b92d203e2016cacd005b00b401dc24f007700ec039c07301e9056e0ad8ad4850725f4141c3a905070ae44df403185062b5a011c02300632c140184023959a008e01182c3804a00a2069c0d315a10b065158aea857f0a1c10142bd8bee1ab215dc6e305771ba4123c24715b10ae64218ae2855f139432341f7877e07de0fb8aea854f2bac153c93b1455032e0658ad085472b5c151c6e305471e8c3a6429f858a2b8214ec49b0515083e308820e852b1b4c572429395da0a4e24b8293884a0a4e2308293968a117a148c49705130954147428793220a1e4c580f8850b0994142c255050b0964141c6e315b100ae0158acc84f709ec769427984f23c82140c27b1da909fe13d8ed684fb09e4791427b9d9e09ee0868ed084f33c7413cc1151e3d08be332822e84eb097413acad704eb097413ac25504eb099413acad904eb1b8c3a5423b84763b9a139c23b1dd109c611d8eea83c7078c56a426988461172133c49715dd097e003836c84b71b6c4df42598ee22b6212bc8b904af2bb412bc34715c5094e56a8253877a078a0afc15f15a5094622c8aec849f0b2c570424d85922b82125c7970f85090e0fc82439456090e06c8243925e03e2120c45f15d908fe22d8aec847b1acc11ecb710d6105ce56c817395ae05ce37c817284773b8c11dc0051dc908e6569823989ca08e62f78650846f0e2411bc94515a508d65188aea8463231c07941a1834208c636e8ad2845f197407c41638dc6058e56c816384aa058a115c09104571534115c5490457032c113c05f15990876371821d8ef61c9210bc6e115c908464e08ae481c7038c108c5cb15a1083e30d80f8841b197c106c66901f1082e501820b95ae082e1f28aee84132b94104c943041321144df420789de191a102c607040b17c407c416b884e2bba0b3c16702d705ac07a420389222bba100c11501e907fe0f38ad483fb123c57741fb864a2b820fccaeb03f328c40fccb8d145d07de4ed81f7879a2b520f8cf8d1f3d05160a28eae83df051475641eb828a3aaa0efc1451d5104e609c8d6a83bb04e46b441d78272359a0eac1391ac9074e09c8d6283a304e46b04013802633d205ac0b519bd073e05a8cdc839b02d466d41cb816a33620e3c0b519ad04060808cb8838b040465b41c1820232d20dac101196506ce0808cb08033006465341b18032329207dc0fb191106b607d8c86817b02f462e41a9817a316a0a4c149188106660a48c3e827704ec6184197827630ba07fc0ff1841065607f8c1e80f301e46084135826a2ffa0c9c13517f904fe09f8bec832304fc5f5401f803e2f020c7c01f177d04be0978bae831b04bc5d6417b9f222e620bccae913d505d656f87de82e72b9c0e3401195ba00420b7c1eb15a905a65668169804e05a657e802882cb13940b2c4f1006300c4566416395b2058e212816382ce058e0e2824882bb2b540aec78b02b717dc38e4157851e2b6a0a9cae102a7210c0a9c84902a72b8c0a9c2990589052e572814b9086052e4bd89be828b3a940a2c0011d4d04e66ae81398206357a00cc0fb0033323400cc019027103ee05e80fb81f6051200cc0fb0033006463140bd829202f605e8c4281f702f407dc0fb188d052661d8149987a0246048814995a205262a58ace812302440a4cacd02931544567414598be)) (q (ReplayFast.packedGroup 6 0x7ba0f5ce9b03d50e5674c81ea83bf3a5c0ef43939d2a077a1c8c3911ca503fe07f8e3e872303fc71d400b9c4e002a1c7ce25001504a6710812882473874091411f9c32047a08ec38f0239046e70a811c81ff03fc08d438f81fe385a0ebcdf103ad0e366f781d683ab37b40ea438b9bd607520e9cde903a50e266f381d283a337940e843819bc607420e3c381038d06ce6ef81c681ff03fc0d9438181fe37821bfcdc9071d0dde6e3838e86eb37141c843739b860e421b8cdc107250dbe6df839286db36f41da436b9b760ed21b4c369077d06666db83be81ff03fc0cc43699b7203fe07f8d9a86cf367c07fc0ff1b010cce07f8d848273356409c43319ab604e20cbcd57032d0cbe6aa8196832b354c0ca432d9aa206520c9cd4f03250cae6a6819283230cac0c8418f9a92064207fc0ff031d0cae6a580ff81fe34ba191cd3301ff03fc68a43139a3203fe07f8cfa861733fc07fc0ff19cd0bc607f8cea839f33240e741cd998a07320e5c2f10395052666081ca81ff03fc0a442f181fe330a0e2cca303890a0665081c48383327c0e0427f993a07020dac27f036904ee64c81b481ff03fc09d427f993603fe07f8c7c817b03fc64040b5817a02d20d4c1a9016903fe63580ff81fe315200fc01f05e109f61e282f083e33e240f8427b9f1607c20bdcb9502f5079e5cb817a825b079c096c12d061509e613c836a84e709cc189427984f20db2139c273064509e613d827c84e709cc13c427b9e260dba139cf11065509c61388370847708ec1b941dd83ba0cb2138c27f04e108ee13d827283bb077411d427f84fe3b8213dc27b1dbd07760ee8edc84ff0cc413f427b865e0a020eec1dd04f50cc67618374865f3b041bb41dd9d7e0cba08dce130235075e1c4836683ab0e2c1bf41d3871a0e020e8c3a70735071e1d8833083670e640d9cddd074106666da83b2827304e41b4419783ba0e520cac1d7072d064e0ea83c08323074c1e1418f8666063e6a381d0829332fc0e3413b992e06ca03cc079029103fe07f819880f301e409d40ff831e065a03cc07901fd063e0ca818f981e063e0c9818f97a606420bdc18f02f705ec5d5442b91162b82214c1f715d9090e1218aea85bf146c16f442784aa2bba12dc25b15c90b361668ae4853b0a7456d441d8ba22b6a10ec21d15a9054e422815283cb079456a42d385a62b6a148c29115b509161228ad888371dd456c410382061b2220cc9c915c9105e3b58ad8858f0b1c570441388262baa014c029159905860b08ad2882b28b457544118ee62b62207c72115a910363a78ad688171d3456b44098e4a2b52202c72315a9100e08285e887ff123457743fd89262bba1fdc82915c50fe64158ae287ef1ff457043f58c9e2b4a1f9c41d15d50fc620d8aea85170a2c56d428f851e2b6a1f7c46115d90fae3248ad287d3194456943e78c8e2b4a1f2c64b15a5033e0678ad087c71c7456a40d181a22b42013c02715990f864e28ae487bf1fe457043dd8fee2b8204ac0e9012906de0db83dd8df22b5a1abc19f06ad0f6e2748ace87b3209457143d7892e2bba085c10b10bd0f3e57283cf908a0f3e4a089be812b037c04a43cd95a60f36107864e8417082c57743c795aa0f1e2a4815c86f304541bc401f803e2f5a1e2c01f17a90cce1998d7087870ccc6b943c1866635d21dfcdcb1b9d0ed66e58dd08767372c6e643b19be637da1d3cdf31bf10e866f98df486630cc4703439b866238221ccc3311c090cbe1978ec8865b0cb4778432b86563c62191c3231e510c4e1898f30872f0ccc6bb4395866635e21c9cdcb1ba50e466e58dd4871f372c6eb438d9be637ea1c5cdf31bf90e266f98dfe87030cc4705437f866238321bbc32f1d950dd61978ecc86e70cb47794371865a3bd21b7c32b1e350db61918f2a86d70c4c7994369866635ea1b3c3311c1d0c361868f7280330064678430b86163d620f3c1e71ec1004e0098d0e840f081c56943658cda0d9633080f881ef03dc1b2c10901e9082e1eb820b84162baa1b1c3b106c70ecc07a4361894e0d862508af286bf07dc1afc3bd14550d7656a835d812607fa1adc41915d50d664448ace846f08dc572408195a6020632480818102191a12dc93d04b50bd657282f583420bd60cf82f585ea26fa1abcad306af06841abcae506af24f43234355937e2b921a9c09301e10b7e56882df80c60b7e28b82de86a313b41a8c4e115e50d2606f80f8812b025407c43478dca1c9a19dc6e50e410ce623c8aee806f094c01bc03703fd0abe1578ad2866f022c07843358dc61c9a0d8caeb036308940d8c3870825063636c8ae4828717f40a1c5f703c504fe1048ae0826b197435a412f95a204be16b812f81a2040605980f0816b31a463840138026006605a80198032040605e81018292040609d810181fe040603c8101826a040609f8101803e04065ea810197a20406080812f95a604be0978143959a050e0218bce825f0064097c0bd025f0524097c13b025f03fc097c079025f04d4097c13f025f007c097cbd5025f2f44097cacf025f13a45e741018032040605e81018292040609d810181fe040603c8101826a040609f8101803e04065ea810197a204065e7810189e22b3a00cc019020303ec080cc6918e1006600c8101999a04060e28101999604060a18ca0803f007c080c12f0203) (ReplayFast.packedGroup 6 0xb6c0a144819c6e12061508e38802f032c00bc01701a111ee576847b868a09421c2c17115b1097e23e8aee8213042412fc38504bd11de178818e88eb02340f1447395da11ce24b8aee88e30d0c078446f959e11be237847188e211ce11084738ba20a2a238cacf08e311bc238cae508e32bb4238c46508e311c4239caeb08e711cc23ac2f308eb0d7c23ac25108eb0d1423ac97b15c511ce567847388de11ce2e8828a88e311c4239caed08e70ef4239c25108e70d14239c97b15c511c64468aea87872b5c1e1c461078710341e1c6f5078511be57683d688db31ec236c59318f111ae570846b907e0c82234c1b708d31b8c0b7446795b2119e117841088cb25f45724463868a2b8a230c26515dd117627583dc88b72bac22dc9ff08290df61c1837c88b30d8c10144579cd63a0222ace4f08ab2cfc72642a59c6e0a961528e3888a7097414744519afa11460db8d7e889f31ec227c58b18f10efe1c083bf9a6a0efe1b583bf877e3682226cef7089b3be41a6c34f069b0d34078430986122b92225ce41089734d4225c11f08970cac225c3810897361c225cda106d510d673e8435968639ea16ecae305bb145c21a42c79c6e0b1e3e78e38849b0b1c126cb3d04990b5673e82d59cf60b5616e82d585aa2bc21bec37d01e9111e4928447926603e206ec0dd05450ac672782b1856239320f3c1e7088f12bc0bd4365815e1112100c20106c9035606580d596460352222c0d3088b2c4c068444395a6110e1f4844387ce110e499820e88830fa4220cb7307c90cf619e8441868203c2002c00501e110d65718435907e10d221fc10d01e50626031818983121ab221ec3f5087b025435a443b812a1aca21bc62d086d0b6673e82d985b239ea21cccf90873049c67b44378c4a03e221ac7c707b110ce79f843386c63cf21e1caef0787095456c43bf8656361a1dbc13707650a5e71b8297853638e20b6cd2d02db05b4695422b84560a5e2a48ad084bf0a5c12f429f8ce60a7e33880f8849f093c14fc04d053d0ad669682b586ca34aa113c549044f1534113c22715a1010e5e7804380862f42154cd7d0553070c6bf41379e7e04de1438f3c826333e4098c13119ed02761548136812f027404bc09701e104d635a8135826a0eda106c50d041b083435940b198f602c60588c78810b393c042c2b51c99020e042808381061042095c12b05dd0eae1d58250871b083c1f5437185d60dc6500831886d31f1c11a432195c20c8627383218f8e0f7217ec2df0d59079656a81e595a2079604581e581a2079601781e4846b024411ac08d05f908462a7832083972b4c0e5c941040d06d64b380f883230b040c8c0d9046902f657580bd91260a9a00fc1b5003f007c05ec27f017b073405ecced017b02f40c8c1490323346c0c8c27d03230cac0c8c3bf0323073c0c8ccef032334140c8cd21032300640c8c1c50323342c0c8cd2303230cc40c8cd3d03230cbc0c8c3c30323072c0c8cd3903230cb40c8cd91032336340c8c191042336a4108cda504233684108c38d04230dd4108c37104230c2c108c37f04230e2c108c38904230e04108c42d042304a4108c1230423047c108ce450423390c108ce4104233974108ce5904233954108ce73042339bc108ce6b04230e64108ce8b04233a1c1b4412b970e0842090c121025704ac07a43db92da0f6e332823c876f199407c43919cfa0e464058e7a86db397c1b6ce5b06db10c41b6ce7306db39bc1b6ce8906db3a141b4c39706d30e541b4ceb906d33adc1b4c43306d30ec41b4cf0907410d9e2128410811f109457740438086023e1ed8acc81130224047c08f01e10ca61948367911e2baa199ce691d050c8e7348e7e862738f472840ff81fe395a0d9ce3d1cad046e0d9811a861736741b641999b3a06620c7c18f1b0506460c88d8885e3345c698427d9a2e34da0e3cce919f905266748d02827704ec0a4411d872203fe07f811d823a071e0e3827d86d209f61b381cb866606460c881cb8646072e18981b5861606d617880bd839602f605e81b4803f007c21a407984fa01e20d4c27d035102d613e80b4875f09f421a439184fa0e4207fc27d01fd047613e811c838f09f40e3436984fa0da21b3c27d06cd0cce13e8332832309f40c8432384fa0c8a189c27d06250c2e13e830a85e309f417841cb84fa072a0dac27d036902f613e80bc84db26943f240fb84da0eba00ac3b7002902d605a80fa886b02d464141a9835210d203cc07918fd10d603c8c84817b01e405e430d861a3dea096cf4502590ece7a1812c84f309e479d43a187423cea138c27107650e6e1cd83b2886709c478041459d1e05121ccce8f073110c67468398885f398c73b442d9cc239da1c7ce631cf1002e0058e4886ff0e3c72441d786fe075a1bbc37703ad0e361bf838c878b0ddc1c643c39b2a36b21e0cd931b5904e66a081388663350c09c42819a860cc2009c0131a5107160098d26835b06b40e240fb81f60a021dfc1ad050101e603c8c6c82f72e9c0bd43b5975205ea0f3cba703cd0e9e5d481e684e709cc79c423b84760e9a1d9c23b1e050ec611d8efc83bb077477d43a783ba3bfa03cc07918ad02d603c80b4861b3da4186412d9e9604b213ccf0f04f10e86786827884e33af4138439b9d7609c20a2cea302890e66750814483df3a7c0f743979d3a))) (q (q (ReplayFast.packedGroup 6 0x9e61c982799d6a09e611d827984f20d867828f08852f0f441f841d1870207460e882979bb60a5e0cc8297867211da007cacd001f0ed4007c00f074d07360e6829686933ad41a4ce550693115c1c943399a5a0ce63338d2a86633ae4198c27106630a6c19842a595aa0a960838260810b0a94042c08515990cc678482c4855335f4154cd7f05530aa4198c6ef15b10c9e69683279a560c8e333832382ee2b6218fc84515c90c1e1d4825085f33c2417cc12d05f33c1c13942f78c2a0bde30c82f784d6083a16dcad705b71b8c20642d5851a0b5614782d5842e0b5659783e6850321245724111873e0c1a084c23702131004160410388be2bb206acad501ab044413040438206010e084836c803f035400fc109003f010c00fc103003d08ee084823a823b035408ec0430239004e0098330839f004c1404079808601e20d4c0430351052606a8148815b02b40e742c782120e6a07fc0d501ff010c07f4271821209c213cc10304f1071e06a81c6858b040c1d04273820609ca14dc1090761077608481dc852f0354676427781aa33ba00cc0191a15098623a8ad48287050c130c5f715a9097e572825f927a052a127c5c9159d08460c686b483cf07dc0f3c16b0481071657081c58f8e11720decaeb037b21e40deca0103f106de33181b78cae2bca0d6c061035b0d14065416980c605a628b816988c6032a0a3c809028f2004579413d95aa04f61de813d844207a209cc2eb027303cc09cca0104e900a673e8029901e39ea00ec029003b05a400ec01d15e104ce23481338dc62b52097c10f0645048657581218362048619382da816b06f405ac1b715b1004e00c8013838a004e68980139a22004e00980b599ee02d65968cf8815b010c056c0b5015b3254056cc93015b04f4056410f9d22043e21a8e9282133b64084c109021f2b84087c3291db5042676c810991163b6a081cf370207119479a40198032035608180d5959a035606a810995a604266728109821e338a081cce50207183467140d599c603562fe8ce480872b3c021cbd100872f3c021c04301ab13c456940139a12004a056c3af0359021614b8085858e2b82041cf6301072bac041c00101072b94041caed01070d2c041c97b01073a4c041cae301073ddc041c46501073cd4041c975010725a4041ccbd010709ec041c46101073d1c041c0ad01070c7c041c47b01070d24041c2c501070f24041c3cb01072b3c041c0d501072b5c041cdb101070c0c041c48b010702f4041c2370107269c041c9b5010724f4041c92101072b84041ce6701073cfc041c2f901072bbc041c3390107097c041ceb301072b4c041cd1301070ad4041c0f901070a5c041c88d01072b64041cdd90107020c042c261010b11fc042c263010b1084042c423010b010c042c105010b3b6c042c451010b08bc042c6f5010b3394042cef7010b0c3c042c0f5010b1044042c417010b0064042c30d010b0214081c5b902071aa4081c77902071dec081c2d702070714081c3b302073254081cd4502073844081c28b02073664081c0f1020702d4081c1390207069c081c3c102070ab4081c1cf02070f14081c379020733bc081c37f020710dc081c1330207342c081c42d020733e4081c2d50207348c081cd05020734f4081cd1f02070cbc081cd390207363c081c32d020731a4081cf05020736a4081cd8b020706a4081c37302073694081c27f02070e2c081c36f02070734081c12902070e24081cced02073914081c12302073404081ce430207346c081c44b06d9035612e8aee815b2bb4056c49715dd02761e48108802f2b4c00bc4e5002f17e41f34001997a000613d800188de0006239800195ca000623280019e6a0006243800195ae00065bb800192f600064b4800192ea000657680019eee000657180019d2600061a2800188f600061a48001858a00061de800183ee00061e480018796000657580019ec600062468001846e00064d38001927a0006490800185e6000649d8001936a000679f80019e8e000656980019a26000615a800181f2000657080019cce00067598001808600060cf8001834e00060ce8001820a000614b80019a8a0006567800186060006446800183f2000676d800184160006500800195de00061878001884200062118001884a0006186800181ea000656c80019bb200061d98001810a000632e80018dea0006247800184ee0006230800184be000623f800184c6000670880018106000620b80018822000677b800199ca00062d180018ef6000664a800185ae00066cc8001802e00060788001811a0006156800198d20006566800183ce00061bc8001886e000667c8001878600060818001880600062ae80019e0a000600f80018b9e000663c800186c2000605680018002048200bcae1002f035400bc0d1002f005c04ec12f013b018404ec599013b164c04ec09d028f2b340a3c211028f03cc0a3c379028f042c0a3c147049f0484127c29b049f0bdc127448f8ba20a3a246cacf09170ef4245caeb091722341af448996820fc21a4caed069305ac1a4c345058504ae4b3812b869204aa243cacf090f084c243c473090f121c244c5d1051d121e12e8aee81071a74041409798a2025e04b8c52890b2bb4242c16b07dd08e61078238890725b4241c47b15c5107e20f82db864a03c20a1c5f90287) (ReplayFast.packedGroup 6 0x26656780998ba202662728099853a02661478099831a02661f38099846e0266577809987e2026613c809988f202660788099867e090203fcad100ff1724567407b88ca01ee214807b800201ee575807b84ce01ee576807b8e3201ee384807b8e2601ee12d807b85ca01ee013807b95a601ee137807b95b601ee22b807b851601ee147807b852a01ee0c4807b842201ee230807b8d5a01ee03f807b8a3601ee28b807b95a201ee566807b867e01ee1a5807b868601ee127807b85ea01ee076807b83f601ee1b6807b95b201ee32e807b80f602661f8809981320bf62238ae48133082c04cc3e701332b3c04cc57d013309d4577407b88ca01ee11b807b87ce01ee1fa807b95ca01ee03d8099908602661f08099812a0266064809987f20266567809981320bf62e281b683f72bac0fdc27903f708dc0fdcaef03f70f4c0fdc35b03f70d840fd42f588ca0bd60c482f595a60bd614a82f595d60bd656782f5857e0bd613c82f5846e0bd610382f595c20bd65a082f595de0bd61e9835a857f034c15fcad1057f0db415fc0f1057f029c12c426f8ba22b3a12dc00104b72bac12dc26704b71c6412dc71304b5099e110826795b6099e2e88ace80fb119403ec00100fb2bac03ec71900fb1c4c03ec42900fb088c03ec02700fb01f412dc25b04cf1744567425b88ae096e145825b831a0bf203ec15500fb17445674027804e01f603e815595b6055622b807080fb1744567402795d6009e576802784b6009e013807d8ba22b3a013caeb004f088c013cadb004f115c013c28b004f0a3c013c18d004f0844013cae5004f1ab4013c843004f01fc013c51b004f145c013cad1004f2b34013c33f004f0d2c013c343004f041c013c24f004f07b4013c0d3004f00bc013c229004f03c4013c121004f2b64013c279004f2b84013c237004f0554013c209004f0f84013cacf004f009c03ec8ef00fb171403ec7c900fb01f4133c3f904cf02640db425b8446096e0c4825b84b6099e22b828a84b7174456740018002096e56d825b8ba22b3a0d0c46504b5000600081a1958a2b92000c457000310a4000c1a100031194000c26700030944000c00104df2b44137c5c9159d099e5768267892e2bba0b4c51502d1068657681a18342099e5698267843e099e22b826788be099e133826f85160f5a127c08d049f093c568426795da099e22b826788be099e0d0826795a6099e10f826795ca099e4eb82678e32099e3898267833e099e1088267831a099e133826f95ae09be13782bf95b20afe11782bf93fe0afe49082bf95de0afe17782bf892e0afe04a82bf85460a3a137c1a104df2b4c137caed04df115c137c45f04df087c137c29115dd099e0d0826795a6099e22b826795da099e22f8267843e099e10b8aee8343117c0d0c1a104cf2b5c133c21304cf2bb4133c45704cf2bbc10bc49708a5068622f81a195da06864eb81a18e32068638481a18e26068610b81a188c2068210bc45f042f2bb410bc9d7042f1c6410bc709042f1c4c10bc2670343115c0d0cae5034324f40d0c26f03430a3c0d0c28d034308840d0c21f0343085c0d0c3f503432b3c0d0c305034302540d0c1a10d6909be24b8aee84cf2bb4133c45704cf275c133c71904cf1c24133c71304cf2b3c133c5c904cf2b44133c26f04cf2b8c133c34504cf0694133cacd04cf1394133cae504cf24f4133c267057f079c15fc6d3057f109c15fc305057f194c15fc0df08cd09be22f826f95da09be22b826f8e3609be38c826f8e1209be15f826f85ea09be109826f843e09be110826f959e09be5b4826f95ca09be421826f85e609be137835485eb0a2c13342bf842e097a137c26f057f15f41f2426f824a09be31b840c83432b4c0d0c1a104df0d5c137c2f504df09bc15fcae5057f0c1415fc583057f26b415fc415057f0fd415fc3cd057f082c15fc739057f2bbc15fc095057f184415fc0e5057f0d9c15f446395da118e0f384638482118e212846688bf1744567425b95ca096e421825a88bb24ec1aa400186960002139c97b15c904b6139812c8033006469242778032348a056c0ad04ed115e0718ace8233183408ccacd0233046422bc60915a90d2e1a58aec81c7174c071c0e315b504ae4b9812a82d305a4568428985122b6a0d6c1ad15a1112e4b78482821310a4084409d874602720c4c18d031111162228ad087cb10541f2c73f07c905f656c817d95b605f612a817d889605f60be828c88a3070c124444b95b2112e12a844b884a0922220c44115a510d65628ae4836b25cc0da43b19cd60ec673683b18762399a118c8c304610c76042831d863a2b8a201c5c915a110062e88ada87ef174456d43c38b922b3a1dacd7d076b02d46bf436586ca2b421b4c08d06d10ec673283b188aa0c4a1b4cacd06d3139c1b4406780c6019e03386ac86d302341b4cacd06d3145c1b44101814e04021d7c1ef075f0cc41d7ceb7075f0e541d7c1eb075f043c74041a5834a2b421d3cacd074f041c1d3c061074f01041d3c299074f023401343a195d60e86111827880fb0f7403ec07d07ed01c610f8071833e0a2a037c07100df01bc101439b911a2b3a1b6cad106db032c1b6c0d306db0d0c0574361840e2b3a13cc41304f3013c1f84271886209c67448271872e09c675c82719d0a09c61ca82719d6e09c613882799d02)) (q (ReplayFast.packedGroup 6 0x2b4c17ec20f088102b605682f580fa32f210ecad5043b17dc10e42ed95da0bb617682f595b20bd62128aee856f0adc17ac48115990bb621a82ed95d60bb610d82ed95ae0bb6176821c813f0ac404fc2ab013f027c07842ed886a0bb657582ed95aa0bb611282ed8bee2b4a172c20715c90b5e23082d78f2e0a32139cad504e717b41a3426f9dee09be1188ef884d7166456c426787a60fca12dcd4504b705b469a42599cbe096673982599cea0966732825988aa3962103c225040f2b3c103c221040f081c56a4257860e2bb2127c26b05c1081e56982079282081e36982078bee081a119c093066d084622c8aee83f3145c57141f79d6607de1408eb083cf2b4c0f3c5f703cf2bac0f3c93d03cf1b4c0f3c45b03cf0f340f3c969026904fe0c6813f870e04fa0f0c20b03c308dc0f0ca2107e107660c681d98daa0a2a0e5ce5503970e540e5ce711d09069621283ee83132b640c4cdd903130ce41df4139880a04e65b8840e806301f401840c584ba031609c8ad681772b6405dc22f017702ec2334031877a00c65758031806203164468ace80630ef4018c1f7006300c4062cad3018b2b94062caeb018b24f4062cac5058100c60e58031831a00c60d28031818a00c656d8031877a00c6575803183b200c60f0803183ee00c60cf803195ca00c60fc8031831200c65778031892e00c614480318062079e14781e795b2079e23081e78ef6079e0f382118c0e084610282118c0a08462338211959a08460728211835a08465718211958a0b320f3c18d03cf2b440f3caeb03cf079c108cac50581079e57581e7925e079e5c681e7810604d20e5c0c503972b6c0e5c1d903970a2c0e5c49715dd06962e48ace80632b6c018c49700630a24018c2170061062656d818993fe06265778189842e2b5a093c88d0581038e07480e381ca1042062c5d1159d02ee05d841a80e701cc12040098012049a059c35d066d01c60388ada8137095c04dc34b15a10026004843680e711e41f840679cce019e22a8e64804f0d54013c0d705c50006000802795d6009e013806795da019e24d806795b6019e2e88ace804f038c013cad1004f009c033cae300cf10a4033c1ed00cf0004033caeb00cf079c033cadb00cf0884033c0e300cf2b44033c07d00cf0a2c033c18d00cf009c033cae300cf1c64033c71300cf019c039c07d00e7009c039cae300e7038c039c00100e72bac039c1e700e72b6c039c22100e710a4039c073013709e404dc1cb01372b4404dc09901371c2404dc71301372bb404dc165013711ec04dcb450137096404dc0cb0137033c04dc2d7013702cc1a9407381c601ce568807383ce01ce56d807380fa01ce000807395d601ce1108073851601ce0c68073813201ce0ab807395ca01ce0628073804e01ce57180738e3201ce38480738e2601ce2148073831201ce1c3807395c201ce0f6807380ce01ce5678073842201ce0d28073819601ce0678073959a01ce0458073812601ce273807382ca01ce1208073908a01ce119807380b201ce56c807384b201ce18b807381e201ce2cc807380e6026e086809b87ba026e04d80f284230d14576418987ce0626567818995a60626568818989ca06265668189811a06260d68aec818b03140c4c2370313038c0c4cad10313009c0c4cae3031300040c4caeb03131c240c4c713031310a40c4c18904232b4c108cb7304232494108c1fb04232b6c108c22104230264108c27904230844127cb13049f2bbc231421181c608465688211804e0846571821180fa084638c82118e26084621482118396084623d821195b208462328211826a08461d48aec83f7174456741ed88ca11ea0f3c5d1159d06260c481e78ba22b3a0e5cad103970bb40e5c33d03970d040e5c08b06c9062611b818988520626000818995d60626111818987e20626105818987420626062818981c60626013818995c6062603e81898e32062638481898e26062656d818982ae06260aa8189813206260c481cb8816072e12e8aee83130a2c0c4c18d03132b440c4c0db0313072c0c4c18903cf04d40f3cad903cf0bb40f3c34515d9072e232847a82cb2bb40b2c1e702cb2d1424240e38b922b3a04cc07d01331ef403fc461051d01ee56d807b84420a2a013c001004f2bac013caed004f009c03dc49b00f72b6c03dc5d1159d009e00080278e32009e38980278852009e03d802787de009e1288027959e009e575802784ce009e03e80278ba2009e1478027804e01fe03f809986b6026623c8aee804f2bb4013c5c9004f2b44013c345004f09cc013407f80fa01fe2e8807f851601fe0c6807f95d601fe03f809987e2026611b8099968202661038ae080ff174403fc07d00ff0a3c03fc47915dd01f60718ace80f72bb403dc00100f71c6403dc42900f701ec03ec3a900fb01f403fc45700ff2bb403fc16500ff2bac03fc26700ff01fc04cc29d0133061c04ccacf0133172404ccad10133032c04cc34301330cfc04c41658ba22b3a04ccae501330e7c04cc3a501332bac04cc29d0133063404cc1870133060c04cc1ed01332b3c04ccad301332bac04cc5c90133072c04cc0d301332b8404cc02f013303c404cc279013308dc04cc37b01330f9c04cc0f5013300fc0b2407f95da01fe569807f95d601fe133807f849e01fe566807f80fe026604980998116) (q (ReplayFast.packedGroup 6 0x76110801d95a6007656b801d803a0116031804580b60116113804580c201164bd80458bee011636980458d5a011635980458e2201160bc804584820116161804580d201161f680458406011603a8045875a01160bb804581f6011605b8045835e01161468045808a06aa0bccad302f31b4c0bcc06302f3026c0bcc2e102f303bc0bcc57f0885007600e8179812205e62a4817980fa032a0bacc7b02eb02c4135401d80fa0072096cae1025b2b4c096cacd025b1024096c3e7025b110c096c429025b24cc096c807025b05e4096c3f9025b27c4096c2a1025b09b40ba403592ce00d64b98035936e00d64d983cc803b025400ecaed003b0d1400ece91003b3ddc00ecac5003b3d9400ecaeb003b2bbc00ec495003b07c400ec30f003b0c3400ec5d1003b2b6c00ec2ff003b089400ecad3003b086c00ecad7003b0c0400ec303003b088400ecd97003b36c400ec207003b399c00ecae1003b344400ecc69003b154c00ec545003b09bc00ecf05003b384400ec549003b024400ec28d003b063400ec287003b007401acd45006b17dc01ac035025b1dec023c6b5008f1994023c57f088500d60098035815a00d600c803585ea00d61548035810a00d60fb80359a0a00d668f80359a7e00d664a8035835200d613f8035839a00d668080359a3600d669d8035832e00d66c780359b5200d61e0803586e600d60eb803586fe00d619680359b1600d66d2803586de00d60ea8035825200d67228035885e00d656c80359bb600d6058803586da00d61c4803580f200d60868035856200d60918035827600d607980359cba00d67218035838e00d61c880359ce600d672c803584fa00d621880359d1200d67a380359cde00d61958035872e00d674280359b0e00d675c8035872a00d66d080359d6e00d61b58035853600d6198803583a200d67848035825a00d608f80359e0e00d672080358692077200ec2ff003b025400ec5d1003b2b6c00ecac5003b2bac00ec225003b081c00ecae1003b086c00ecad7003b026c00ecaed003b0cfc00ec549003b024400ec0d3003b2bbc00ec495003b0a3400ec18d003b0a1c00ec343003b0d1400ec221003b2b4c00ec54d003b060c00ec203003b07f400ec047003b00d400ec5f7003b05f400ec843003b154c00ec54d003b024400ec5c5003b15fc00ec5cf003905f6421817d8b8a05f62bf817d8b9e0b5200ecaeb003b2bb400ec495003b0a3400ec18d003b2b8400ecad3003b2b3400ec3e7003b0fa400ec933003b0bdc00ec3f9003b0a8400ec175003b09b400ec9f1003b00740bec40902fb10a40bc401d851a007656d801d834600760cd801d8dc60076374801d849200760be801c85ab2bb416ac34505ab026c16acad305ab1c2c16ac3e705ab0fa416ac93305ab0bdc16ac6a705c1060e5768183892a060e1f6818387a6060e1f7818381e2060e0c18022850f2b4c143c967050f25cc143c9b3050f083c143c57f07d502562e8809595b6025617f8095812a0a1e05f8287850e0b5603e828c850f2bac143c18d050f2cbc143c25f15a502fe57680bf892e2bba04ac843012b174404acadb012b0bfc04acb39012b089404acad3012b02fc04ac063012b089c04ac97b012b1b4c04ac5f7012b1acc04ac07d012b15fc04ac2d5012b110404ac933012b025418440bf8ba202fe56d80bf85fe02fe59c80bf844a02fe10d80bf95ae02fe57680bf840e02fe57080bf8a9202fe2a980bf8a8a02fe2a680bf80fa02fe42180bf812202fe06580bf81a602fe05f828781360a1e1a18287867e0a1e08c828795de0a1e011828781e20a1e1e982878b020a1e0fe8287869e23c2011cacd0047009401140bf95a602fe42180bf812202fe14680bf819602fe0c680bf813602fe2c080bf8afe02fe47880bf87ce02fe05f828788860a1e118828792660a1e4b3828787fe0a1e143830885930b8c164c3550593035c16442ff8ba20bfe17f830795b60c1e5768307892e2bba17fc07d051d06c644481b1912206c60d88ae085fb0c6c5694069848201a603482c282ef2bbc0bbc21d02ef2b640bbc24702ef09140bbc17705fb00f417ec66105fb19b417ec0f505fb111c17ec3d105fb08441f040f98c1603e62f980f8839707dc0e5ce5f0397396c0e5ce7503973a240e5c397039705140e5c3310397010c0e5ceb70397019c0e540b3816607fa01dc97500750a9e44382a6856f39ac126c1f7049909de056827785ea09de1548277810a09de0fb82779a0a09de68f82779a7209de19682779b1609de6d2827786de09de0d4827784fe09de0e682779a0209de68d82779a6a09de19582779b0e09de6d0827786d609de0e98277824609de721827795b209de6ed8277816209de1c0827780f209de08f8277827609de7208277838e09de72d827785e209de7378277831e09de7458277833209de0a28277823609de0d982779cd6093674383ae814b2b64052c0a5048d073e17f8ad2812f0c0c04bc09715ad04c61268ae080270064009c1cf0027004c098c33915b1004e00c8013839e004e009813182da351200cc0ad00330064098cd0502630adc098cad7026309dc098c1311a210ade05682b780320ade68282b784ee0ade1808d1285530aa415bc3b515a9021618e808595c2021604282b7856e2b8a0e7cd3d039d03064eb83e2817f030405fc0bf05fb) (ReplayFast.packedGroup 6 0x2b9204fc0b901d9015e02b8e7a8043397c010ce730043396c010ce6f00433a2c010c3990043072c010c24d004339ec010ce6b0043008404fc09f1ca9043614d810d83ba0be2076c24501db00f412340e182f2038619580e1832603866a280e182da0bc205dce8b0175031656b80c586e203ca05dc145049902ae63c80ab814202ae0ba843e81530e4c096409582460252051cd2d01470a7c69540a198f602860808c7880bf0cac0bc403580f204ea011c11f02ed007600e80238a92008e2a980238a8a008e04880239086008e01a8023958a008e565802395d6008e576802395b6008e57780238936008e230802384aa008e12e802395b2008e56b80238dc6008e050802380fa008e2c080238afe008e2bb802384ea008e16d80238416008e070802380be008e11280238516008e0c68023833e008e051802381e6008e05d80238c0e008e01180a980ea02a60f080a995c202a63e283dc81472b64051caeb01470434051c0a3015302a4055c3bb0157008c055c60701570814055c22f01570f6c055c41b0157018c055c10101a502a610580a995d602a603a80a983c20f7a02fc03500bf2b2c02fcadb00bf007402fcaef00bf095402fcad900bf118402fc25d00bf15dc02fc2db00bf09d402fc0e100bf15fc02fc0a100bf2b5c02fcad300bf184402fc1b500bf017c054c6d3015317dc054c6b501531994221405f806a017e565805f95b6017e00e805f95de017e12a805f95b2017e230805f84ba017e2bb805f85b6017e13a805f81c2017e56b805f95a6017e308805f836a017e30a805f8c32017e576805f8122017e2a4805f8a9a017e566805f80fa017e0d6805f8b9e017e2e2805f91d2017e2bf805f8142017e371805f9086017e2a9805f8a8a017e02f80a9845602a606980a9867e02a61a180a9815202ae2cc80ab828e02ae20d80ab8d0a0b82054cacd0153017c054c0d301532b4c054caed01532b64054c6e3015303cc054c10d01530404054c2bf0153106c054c0ed0153083c054c60101531b4c22140a1806a028656580a195b6028600e80a195de028612a80a18ef62b6201ac843006b007401ac54d006b2b3401ac553006b151401ac1d1006b028401ac063006b089c01ac061006b00d4054c97b01530734054cad301532bbc054cb3b015301f4054c581015302a4055c0c501572bac055c2250157076416440a9914e02a647880a981520b82050c1d10143210c050c01d01431524050c55301431514050c09101432bbc050c265014307dc050c25501430974050cad901432b5c050c6e3014301f4050c581014315dc050c0cb0143034c050c3190143026c050c8f101430284055c0f301571664055c0ab050907de2e88ada83a300740e8c78503a31dec0e8cadb03a32b640e8c25515dd073636982bc83130aa40c44085810a0ec20d9c2f5039906be0fb827083570aa40e8404383ee010a00fc2f5003f021400fc1f7003d0476154811d85ea0476042811c82770bd409d400b810a002a0d1c0850625066e0fb82c681ff0aa407fc2f501fd063e04281b2830702141bf417d8552063a009c01302fb0aa41e041798552361a0bbc0851c8104b60fb8eb48033006469e40ad815a341a095c0191a7d03ee1548d8a817f0aa46c74095810a390a040c0851c89016e0fb8eb680a707dc75c4045815a3412011c42900470ef4204401d803a008e011804595d6011601a8045808a014e05f805380fa014e2bf80538ba2014e029828c808b2bb4022c04500b72d545774053831a014e597805395a6014e49e82fc80470074011c02300a7018c029c22700a725ec029c03500a7014c02dc22500b72b4c02dc6d300b717dc02dc6ad00b71dec02dcaed00b72b6402dc42515dd014e01a805395da014e24d8044808f39bc023ce55008f3a2c15b404580fa01162e8828e806b174456d40238a92008e0488023804600d603e80ca8047008c01ac97b006b007401acaed006b2bbc01ac425006b2b6401ac77b006b00d4022c095008b2b5c022c401008b0894022cad3008b17dc022c6d3008d00d603e804480470074011c55300471514011c54900471534011c05b00470204011cacb00472b6c011caef00472bb4011c2250047086c011c22100471094011cad700470bb4011cad900471b8c011c71100471c54011c035004701f4011cacb00472b6c011c21b00472bb4011c2210047081c011c22500472b5c011c05300470d0c011cac500472ce4011cae100470d14011c09b0047210c011c0910047034c011c28d00470634011c02301f703c407dc10d01f703cc07dc57f0259020603e808180b6020600e808195da0206421808195de02062e8808195b60206112808195a602065aa8081851a02060c6808181f6020649e80818afe020207dc84301f72bbc07dc01d01f72bb407dcb5501f7153407dc05b01f7174407dc28d01f7063407dc54901f7024407dc0d301f72b6c07dc22501f7081c07dcae101f7014c07dc34301f7112407dc57f01f7020407dc23701f7008c07dc0f1016f0c941334023830a008a040c3550103020405bc12b07d5025610d841c80eb12241ad405b80fa01165778045808a016e24c805b8ba20a3a022c5d115b5007604a801d8ba2007656d801d85fe00762a6801d959a0076421801d958a0076577801d95d60076576801d892a0076112801d8436))))) (q (q (q (ReplayFast.packedGroup 6 0x105c04ec44d013b040404ecf05008d020e04d8083868a0b82010cad500432bb4010cacf004307ac010cae300431004010c21f00430084041c2a501072b34041c13701072b94041c34501070eac041c88d010701f4041c5d101070554041c5c90107173c041c5c50107048c041c1d901070794041c157010707dc041cae10107020c04ec119013b053c04ec14d013b050404ec169013b024c04ec2fb013b0274056cb75015b0904056c251015b1acc056c077015b018c056c0f7015b033c056c059015b03c4056c2ad015b04c4056c04f015b0de4056c47d15dd0276572809d83260276332809c81072b54041caed010704dc041cae301072b94041c02101070d14041cacf01071004041c3ab0107087c041c07d01070764041c1f701072b84041c5d10107055c041c5c901070794041c1e30107024c041c083015b0e1c056c241015b2bbc056c479015b108c20f409d836e027609a809d907a0d52041cad501072bb4041c13701072b8c041cae501070084041c34501072b3c041c1eb01071004041c3ab0107087c041c07d01070764041c1f70107399c041c5d101073844041c157010707a4041c1f5010736c4041cd990107004c041c22d01073764041c3c50107060c041c33901070554041cd4501070064041cda901070dcc041c38b01070204041c42f01070c0c041cc69010706a4041c17501072234041c1e30107024c041c09101072b84041c09d01071724041c1e501070a94041cacd01073d1c041cf6301073ddc041c24101070944041c077010710e4041cd01010702b4041cd3901070704041cda501070dbc041c38901070254041c1790107344c041cd1b01070624041c02301072bbc041c1f1010711f4041c30f01073cf4041c30d01070ecc041cf05010505e649e817983ba1052041ce670107397c041ce730107043c041ce5b0329008656a802195c60086567802195ca00865768021877a0086214802182f200865708021874e00862008021843e008609b80218ba200860aa80218042020e08c808383b6020a010cacf00432b54010caed004307ac010c3bd004310a4010c3c900432b94010c88d00430d7c010c92f004324f4010c191004305e4010c3cb00431744010ce1100432b54010caed00431004010c21f00432bbc010c07d00430a44010cdd900430494010cdb100433664010c1cd0043344c010c0450043028c010cd39004304dc010c15500433514010c1c100433694010c36f00430e24010c0950043399c010c01300430f14010c183004302fc010cda900430dcc010c38b00430204010c42f00433d1c010cae500430414010cf63004307c4010c30f00433ddc010c30d00430ecc010c1230043069c010c19d00431724010c303004331a4010c1a9004305d4010cd010043346c010c1890043008c010cf050043396c010ce670043397c010ce730043043c010cae100433a4c010cae300432b54010c021042b022c0cac44d032900860b78021888a00860178021889a00820b4c169042b0764104408395b6020e56a808395da020e09b808380fa020e091808382ae020e0b48083831a020e04182098d5a08265ba86b283df145c0f7c0f90d6507ae0f581ef95aa07be56b81ef842a07be57681ef80fa07be0928aee83d71744567418f867e09a2042c18f0109077e35681df8d62077e063822e832b011c0ca41c780ea071e1f881c784122b82096c12d15a502de05b8aea83372b8c0cdc843049d04be11b812f927a104a096c4470719049e0938aea8257016c095c12d02573c24095c23b015302a4095c12f0255065e194842a832b03c40cac44d038d04b60cd82c48257077c09640bf825602fa00cc019032905260958194815b02b46904045808a347a09dc13b0291014e0f7805280b707ac02d40bf832e02fa0cac32f017d03ee0ca80fa83830cb407d41b3838206ca080cad102030404068422b8852118a059c0b315a9068656481a0844f089c572404380862b4a00bc01715a5085e19a8ad4834b125c0d24125842e2b6a012c125159d00460128010817302e4576407580ea2baa09cc13915a905962148164844f24bc113c97306a9074645682ea808f2b84023ce67008f0ac402340579b42015e68d81d0808724cc021c60307cd0086021802180ae0082103ce73040f096473340178da6005a094c39700a502060948080817739ac05d41f795ca07de422845c824b2da40924137826e2bb201acd45006b062401ac1ab006b02c401a41dd8286077627281dd824a077639f8652826f04dc0eec49715dd05160a982f0821f0e64087c145021f043c74441c795c6071e74981c683a334d402f41938d62064e5af86b481e7229c079c8ad01e504de1fb8ace820b10cc082c105026d04d64908135925e04d607c81348227064c572401b95aa006e089801b8792078a008c01b002102ae23680aa839b33e40e6c00919ed072e13f81b2838f0b640e54035806a071a0c9caed03272b1c0c9caeb0327126c0c9cacb15b505e61538aea82e305c407a4177813623c2001c44d0007000c1374175836605d613f8175838205d664a8175889e01e20a9c13b038d0076048801d8a9a00762a4801d959a007600e815395c6054e576815380fa06b20a3c04102a5048e03e81238ba20a2a08fc45115b103b60c680ed8db60a3205cc23f01732d4c161401d803a) (ReplayFast.packedGroup 6 0x8656a802195da008609b8021801200865758021877a00860f68021802a00860468021959a00860458021801a008656780218ba2008656d8021844200860a18021809600860c68021879e00865708021804200e6024803984f200e60908039846e0aba010cacf004304dc010cad500430024010caeb00431744010cadb00430884010caed00430ef4010c1ed0043012c010c18d00430034010c02100730d1401cc0150073022c01cc0930073050c01cc5c9007301f401cc0f1007300e4027c063009f033c027c059048100e6104803995b200e61488aee80432bb4010c34500432b54010c13700430024010caeb00430ef412b401595da005656a8015801200565758015877a005603e8015959e00562e48015826e005602580158ba2005656d8015844200560068015828600560ab801580420056571801583fe005605a801583c600560c28015813200560c6801595ca005600a8039859a00e64bd8039838e00e64998039825e00e60f0803983e600e6027803985a200e601c843a8043078c010c185004307fc010c18d00430d14010c44500430084039c0cb00e708a4039c46500e7018c03d402595c6009605a802583e60096168802595ae009617b8025804a01ce0e882e8801b2b54006c009001b2bac006c137001b0034039c04b159d0036569800d95aa0036576800d80120036575800d844600361de800d854a0036566800d826e00360c6800d959e0036572800d80e60036571800d8a2e003600a800d859a00364bd800d908600360e3800d95de003606b800d80fa003609b800d80120036575800d95aa0036111800d8ba200360ab800d80e20036576800d877a0036152800d959a0036006808388f2020e56c80838412020e07c808381ce020e041824080e70024039caeb00e72b54039cad300e7088c039c13700e72bb4039c3bd00e72b3c039c5d100e701f4039c1ed00e704fc039c34500e7055c039caef00e501ee1048ad880e32b54038c13700e307ec0aa404b80fa012e2e8807a80730b7c01cc3430073146c01cc06300730b7c01cc0d300730cfc15940338bf200ce28b8208805f1dfc017c51b03bd00ae025802b889a011a010c13704a1005e2d886ac8013002400bcad3002f2b9400bc93d002f2b5400bcaed002f01f400bcacf002f172400bc01700432b34010c08d004306b4010cae300431b4c00a4017959e005e004801795a6005e5728017927a005a00acae5002b210c00ac97b06a90046232825080132b54004c13700132b3c004c00900232b64008caef001b01f4006c5d1001b2b6c006c21f05110026567800995aa0026004800d8802003610f800d854a0036566800d80fa0036010800d8a2e0036572800d92f60036004800d90860036567800d83d60036446800d95aa0036576800d826e00362e8800d8b9200362e7800d8b8a003656d800d80e2003610f800d813200360ec800d844e00360a5800d859a0036490800d845e0036359800d83de0036577800d82320036073800d93120036072800d930e0036092800d852200360f4800d83c60036041800d816a003617d800d84a2003620b800d95e600362cb800d8b2a00362c7800d819e0036062800d85ce0036456819a801301f4004cacf001310a4004c1eb00132b54004caed00130ef4004caef00132b94004c0bd00132b84004c88d00130d7c004c92f001324f4004c1bd00130644004c2cf00130424004c3cb00130f24004c0210013210c004c13700131744004c15500131724004cadb0013087c004c97b00130264004c22f00130764004c12500130a44004c2cd00130274004cacd00130e9c004c08d0013041c004c041001305bc004c1330013057c004c03900130024006c363001b1034006c577001b1564006c0f3001b00cc006c2df001b0344006c6b3001b0b84006c3d9001b00bc006c0e7001b0a84006c173001b090c006c02b001b0724006c087001b0034008c015002100ce566803395de00ce2148033889200ce0bb803387fa00ce1a68033846200ce01980a38216028e150802a813b2b9404ecacf013b07ac04ec429013b2b5404ecaed013b0ef404ec0bd013b399c04ec5d1013b384404ecaef013b2b6c04ec21f013b0a4404ecdd9013b366404ec013013b049404ecdb1013b0f1404ec183013b0f2404ec88d013b0d7c04ec92f013b073404ec93d013b344c04ec045013b064404ec0a3013b34e404ec0bf013b36a404ec137013b055404ecd45013b070404ecda5013b0dd404ec38b013b020404ec42f013b0dbc04ec389013b025404ece5f013b39cc04ec10f013b055c04ec263013b048c04ec1a7013b067404ec021013b076404ec2cd013b08bc04ec099013b25ec04ec5c5013b173c04ec5c9013b041404ec1f1013b0c3c04ecf63013b0f2c04ec843013b3d1c04ec303013b145c04ec1ef013b1acc04ec029013b039c04ec989013b039404ec987013b046404ece89013b3ddc04ecc69013b0c3404ec1a9013b05d404ec3b3013b340404ecd1b013b062404ec023013b396c04ec083013b0274056c3fb015b0ba4056c4bd015b1f4c056c4bf015b229c056c2eb00490276733809d9cde0276577809d95c2027656a809d813a02b604580ad85f602b622680ad95e602b607e80ad855602b672a80ad9cd602b6782824c813b05bc04ec445013b04cc04ec02f013b)) (q (ReplayFast.packedGroup 6 0xce01980378a3600de5668037992a00de046803784c200de01a8037806e01ce0ff8073822e01ce0118073886601ce07a80739cb601ce7a3807380ee01ce73780739e0a01ce7bb807380b201ce12080739d1601ce1878073868601ce0948073861a01ce0788073876601ce0dd80739bb200aa01ec005007b2bac01ec3d3007b0f4401ecad5007b01c401ec221007b2bb401ec03f007b005401ec137007b0e7401ec3a3007b03d401ec03d006d0036567800d807e003656a800d803e0036038800d800a0036575800d844200360a1800d803600360068ae4800b0014039cac515c900ae733802b9cde00ae015807381e201ce0508073801e01ce08e807381fe01ce73680739d0e00e2038c00500e32b6c038cacb15c9013e002804f95962b92026c1f1009b044c13d404b9a7202fa024c03f00932b54024caed00930054024c005009304dc024c43500930ea4024c3a500930e7c024caeb00932b94024cae300932b2c024cb8900932b6c024caef00930164024c22100930354024cacd00932b3c024c04b009308cc024c037009303d4024c3d1009301241f8404b95d6012e13c804b87a6012611b804980ea01261ad8049832e0c8201fcad5007f2bb401fc005007f0ef401fcaeb007f2b14572401b95de006e56a801b800a006e00d803f826e00fe01f80498092012e03e828a80930014024cacb15c900fe01f804995aa01265768049800a012600d8049803e012609b804982a201260ac8049809601260f18049874201260498049811601260788058807f2b5401fcaed007f001401fc3bd007f2bac01fcac515c9007e002801f95aa007e569801f8036007e00f8aee8037088c00dc21f0035007e569801f95da007e024801f803e00fe026803f807e2b92026cae5009b0014026c04b009b2bac026c137009b01d4026c3d3009b0634026cad5009b0a94026cacd009b0054026c465009b2b2c026cadb009b0164026c19f009b0484026c0b3009b022c026c1bb009b078c026cad9009b0464026c071009b0824026c39d03f1007e00f804d95ca00fe002803f826e00fe565803f80fa0a2a01ec0590465007e002801f95a6007e025801f9eca007e575801f802a007e576801f95c2007e18f801f9cca007e56a801f8092007e152801f959a007e689801f826e007e0f8801f9b32007e572801f9e8e007e565801f95b6007e708801f861e007e7bb801f833e007e186801f9a8a007e027801f80b2007e038801f84a6007e09e801f959e007e634801f8126007e045801f8362007e273801f812e007e226801f81e2007e13c801f87a6007e11b801f8706007e1be801f86b6007e235801f87ba007e21c801f8372007e01e801f807e007e026801f9d26007e3e6801f8f96007e56c801f9bb2007e695801f82f6007e782801f9c9a007e082801f8156007e1e1801f8766007e64a801e80e32bac038c14f00e30a5c07b4059867e01662118240809f1194027c39d009f01dc027c2dd009f026c120404b958a2b92024cad500932bb4024c00500930ef4024caeb00932b14572401595de005656a8015800a005600a80498092012e56d804b8442012e575804b958a2b92024c00500932b2c572401b95d6006e5648ada802b04dc00ac0150037048c5674015831a0056025801595a60056024801595aa00565768015800a005609b801595ca0056562801595960056575801595b60056128801588f600561f78015831e00561108015834a00561a1801595c60056210801595b20056027801580ea00561e8801587aa00561e9801595ae00560788015816600560458015837e00560f1801581ea005656780158232005600d8015822e005600a8acc809f0124027c005009f2b94027cacb009f2b6c027c137009f2b54027c47b009f2b8c027cac5009f2bac027c221009f2e24027c18d009f012c027cad3009f2b84027c941009f0d64027c1c5009f2b34027c261009f0464027cad3009f0034567404b95ca012e025804f95c2013e576804f826e013e024804f95aa013e1f7804f8842013e0c7804f800a013e562804f9596013e575804f95b6013e111804f870e013e090804f87e2013e045804f87a2013e07b81e280970124025c13700970944025c47b0097026c025cae500972b8c025c04900972b54025c00500972b14025caeb0097088c025c2a500972b34025c97b05b9012656a804995da01260028049877a01265758049958a2b9201cc3330255009669680259a560096193817080430a0c5724015855e0056272801580660056061801587d20056225820e801b13bc006c94107cd00260f6800992f62b8a002cae5000b0024002c137000b2b54002caed000b2bac002cacf000b1744002cadb000b0884002c00d000b0054002c021000b2b8c002c08d000b2b34002c04b000b01f4002c18d000b25ec002c005004b00cc012cad9004b0a445774005804200165718005908600164bd80058012001609b800595aa0016576800595d600161de8005959e00162e8800595b600161108005801a00160a18005802a00161b4800595c2001603a8005841600160468005959a001627280058a2e001611a80058faa001604580058126001604880058096001603e800582ae001604c8005831a00162e280058b9e00160c2800580e2001609e8005807200160028024807309e401cc237055d) (ReplayFast.packedGroup 6 0x2b34004c009005f0184017c16b005f0904017c345005f0d0c017c33f005f2b8c017c08b005f0f84017c237005f028c017c02f011309e4044c22f0113077c044c0f10113022404bc41b012f018c04bc0a701a5022e56b808b95b2022e371808b81c6022e04e820480c3181c030cad700c32b64030c6e300c31044030c46700c30284030c0a307c101065628ae480770074027402795b2009e56b8027800a009e013803b95b600ee04b8040804f01f4013c011004f2b94013cad3004f0014013cad7004f2b64013c6e3004f2b3c013c059004f00ec013c08b004f009c030c0b300c30634030c22500c30a34030c06115d5022e002808b803a022e576808b809e002201dcad700772b6401dc07f0077001401dc01100771b8c01dc08b007501fe03f8099965e0b5a045c00501170074045cad701172bb4045c01101172b64045c6e301170634045c28b01170b5c045c09901171014045c42901170334045c68b01171a24045c2050117119c045c0eb0117022c05ac16505c100ee572803b8be200ee102803b807602d607182e281670044059cae50167076401340679cb6019a03fc79700fd02b60cf80ad844a0a72030cae500c32484030c09d083100c60d783b280232b94008cad900232b5c008c01100632b6c018cb890063025c056401195da004603e801195ca00460168011800a00460088031832e00c6422803195c200c60308031816a2baa016c345057100465728011802200b64218ae280232b94008cb89002300c4008c02d00232b64008cad700230014008cae5002302cc008c0bb00232b4c008c225002302f4008c18d00232b3c008c01101871744147401188c20046303801196e2004656c801195ae00463718011803a004602780118022030e17780c3813a030e10280c381ca119a05ec059051502ee2fb8004816b17dc05ac605016b2b4c05acacd016b0e1c0a340b38dc602ce57580b3858202ce20a80b3885202ce38680b393ae02ce4ff80b384ae02ce0f380b395de02ce11580b384ca02ce3cb80b385ae02ce597828e815b0104056c005015b2b44056cadb015b1e5c1694015802a2bb202fc05f088501360268ad481530694576407580b22b6a030c88d159d00c65768031892e2bba016cad9005b2b5c016cae5005b0014016c9bb005b26f4016c02d006300c4020cadb00831ddc125403195da00c624b8aee805b01f4016c005005b2b5c016cad9005b1b8c016c031005b0164016cacf005b0074016cadb005b2b94016cb85005b2b84016c237005b0a04016c119005b01d4016caed005b02a4016c405005b10a4016c0ad005b2b8c016c47b005b0e8c016c39d005b17dc016c605005b2b4c016cacd005b2cbc016c041005b0184016c299005b00b40b040ad90862b92055cb2f051902a63bd800480eb2b6403ac00500eb1dec03acacf00eb001403ac01d00eb031c03acad700eb2b6403ac6e300eb101403ac28f00eb028c03ac46100eb119c03ac16500eb210c571403180b200c65728031970a00c65708031937a00c64dd8031935a00c603e8031800a00c656c803195ca00c656d803185e600c60ab803180ea00c656980318c6a00c601880a984160a8a03ac00500eb181403ac3a700eb0b345714031927a00c603a803180622bb2051c0db0147036415140a181d20286102809d81be037204cc0590133087c56d4057888e015e56980578da6015e2fb83cc803b152400ec01d15a1010e018840e806704ec019c05700650066569801989ca0066021801880b70ccc02dc05b013302a408640978daa2b92049c05915b5023672e808d9caa023673980ba80cf39c4033ce6f00cf019c72a408b8136022e0b5824080ef0684571407380e601da043c787010f1e14041c00515a101ee0c08d4480ef0c8c10040738cce0e12038ce5f040d017e569805f8bda017e300812c80570114015c149005736a4015c37300570e2c015c0810057004c015c3c50057060c015cd3900570704015cda500570dbc015c38900570254015ce5f00570e3c015ce5b005739d4015c10f00570014015c5ff00571804015c02b076d01662e88ace809f10a4027c031027101362f6833a8003000439440498852012601883e2807f00c4202403d885200f6018803d8f0a056a01bc32302e100ce1b58033861600ce6d9803382fa00ce1808144803f08dc05b401b83862b6200ccad3003308e4096400d861e0132002caef000b2b54002caed000b01c4002c005001b2bac006c221001b013c006c00d00332b6400cc07d0521005602c801588e20902006cad5001b01c4006c005001b2bac006c221001b04dc006cacf001b003400ac18d02450036026800d9b320036024800d9a8a003619c800d803200366d4800d98d20036567800d95aa0036038800d800a0036575800d84420036027800d9c22003601f800d95da003600f800d828600367b2800d80360036688800d802a0036232800d8026003609b800d84120036006803395c200ce733803380ea00ce1e8803387a600ce1ea803395ae00ce6d88033860200ce181803386e600ce0228033835200ce1bb80339a7200ce0ba8033830600ce0e080339a0200ce6d280339a3600ce1b780339a6a00ce0ea803380be00ce04080339b4200ce217803386d600ce0e98033812a00ce72f80339ce600ce0878033807a00ce57180339d22))) (q (q (ReplayFast.packedGroup 6 0xb60cc802d9caa00b61c4802d84ee00b608d802d9cd600b604a802d834600b6033802d9d1600b6743802d80a600b67a3805a80570ee4015c42900572bbc015c42500570954015c22100572b54015cacf00570074015c22500572b4c015c21b00572b5c015c00b0057059c015c04f0057087408f4029838200a612d80fa8023346c008cd1d0023344c008c30102a5002e005801195da00460148011802200ae1de802b95aa00ae026802b8dc600ae01f802b803a2b3a008caef00231264008c01100572b4c015c225005701f4017401180520046577801187a2004624c801195da0046212801184060046035801180ba0046032801184220046005801195ca00460268011802200ae110802b8da6012a008cad500232b3c008c5f7002100a6577802987a200a624c802995da00a62128029840600a603680299c9a00a6037802999ee00a67a3802980ba00a60328029842200a60fe8029801600a657280299eee00a62198029801a00a608a80299bb600a6028802980fa00a60178029844200a61128029843600a61728029959e00a6634802995aa00a66cb802995a600a668880299b6200a67338029860600a60d48029803a00a6009802981da00a60228029878a00a6139802980be00a65688029992a00a6058802980b200a60e5802980f200a67088029851a00a6680802982a600a60c180299a3600a613e802981c200a621680299a7600a607d80299b4e00a66d08029817e00a66d5802986ea00a61b7802986d600a61c58029871200a61c08029810200a604a8029804600a603880299caa00a603380299cd600a674580299d0e00a60298029805600a61f78029848200a6149802988ca00a6016802995c600a6748802987c200a60218029888e00a67b28029805200c6018830c8057376c015c1a90057072c015cd010057346c015c0b1005701e4015c153005709f4015c0e100573684015c36b00570e04015c02300572bbc015c42500570034015c3bb0057101c015c03f00570124015cf650057047c015c2bb00571804015c30d005701ec015c05500573c14015c2b50055017e2e48ace80970fc4025c93d0095014657780518932014656b80518436014603e802e809b2b5c026caef009b1264026c21b009b01f4017400b95ca002e576800b80ca002e02e800b95de002e219800b87a2002e24c800b822a002e020800b95b2002e12a800b884a002e101800b80de002e108800b80d6002e036800b99ee002e005804d80fa00ba025c3ef00971194025cac505dd002e576800b95de002e56c800b884a002e24c800b8442002e112800b95aa002e569800b8016012e203804b927a012e1f7804b8482012e232804a808724f4021c02d008701f4021404b8f16012e369804b95a2012e01683e0801731a4005cacf0017086c005cad700170c0c005c1a900170884005cd970017004c005cddb001736c4005c3c500170894005cd1100170114005c2e50017399c005cad300172b54005ce4d00173d1c005caef00171264005cad900170954005caed00171094005c1fd00173ddc005c00d00173d94005c30d00170ecc005c00b00973514025c08700971e2c025c6d300970524025ce1100972b44025cc95009736a4025c183009702c4025c1cb00970dcc025c42d009701e4025cd0100970e2c025c1530097346c025c081009709f4025c0e1009734ec025ce5d009703ec025cda700973684025ce7300970dbc025c36b0097043c025c389009700d4025c0950097008c025ce550097019c025ce6b00973a2c025ce870097014c025cf0500970234025c03900973be4025c1a30097232c025c8d10097046c025c199009705f4025c2f1009734b4025cd2b009719ac025c65b009719b4025c35100bd002e726800b8442002e56a800b85ca002e733800b95c2002e10d800b9b62002e56b800b844a002e688800b95a6002e576800b95b2002e212800b8932002e026800b8096002e05c800b8206002e1d4800b8852002e571800b9086002a025c051009501363c58ad080972bb4025cad900971094025c25500970164025c02d00970d0c025c34500972b8c025c00b009710a4025c3ef009702dc025c0f100970b2c025c17f009701f4146400b80b2002e708800b9bb6002e6cb800b808a002e56c800b82da002e69c800b98d2002e567800b8606002e0d4800b8162002e03c800b8366002e680800b9a36002e69a800b81f6002e6d2800b86de002e1c4800b812a002e72c800b9cde002e025800b9b52002e1b9800b8716002e040800b9e0a002e009800b878a002e005804d885a013656a804d803a01360268061836a0186184806180c201fe046807f804601fe1c0807f86d601fe6d0807f81c201fe0a9807f878e3252030c8e31df1010e07683e080831dec020c77f010500fe214803e8077009c147402f80b20a3a00dc6ef0035009e12e802784aa0002010c429008500265628009927a0082000c00900030014000cad700032b64000c6e300031dec000cacf00030074000c0010621004600e821680130014004c5f7001304dc004c00500132dc4004c0270013024c004c07d00130044004cae500132b4c004c00500132b5c004cad900131b8c004caed001301fc004c05900132b3c004c04100132bac004c0ad00130894004c28f0013181c004c60500130764004c03b0013) (ReplayFast.packedGroup 6 0x1cc008c11f0023013c008c01d159d000e000800380c6000e0028003800e000e0048003801e000e2fb800388ca000e14a80038412000e56c800395da000e5778003884a000e12080038852000e56d800380fa000e01d80038006004649b8011824e2b3a007c001001f001c007c187001f01f4007cadb001f0054146400988ca00265768009800a0026004800f875201da004c08706290006000800980b22b6a000c07d0003004c000cae500030054000c0ed00030044000c0cb0003003c000c24100030244000caed0003001c000c46500030024000cac500030c14000c001002f010400bcad9002f10945774001927a0006002800195da000600b80018002023a008c01300232bb4008cae5002324f4008c00f00230904008c00700231194008c00500230024008cac500230c14008c5f700231e2c008c0110033005c00cc0010033109457740178bee005e10980178432005e21e80178c02030200ac02715dd004e0178013804e2bba007cae5001f2bb4007c059001f2b6c007c00b001f2b140074011800a00460488011819600463c58016801f10a4007c93d001f0e6c16040078586001e5768007800e003e56c800f884a2bba003caed000f0014003c251000f2b3c003c01d000f17dc003400b80fa002a006c07d0017126c005c00300170164005c03b15dd001e024800796f60082001c21b00072b3c001c003000f0004003c5c915a1000e57780038436000e56b8003959e000e1108003844a000e569800395aa000e00e80038936000e12a8003884a000e01280038006001e00580078482001e05480078222001e0b18007800e003602c800d95aa00362fb800d83160036188800d851a0036020809e800f2b3c003c5c915a1000e110800395aa000e112800395a6000e2fb8003804a000e577800384aa000e7828003959e000e00e80039b2e000e17280039cce000e570800398d2000e10d80039b62000e56b80038936000e00580038526000e054800395c6000e748800380b2000e00d8003881e000e188800395ca000e74880039c22000e56980038602000e6888003808a000e6a280038292000e6d4800386e6000e02080039bb6000e1c580038102000e3c58003992a000e18180038352000e0e580039a02000e56880038162000e03c80038022000e69d80038052000e0a9800384fa000e07080039b4e000e1b780038712000e04a800380e2000e6d0800386d6000e01a80038046000e03380039d16000e09480038026000e0eb80038306000e2178003821e000e5778003884a000e12080038686000e232800395c6000e04d80038bee000e00680038da6000e42180038056000e00180078cfe001e003800f85c2003e1ec800f8596003e077800f8192003e00a800f803e0f32001cad300071b4c001c30100070c0c001c0790007054c001cd4500073444001cd2d000708f4001c2f1000705f4001c1990007046c001c08500073a1c001c003001f145c007c00f0071000e7bb800395a6000e36980038056000e7b28003861a000e7a380039a8a000e18080038606000e68880038766000e79f80039e7a000e4c580038032000e0078002800f1984003400395a6000e36980038bee000e01580039eca000e18680039e8e000e1d980039e7e000e79e80039316000e221800389da000e4c88003805a000e02d8003841a000e4f28002805b2b4c016c6d3005b3d1c016c02b005b3d94016c30d005b016c016c3b3005b3bdc016cef9005b3cfc016cf3d005b2344016c8cb005b266c0e7400f80f2003e0a9800f85e2003e0be800f8332003e08d800f8346003e08e800f8562003e00780148057289412f401b95a6006e180801b9a22006e022801b9a8a006e0a4801b9b52006e009801b86e6006e0eb801b9c22006e0c1801b95de006e212801b8482006e7bb801b801a006e181801b8352006e733801b95c2006e371801b803600ae372802b857600ae08f802b9bb600ae1c5802b810200ae217802b80fa00ae146802b831a00ae2e4802b95a200ae64a802b816200ae1a1802b814a00ae057802b839600ae03c802b889a00ae158802b9a0200ae0a9802b802200ae72e802b84fa00ae070802b9a7600ae014802b9ce600ae6d3802b9b4200ae572802b9e8e00ae087802b86de00ae1b5802b871200ae01a802b812a00ae011802b9cb200ae72a802b80ce00ae023802b9cd600ae745802b9d0e00ae094802b800e00ae696802b85e200ae0be802b833200ae08d802b834600ae02d802b861a00ae7b2802b958a097a003cad3000f00dc003c66d000f001c02b402595de0096212802584aa00967828025801a009663480258436009656b8025959e009618180258352009611080259b2e00960098025844a00965698025860200966888025808a009656a8025803a009617280259cce009657080259b6200962148025877200961dd8025880e00967b28025805600966a28025809e009610e8025807a00960ae80258292009600d8025857600966ed80259c2200965688025992a00967bb8025801600966d48025814a00960578025878a00960c18025816200960e58025861a0096012802d86e600b6226802d856200b603c802d9a7200b61c5802d885a00b60a9802d806600b60e0802d810200b6178802d835600b66d2802d9cba00b60be802d804600b61b7802d9ce6)) (q (ReplayFast.packedGroup 2 0xa002c05915b50006576800180020016575800580ea0032001c027000702ac01d40018002000e5628ae48003001c000c0010007018c001c00900070014001c00f000717dc001c46500070a54001c20900072bb4001cad900072bbc001c42500070904001cadb0007009c001c069000708f4001c0030023) (q (ReplayFast.packedGroup 1 0x125c000c00b00032bac000c00300032b4c000c001000f0d14003cae3000f2b14003c07d000f03b412f4003800a000e5768003892e000e02c800380fa) (ReplayFast.packedGroup 0 0xacf0003100c000caef00032bb4000cae500030014000c0270003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000200000000010020020000000000010001000000001000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000200000000010020020000000000010001000000001000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x5000000200000000010020020000000000010001000000001000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 60, 96, 112, 161, 173, 184, 225, 252, 254] 0x5000000200000000010020020000000000010001000000001000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
