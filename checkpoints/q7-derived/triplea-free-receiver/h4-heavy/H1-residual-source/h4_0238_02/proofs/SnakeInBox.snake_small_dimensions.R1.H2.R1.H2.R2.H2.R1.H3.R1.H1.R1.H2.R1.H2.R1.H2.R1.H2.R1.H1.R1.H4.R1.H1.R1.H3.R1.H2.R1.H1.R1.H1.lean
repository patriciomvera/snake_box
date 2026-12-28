import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x117e2826c)) (leaf 0x1d62b45582b)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x720c414827) (leaf 0x1e234464851)) (.fork (leaf 0x14a23444885) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13d84a)) (leaf 0x1171b3)) (.fork (leaf 0x1be1842f81f) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c4b893) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1181ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a8c4)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b8e6)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c43782f) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a454869)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61ac31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x116a2b)) (.fork (leaf 0x16e25c49817) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2b9)) (leaf 0x1ba3346588d)) (.fork (leaf 0x10117b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(start h 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e635270)) (leaf 0x15a2944682d)) (.fork (leaf 0xf21642b849) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35469895)) (.fork (leaf 0x13222442809) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1488e0)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43584d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x133e6027c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742c851) (leaf 0x70060))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1568fc)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f21e43b859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10714b) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b452825) (leaf 0x108609264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23644c859)) (.fork (leaf 0x10f18d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16bed029c)) (leaf 0x1aa33462885)) (.fork (leaf 0x1e21c436831) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c230450891) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1438d6)) (leaf 0x1f22e45a839)) (.fork (leaf 0xde19c31827) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c234450861)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622a444829) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11b62f26e)) (leaf 0x1622b4558a5)) (.fork (leaf 0xbe15c29847) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1b635469853)) (.fork (leaf 0x12e23c43883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1478de)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3184b) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2844e895) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x130e5a4b2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10aa13) (leaf 0x5a034))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a25449885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x119802))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x126e4648a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe16c2981b) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x165ec4298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13f6774ec)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea19431845) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746c861)) (.fork (leaf 0x1b22844c897) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 36 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x139842)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642a819) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15aeae55a)) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13666527e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225c49817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x18c711620)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21a42c839) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x12c651278)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1706d95b0)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x148e8a288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd219c24829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4581b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0x1021c430841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 38 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1378be)) (leaf 0x1762ac4582b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xd20e414825) (leaf 0x10e1d1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x14fe9828c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12fe584ae)) (leaf 0x1ea2d452895)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x4c018))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1538f6)) (leaf 0x1b232462889)) (.fork (leaf 0x10c175) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x104e02262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x125643274)) (leaf 0x1e2304588af)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14c868)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744c891) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13be704de)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219431825) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x63e)) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 52] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(finish h)⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x11f637270)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21842c855) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43284d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x134e6227c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c21842c851) (leaf 0x7f07e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1181dd)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xb4561234))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x12a64d498)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23644c859)) (.fork (leaf 0x19e23c4380f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14f8ee)) (leaf 0x19e32463847)) (.fork (leaf 0x1e220438831) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x10e1a1) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x146685286)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21a433849) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc30841) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 31 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1622b45282d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1121fb))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19226444887) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x153ea053e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13e8cc)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2c851) (leaf 0x43))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2644a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1558fa)) (leaf 0x1d232444849)) (.fork (leaf 0x101177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16a2a452825) (leaf 0x106e0640a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x128649490)) (leaf 0x1822c454891)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c236464899)) (.fork (leaf 0x15a2744680d) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x168eca29a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21b434851) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1822844c891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x141e7c284)) (leaf 0x1722d454899)) (.fork (leaf 0xde1a433863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237450861)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x112a23)) (.fork (leaf 0x1622a452829) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12263d272)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf21842c819) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c4688b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1de1c43786b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x18ff1862e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b886))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ce2a453887) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d653278)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfe1842f84f) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21a432829) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ce38c51863)) (.fork (leaf 0x17627c4d81b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0x14621441803) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 32 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118e2a26c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xea15429845) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xd20e414827) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3105209411822042804) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434849) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12f65727a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17aeee2a4)) (leaf 0x1d232463889)) (.fork (leaf 0x108175) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x124e42274)) (leaf 0x1822c4578ad)) (.fork (leaf 0x109159) (leaf 0x1fe3ec6f87f))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a23445885) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x161ebc296)) (leaf 0x20230458841)) (.fork (leaf 0x1de1c43784f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f899) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1a432863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16e25c43817) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2bd)) (leaf 0x1da344668c5)) (.fork (leaf 0x104a07) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(start h 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x11ee36270)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf21642b819) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15222442809) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13466127c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c21842e851) (leaf 0xf3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x188f0a2ac)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f21e43a869) (leaf 0x11a884))) (.fork (.fork (leaf 0xda14426845) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d452885) (leaf 0x108e0a412)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x129e4c496)) (leaf 0x1121b1)) (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f236464859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x16ced229c)) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x145683286)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xce18c23827) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc38841) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11c63126e)) (leaf 0x1622b45288d)) (.fork (leaf 0xae14c23817) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c69853)) (.fork (leaf 0x18e29c47887) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15369f28e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13165b4b4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2e851) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x181efc5f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x16a2a452885) (leaf 0x106605408)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13b8c6)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf616c2981b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2344280d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14d8ea)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437851) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1428d4)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xca18c22825) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d1f7)) (.fork (leaf 0x1622a452889) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12163b272)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc216424819) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69897)) (.fork (leaf 0x115189) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14a864)) (leaf 0x1822fc588a1)) (.fork (leaf 0xfe1c43786b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394648a9)) (.fork (leaf 0x1be2844f88f) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x158900)) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e434839) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a22844888f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1736df2a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x149e8c288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a432849) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11a62d26e)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xd20e418829) (leaf 0x1181d1)) (.fork (leaf 0x14e23c44887) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x150e9a28c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10c169) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1306594b0)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x54028))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1d232462849)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x105603404)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x126645274)) (leaf 0x1622b454891)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a27446885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x164ec2298)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc36851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e6754e8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda19431845) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22644b895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3346288d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11c888))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 52] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 36 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 40 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x11fe38270)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf21642a849) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x157ea854e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21b42682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13f84e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x380400610bc16028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3846f8db)) (.fork (leaf 0x10f195) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x18bf102ae)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f22043c859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229c51827) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13c8c8)) (leaf 0x16e2d459893)) (.fork (leaf 0x10315d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1141d9)) (.fork (leaf 0x1622444788d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x16fed85ae)) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1141a1) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1448d8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1762744d893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e438841) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d45c879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 47 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11de34270)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21842c857) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235469895)) (.fork (leaf 0x15226444885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1546a1540)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xd618c2582b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f27c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xc217c28821) (leaf 0x64048))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1857032aa)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2b452885) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x128e4a492)) (leaf 0x1822c454831)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23846c899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14e86c)) (leaf 0x1ca32462845)) (.fork (leaf 0x1e22043886d) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1c230450899) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x1b22844c819) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x1d22a452829) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 60 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x12363f272)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623c45883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x1de1c437867) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1408d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x108139) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e2644b817) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b5)) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12de54278)) (leaf 0x10f1b3)) (.fork (leaf 0xfe1842f81f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a625449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1c629c51883) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14c69128a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21c434849) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17626c4581b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c234464891)) (.fork (leaf 0x111183) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d62b45588b) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11862926c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xba15429815) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x720a413809) (leaf 0x1e238468851)) (.fork (leaf 0x18a25444885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a424829) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13d8ca)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a6ed2a4)) (leaf 0x1b232463889)) (.fork (leaf 0x102175) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x124641274)) (leaf 0x1622bc568a9)) (.fork (leaf 0x104159) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1616bb296)) (leaf 0x1822c450841)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1822844f899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xda1a432863) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2bb)) (leaf 0x1da3346588d)) (.fork (leaf 0x102a03) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x11e635468)) (leaf 0x1da2b45282d)) (.fork (leaf 0xb215c24819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1566a5290)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133e604be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc21742c821) (leaf 0x73))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1887092ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f21e43b839) (leaf 0x11a804))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023c458871)) (.fork (leaf 0x15a29442825) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c276)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f236464899)) (.fork (leaf 0x11718d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x16c6d129c)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a428831) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c230450821) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x144e82286)) (leaf 0x1822e454899)) (.fork (leaf 0xee19c31827) (leaf 0x420740c815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021fc38861) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023e47b879)) (.fork (leaf 0x1d22c454829) (leaf 0x112e1e26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 34 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11be3026e)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xbe15c29817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1aa34c49853)) (.fork (leaf 0x14e25c47887) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a81d) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13165b27a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15f) (leaf 0x5b036))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x181efc2a8)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x119882))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a2a452825) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13b846)) (leaf 0x1822c456891)) (.fork (leaf 0xb614c2581b) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235464899)) (.fork (leaf 0x19a2b446885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x14d86a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc28831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c23045089d) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x142854)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b819) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3344684d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a453829) (leaf 0x10f617268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120e3a272)) (leaf 0x1622bc5588f)) (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x113189) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15b6af55c)) (leaf 0x118a2f)) (.fork (leaf 0xda1942682d) (leaf 0x1021e430859))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x136e6627e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x158880)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f21e434859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2a453887) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c6514a0)) (leaf 0x1762d459893)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1622844888f) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1508f0)) (leaf 0x19231c43847)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x14968b288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21c434865) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x14621c42883) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 48 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119e2c26e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1520e414825) (leaf 0x1101d1)) (.fork (leaf 0x12e23c44887) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13065927a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17def42a6)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16a29451885) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x125e44274)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14c8e8)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc36869) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844e899) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13de744e6)) (leaf 0x1722dc54899)) (.fork (leaf 0xea1b432863) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 84] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x11f63746c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc21642a819) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x19226444809) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134e624c2)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x380400610b816028020) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1578fe)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15229c51887) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c848)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16fed829e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e21c428831) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1101a1) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x144858)) (leaf 0x1f22e44c839)) (.fork (leaf 0xe21a433829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e438861) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023e47a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11d633270)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b849) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444887) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1546a128e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x132e5e27c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2c821) (leaf 0xc3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a885) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1e23b458871)) (.fork (leaf 0x1ca2a452885) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x128e4a276)) (leaf 0x1e2304588a9)) (.fork (leaf 0xba16c2681d) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1696cb29a)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c436851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14267d284)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31847) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c236450861)) (.fork (leaf 0x1b22844c889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f7)) (.fork (leaf 0x1d22a452889) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x122e3e272)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c4688b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1c437867) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x140850)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1c619431823) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2b3)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2a453827) (leaf 0x10be10266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12d6534a4)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219424829) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c51863)) (.fork (leaf 0x17626c4981b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e2384688c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762b45582b) (leaf 0x11662526c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(start h 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 35 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13783e)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xaa14c22815) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x720c414825) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3105208c11021441004) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x14f69728c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a424829) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12fe5827a)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x42004))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x153876)) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a175) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15229451885) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x124e42482)) (leaf 0x1822c4578a9)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1626bd296)) (leaf 0x20230450841)) (.fork (leaf 0x1de1c43782f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1c23045089f) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13be70280)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431845) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2bf)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 28] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 33 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 50 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee3646a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec768dd))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1346614c0)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e821) (leaf 0x7e07c))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x10f1dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x188f0a612)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a64d276)) (leaf 0x1131b1)) (.fork (leaf 0xba1542681d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c859)) (.fork (leaf 0x19e23c4580f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14f86e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021c428831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x145e84286)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21c434867) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3605009912c25044018) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043f871) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x11361f43c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 31 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xee15c29817) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222443885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x153ea028e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde1ac3184b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e84c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x60040))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x15587a)) (leaf 0x1d234464849)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b474871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x128649276)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1686c929a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14167b284)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237468861)) (.fork (leaf 0x1b22844c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1101f7)) (.fork (leaf 0x1d22c4548a5) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121e3c272)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x10612b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13623c4688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x18ff182b0)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e42c839) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12ce524a2)) (leaf 0x16a2cc51893)) (.fork (leaf 0x1be1842f857) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a22c44888f) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x173ee02a0)) (leaf 0x1ce35c63887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14585a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21a432829) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62744d81b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c234466851)) (.fork (leaf 0x12621441803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11ae2e26e)) (leaf 0x1131ab)) (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x1520e418829) (leaf 0x1ae35469853)) (.fork (leaf 0x18e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1b435863) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x130e5a27a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10815f) (leaf 0x5602c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x154878)) (leaf 0x19231444849)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15a2a452885) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x126e46274)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646a899)) (.fork (leaf 0x19a27446885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1656c3298)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc36831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13ee764ea)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda19431825) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1da3346288d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 40 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11fe3846e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215424819) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x3103205409011221842008) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15a6ad558)) (leaf 0x1101bf)) (.fork (leaf 0x1da1c43684d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13f8ce)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x380400610bc17028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x18c7112ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f22043c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x16e2d459833)) (.fork (leaf 0x10915d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1706d929e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a1) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x148689288)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21a433829) (leaf 0x820e410819))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a26c4981b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e430841) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e45c879)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 48 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11de34466)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21642b819) (leaf 0x1181fb))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba354698c5)) (.fork (leaf 0x19226444885) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x148860)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13365f4bc)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c21842f821) (leaf 0x6604c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15687c)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x10614b) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x132834)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12964b276)) (leaf 0x1e230458831)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23846c859)) (.fork (leaf 0x10e18d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14e8ec)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436851) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844c821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x143856)) (leaf 0x1722d44c839)) (.fork (leaf 0xde19c31847) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238468861)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3c861) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d22c454889) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 31 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x13a844)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c4788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14b866)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021e438869))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a464869)) (.fork (leaf 0x14227c4e899) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x139e6c280)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c619c31823) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10b139) (leaf 0x10d1df)) (.fork (leaf 0x1ae2644b817) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2b7)) (leaf 0x1da334658c5)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x10c611420)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12de544a6)) (leaf 0x1111b3)) (.fork (leaf 0x1be1fc3085f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x152874)) (leaf 0x19231c62889)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19216428849) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14ce9228a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x10113f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c234464851)) (.fork (leaf 0x12a23444885) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2ac4582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(start h 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5860a581619db205860b381619db60586760816182ca058675681619d2605860b081639bfa058e707816382c605a670f81699c5e390a0b3cec702cf3b140b3ce6719e5059676381659d8a059674d816599fe3a720b1c13f02c7053c0b1c11502c7052c0b1ce9302c73a540b1ce7502c739740b1c16102c737f40b1ce0f02c7387c0b1ce2f02c738fc71c41619d06058674081619d8e058676281619bea05866fb816182ae05863838c8a804f045c013c0271d85045e75a8117822e3ada013c02702c3054c0b0c01102c33ac40b0ceb302c33a6c0b0ce9d02c338e40b0ce4102c339840b0c15902c33a4c0aece8102bb33e4741415982b239e2008c15300230044723415382a605760a58e3082a7054c0aec1151c41054e0a7815382a63842013c13f004d053e09f814f829e37fa09fc13f02bb044c6f5413f827e0576088815d826a05766ea815d9bae05766e5815d9b9a05766de815d9b5205766d1815d99823692013c02702bb053c0aec15302bb00440aec14b02bb04540aece9902bb05640aece7902bb37fc0aece1102bb38840aece3102bb391c0aece6102bb390471c41598022056609f8159822605660a7815982a6056608a81598296056603b81599c72056609b81599c8a05666ea81599cbe05666f581599cf605666ff81599cb6056670881599c8205667108e30802300440acc14b1c6500460088159822a388a008c153002300447094153829e054e0a98e02829f053c0acc1131bd9053e09f814f829e376a09fc111027f04fc6df41119b6e04460888db8826f04dc7334027804e05660a58159822a0566008815982a605660898159829e056673e81599cfe0566733815980ee056672f81599c72056672281599c66056671181599c26056670181599bda05666ec81379b9604de6668dcc80ef399c03bce4d00ef33ac7274027804e01de0a98077802201de0a58077822a01de08980779cc601de73280779c9e01de03b81379bda04de70181379c2604de71181379c6604de7228e3880ef053c03bc13f00ef376403bcddb00ef373403bcdbf00ef01dc6dc4027826e009e0a58027822a009e008802782a6009e0898027829e009e09f8027826a009e72480279c96009e71b80279c66009e71180279c26009e70080279c06009e6fa80279bda009e6ec80279bb6009e6e580279b82009e01381599b4636a20a9c11302a705646f741139bc6044e0898de4826f052c09bc1371c69052e713814b800638a209bc115026f04dc71241159c2e045608a8e18826f004409bc1371c2900460b0801182b2004670280119c0e00466fa80119bde00466f180118022379209bc137029705847044137829604de09b8df28297054c0a5c14b1bc1054e0ae815382a637220aec16302bb05746da4163a38e058e8e28da082c304dc0b0c1591be104de0a58137826e377a0a5c1530297052c6e3415382ba054e0a98db282bb47140aed1c31b3d056609b8159829e377209bc14b026f04dc6e2414b82a6052e0a58db082a7470c0a9d1c11b39053e09b814f827e370a09bc14b026f04dc6d7414ba382052e8df8d9a827f04dc09fc1351b5904de8df8137a37a366209ad1bd026b46ec6cb4131a2fa04c665191788017002c81e412f801640ea096c00b207104ae00590368253002c81a4127a066002e64c903080130024005cd3d0015049600481259a76002a003c009000f34e40054005800a001e6988006823f001408fcd2f000d0476002811d9a5a001a08dc009023734040054003800a000e670800680030004001ccdd00050466000811999b6000a08bc001022f336400141158002045666b800282270004089cccf0005044600081119992000a087cca5021f326c65a410d9946043664c8cb2820f326c083cca51961040e64c8103994632ba07fcb57001503f65aa800a81f72d4400540f9969e002a07bcb4d001503d65a5800a81e72d2400540f19632002a077cb15001503b6589800a81d72c4400540e9961e002a073cb0d0015038e583800a81c32c0400540df95fa002a06bc00b01af2be400440d38016034e57b800881a3002c068caf10011033e53f8006819b29f400340cb94f6001a064ca79000d031e53a8006818b29cc00340c394e2001a060ca6f000d02fe51d8006817b28e400340bb9466001a05cca2f000d02de5168006816b287c00340b39436001a058c0070163286400240af800e02be50b8004813f001c04fca1500090276003809d9422001204dc0070137283c0024099907e000a04bc837000502463bf800a811f1dd4005408d8ee2002a044c7390005021e3998002810b1a2400340838d0e001a040c685000d01fe341800680fb1a04003407b8c1a000a03bc60b000501d628e800880df1464004406d8a260022035c4e500110196271800880bf1384004405d899a002202dc4cb0011015e263800880ab002402ac4bf0015014e00480538976002a027c453000901362288004809711340024049882a0012023c4110009011620780048087102c0024041880e001201fc3fd000900f61fd80048077001401dc3f3000d00de1e0800080630eec000402d84e20002015c1c7001100a60e18008804b06fc0044023830e0002010c1850001007e06680048033030c0024017817a000200ac0890001004e0418000802301f4000400f809a0002006c0410001) (ReplayFast.packedGroup 6 0xc0e1c1856c86032ecc44542ff97560bfe6398bf285fb10fc64e4033990e00ce66380338066321a17dcca705f72eac17dca9f04f50bce17990e485ef0bcc87342f585e643a2175c2eb228d0bce86f82f3823e4382175d13f05d704948a04287850e43f2169c28721fd0b3614391008597443c165c47f22210b268b382c98a8645a2163c00709ad0b0629d82c18a6a043215fc915129d0af64848c9485772a8c65342b9871e32720a4c6f50293052464a42b5992e0ad63a58948856715dc159cd090ae10ab665082ad87b20ab62f184ae854b27b4571429f8716327214dc911129d0a66106829997e60a660748299965a043a14bcc97052f31a414ac91d129d011665480458086011602285d682db31d40b642919056323a146c74b12910a265428289951e041a143d0f7050f001487c42839772324213fcca704ff2a4413dcb79185909e646e8279975609e663a827984aa09e65fc8279913a253213aca8904eb2a6c08342738506323212acc9104ab2eac128c8dd1121037e5d480df9532289a04aca63012b29a404acc9d012b0f84255408b812a022e0458caa8163319c058ca5d17f10236172808d99520236171808d992602365df808d85ce0236128808d9756023662e808d861a023604680b184e602c664680b18162037e1588bf880e701cc03c40cb80be0432058c0cb01632cc4058cc9d016310dc058c0df016332a4058cbab0163324c058cbbf016309e4058c25b016332a4058cc5d0163027c058c0b104ab095413a427998ba09e65d58279992609e65df8279834e09e6645827984b609e66018279951630e2065cca901973174065cbab0197324c065cbbf01972ffc065c2790197069c065c1b70197322c065c25b0197300c065ca8b01973154065c0cb0e5109e66548279992609e65df827998ba09e65d5827997f609e65ff82799a6a09e652e827984b609d66548275980609d613a827998aa09e655c815284ef294413bca45020d09d66548275980609d662a8275957209d60608275896209d661c82759a4e09d65b88c9e84e73284139cca904e73174139cbab04e7324c139cbbf04e709cc13acbf914b909ce1588c8c811b0944046c2e7011b0b8c046c2e5011b0234139c2b1191909b627e826c84ab32a412acc5d04ab293412a427196f609c62978c9e84df01b4137c06f0ae906a60d4826f8e9e322a135c57504d734a42b7408d861a0236654808d98ba02365d5808d992602365df808d97f202365fd808d84d60236046826f85163232046cca9011b3174046cc93011b2efc046cc57011b039c046cd79011b3274046cbab011b3234046c509011b2974046cca1011b09bc046c10f011b21ac046c8b7011b0234447426f970609be5c4826d87c215ba135cc9304d72efc135cbab04d73174135cbf904d7300c12d422f845e222a12dcc9304b7295412dca4904b3041c12cc86d04b31abc45a4255820e0956556825598063152128c8d504a3230c128cc9704a30b8c649424f85c6093e1788186849b0a042b6424b855e325a124c609190d091e4ff824787d63282121cbc904872f04121cc930487165465442418f3e09063c4810e847f329c11fcbab186908e661a8ca6846f2b9465041db991e076e0ed825c846b087411ac223021908be0e9822f8f42323a115cc8f0457056c115c2c504cd08a60558c9e844f1abc372421f8bb232a210dc125021908662148219883a040a03cc0790dbd08562eb8ca88423325c108c75f129106ae0d381ab8356083e4a48c96841b2fe4106cd8517ed082e1c88c9c84130ac464b4207a36e4722000c0012171081600090b68403000485a41ff800242ca08cc1191ee507f608c8f7083f704647b741f982323db20fbc1191ed507ce08c8f68804f009c77e416182c23ba20f5c1611dcd077e0b08ee483bb058477141c782c23b8208bc1171d81071608b8ebe8387045c75e41c1822e3aea0dfc1171d7100460088eae837b0044756414f829e3a420ddc14f1d1d04fe09f8e58837304fc72b41b59c7238f20d9ce391c75052e0a58e2c8363052c7154115822a38720d6c1151c3502b60568e0c815302a46fd41a3815237e2089c1131bd106860898de6822304446de419b822236ea09ac1351b55065e09a8da8832b46ec6ca4193994a30420c8cca510f5063e65185be831b328c2bf418b99320e620c4cc99069d061e4a78c96807300e46434185850a15b20c1cc9103070ba40c1c2e50307324c0c1cc95030721a4448417791aa05de5d58bfa82e723740b6cbab17e505ae255816b808612ba0b4cc9d02d30cdc0b4c3d1070d058e13e825c82b314e40acc53d021900068568001800242ba08ccf65023304647b34153895a3282008c14f00233a54008c01102b1053e09f814f82a6053a008c15300230044730413f9c7204fe09f8e3e82a704fc0a9c1531c85053e72e814f9cea053e73b814f80ee395a09fc13f029f052c717413f827e053e08a8e1e827f02b409fc14f1c1d02b605480ad827e37f2054cdf5015337dc052c0a50153322c054c65101531964054cc87015302a464740a5814a02b60568163990e058e32a8c8e804f0584013c0271dd5058676e816182363b7a013c02702c300440b0c15302c33b640b0c16702c305840b1ce7902c739840b1ce411c71058608b8161804e058609f8161829e058608a816182a6)) (q (ReplayFast.packedGroup 6 0x11561ec84aa822304446e9445382223742147c28f1ef111461478f7a889f0a3c7be43f587ea3f52226c3f51fad112e1fa8fd288933fe47fe44479ff23ffa221cff91ff50b9e173900c887f0b9c807443d85ce402a1f9c3f321b10fc61f8910888770a3c7bf4431851e3e02217c3f51fb110ae1fa8fda884b0fd47ee44239ff24002210cff92005107e7fc900488330b9c808441785ce404a20ac3f321b5104e1f990dc88230fc4885440f87e244321f7c3ef22790fb61f6915087d30fa48ad440d851e3e0a205c2e720290f7e1ef919c8023004477d43dd87ba46121edc3db2319009e0138f14880f2154203c8570ad9101640084058fee043a201ca5d0807233c5fc4229991e08a65b6822996d208a6114825c85ab0e3416a44018f4a10063c5810e87ff324444543fd95160e820deca9f03790fee64683fb8546324a1fcc0a507f302ac391426184c2323a1fbc083020d06f65b48c38832f2da464f416794860a220b2cc9102cb21b444841619756324209bc4af194104d64138c8e82271b7c089c6e902272924089ca550225045e65081178966045e69584b0822701f408340a9822e39c2013c02700230584008c011015304fc054c1b50153052c054c115015302b4054c0a90227044c09ac111026b374409acdcd026b323409ac135026f321c09bc0691b9504d60088135827e04d60da8135829604d608a8135815a04d60548135822604d608881359ba204d66e681358c42372a008c1350023053c008c011026f3b5409bc1671ce104d600881359dae04d60e281359daa04d60b28ea8822f045c09ac077026b06e47394117826e045e08881179ba2045e08981178152045e0568117822a045e0a58117836a045e03b8e528223044408bc135022f065408bcd93022f364408bc197022f368c08bccbb1b49004608b8011802206f60dd81bd9d0606f674081bd837a0fde74d83f799f23a72147cc8d051f3dd4147c28f1eed0fd664883f591be3f42173c3f505cf3254173c3f705cf325c173d00905cf0b9c80343f587ea0fe665483f9a0120fe6494900687ef40241fbc2f1200d0fd680483f585da401a1f9d0d307e7047486a43f187e20fce64f83f387e60fd665083f5994e0fd6548910487e30fc41facc8b07eb44141fac46922050fce1f883f399160fce88283f388ca440a1f8d10507e30aec88143efa26a0fbe003913687db452c1f6c3bd22910fa68a983e9801245521efcca707bf465c1efd19907bf0f7c1f2cc0f19290f7e8cc83df86e2465a1eed17f07bb46041eecbad194d0f6e8c383db848646221ebc10d07af0b041ebc4eb0add0f56160821e82eb17ac0bac5b7095505ae645816b82f205ae0ba816b99be00fe255803f895e00fe0b5803f807e0f56026810283e3090c0f8cbbf042907a60f881e983d232aa1e7d03f079f256c82043cd97562fe2198cc91066303e4198c0ff047d06de64b81b7836e0cc215ecc95057b1bec15ec87305790f261988c96878f02f4083429d90de0a7614e8c9283b307340ecc1d905810f168d591ae861f25b4187c967061d07560ea8c908183030408342d785ae32520f2cbc703cb02fc0f2cc9303cb0aa437141e183ca07860f08caa878732541e1c2ef07870a7416b41f583ce07d60fa810c86c70f741b143c19c9a0f0635e8e4e877f099c1dfccd504c90eae05583aa877b14141decb3f19390eee64f83bb93b20eee6ba89d6877311641dcc45f0205082e1c4820b997e082a1dbc11301510ece2f583b3886612aa06fc96101bd0ebe65583af80b2084a1d6d03f075b259482043ab993e0eae05283ab81420eae4ed83ab92b2321a1d4c4af075312ac1d4c427071d0e6e1cd8394874f0f841d2c39d09550e8635783a18d76041a12fc25f0743344c133439d88360e76213838c8737327c1cdcd4913bd0e664058399844a32521cbcc31194d0e564ec8c9e8707314c65442f185e20e0a1c9cc33194d0e464fd8ae2871f11c41c7c47502050e3609c838d8282040a0f6c9ef03db2c8c5d241e383da078e0f1810c87170ac417c4387992e0e1e3af8387929a234a1c2c9a9070b26cc65642f185e20e1648b8c9480f31b7c03cc079070b18ac64e42f9992e0be646982f98e962532176c2ed05f30be41c2cc970707247c6494381815605d21bfcca706ff30141bfcc5d047d0df6523837d94a6041a0a4c457029311c425a4147828e05260a4810286f324544a64377992a0dde16f82d486eb0eb464f43738e56322a183c30719250dc61b883738b7a32a21b8cc07194d0db61b68ca686df329c1b7cc0106db2d7461a436b896232821b4c24306d3163c5fd417f82fe322a1b3c0cf020d0d96532835086c727e464f4361851632321aec86906bb21bc1adc2d51929058e6478163839e058a1acc85506b3217c1accc8f06b332341abc1cf04b90d4e19b83ac80db323c036c25d00db099c036c02500db01b40864351966e2fca1a7c17519150d36647834d8a5a097206ecc9f01bb2d7c06ec0fd13bd035606e80d581aa040a1a5c78b069721c444b434399520d0e6028343922a0d0e6318c56865f0e1c64e4323970a0c8e5c1810e863f2e2418fcb8b021d0c764fd831d93fe15b218ccc9706333214188c85512910c3e422830f90a632b2186c3d30ad90c260e98c8c860f21a464a41d583a6222a0e5c1cb03ab0754160430386fe) (q (ReplayFast.packedGroup 6 0x115a18ec31d04df0f9c64e4265991e099613782658a460992207d06f21111036837908487eb411482b41c7a08a4172095c1c70255049e0e38126837f06fc09343ed9f46104a0dacfa3036906860d08f8a8347068c7c843e99e3a3cda1eecf1d1e79066e7798f0482973bcc78541298296066a08ac43d022b0454094c129038f071c1edc3f507b7103c17ac40d0347068c175c2eb07d909e613c8c9085d70fa40eec3dd03bb0f6c0e0c1c103b9006600c8ca083cb23ac0f2409594ba02520e0c13f0381044608882f4815b0bac056444d85d61132054c2eb0151132e17582f4887b0bac21e411585d60452094c2eb0251071e17581c687eb0bac1fa440f85d6103a206c2eb0819068e17581a287db0bac1f643e985d60fa21eec2eb07b90f6e17583da83bb0bac0ee41c185d6070209fc2eb027d0bce17582f283730bac0dc44c995821c0a248cac10c690e8e60b887c860b0c141d14445892211121aac59b06a9042e2cd810a829f170c2e040a98152053a17ac0a91d150bce05482f2837306e417a444d83721132056c0ad1d0d0bce1798e8c85eb0bd4746444d815a3a3209fc0ad027d0f7e1ef91a4826345bc09842cd859a4592147c28f0899131e147911a800342540004449a12a1122262d0930891130e834907c8983419c83e443ba0d241fa005c00b209d108e21d904e83f7108c0fd442b884610aa210c421085512fe7ce8fb288173e6c7d941199e8e04621dbcf49023107167a4840a804f009c79641bb837607120a7c14f076d114e0dd83b685e70bcc73640ad815a39b217ac0ad05e911468d491ae832b368c0ca444f9b4a0652169cda305a50a1e6d282d283fb0a1c0fe444d850e4472225c287222d07f60fe9118815b02b472940a9815a02a2179c0ad05e50f7e8c983de826345dc09842cda2560b32147d0c9051d00068558000889342a40004205a14e0812223d0a50409080685182008887428410041ffa13e07fa21fd09d03fd10f621e9058822b0454823443d822a410a005d02f001510ee816800a825f40ac0974431a05204ba096d025025904ae811812a885f40840954129885e04a2093d01d0251045608a8126885f045480f41fb9fee07ea215cff503f507e67f881f883ef3fb40fb41f39fd607ca212cfe903e5071e21281c6837f3f940e34115822a06fa212c1151fcd108e7e7842488433f34212441f9f9610aa20ccfc90855105e7e3842e882b3f1421744139f861132208cfc108990fd620883f4836b3ef41fa4115822a06d2208cfbf022b04547d0440f9f4a045608a8f88881b04547c641199ec20462205cf63023106ce7af81b287e73d740d941b19eb606c21f8cf59036106b67ab81ac87df3d540d641a387de068a0d0cf510345045608a81a087df3d4c08ac1151e690fb679c8115822a3c6a1f4cf1f022b045478143dd9e0e045608a8ef087b7045477a41eb9da607aa0efcecf03bd07761ed81dc83373b2c0ee4115822a066a1edc1151d99071675581c4876f3aa40e241c39d4e070a17bcea50385070617b81c082973a840e04115822a052a17bcea3022b0454742413f822a3a22054c13f015106e60dc80a8822b045473542f59cde045608a8e5085e7045472a411182220eda175c453076d081e8d9820685cf46d410341959b220652169cd93032904c61ed813182620f72166c3e9059b0fb4166c2eb059b44cc1f7428f851e103a143c287082107f60fe83f0851f0b9c1664287851e0b4a0fec1fd050d0b9e17390f4851f0a3c87941fd83fa43c2173c2e705e90a3e14782f683fb07f417942e7a1a2104a147d0cf082907f686683f2824f406c09341fb883e102a0fcc421082d07de211841883e7111c21f41c788920b9a0dfc43d037f3f8c22141b59f76112a08cc119081906ce0fe8430836307ec21d41ad83f2113a0d1c1f708a1068614781a19e9e07ca0cdcec9038d052e74f81be815b02b40da4115822a06ca056c0ad029504560cd81b0815b02b408a419b835a066e705819b8346066e6e781a0832b066c0cac1951b4d0f961b883e4886f10dc25fca67193912f65d68ca682d72244648403f82d6328200cc019007d079605b81e487530ea4650425b9aba096a115ccf70455025604a8ca084532dac11440df823a037a1c3c1a7070d05260a48ca085370a6c64b44bb877a2d0a12fc25f191d00ce019803885b30b6464a42cf859e3252150c2a1192512e64a68c96896f20ac64744b59296325a259c90719290e261c48c9c8963314465444af8e52322a01ac035190d084e1098c8c895b22c464944ab92163252254c8931921129e4488c90894b1c9464544a395d2328224fcc2d194d12764ee8c9e8937275c64f4499823e28f224bc99f193912562ea8ca885a30b4464a449393b6327a247c9a5193912366178ca684cb0994647426384c6323a133c267191d097612e8c8e891712d465044898e46322a0bcc1791915121e4468c90890b222c648417b82f6322a0bec17d19150ec61d88c9e890712ac6504409823a1022237c4b319410ed61da8c9e88db2b8c650402f805e321a235c9a3193911a64cd8c9c88cf1d4c3944463991e118e14284638a56097222ec3d90ad9116e5968bfa8133026422dcb871959115e4ea8c9e85d3047451342e385c60ba61748457992a115e6028ca887ef1c8c1fbc37307ef02cc1fbc0c707ed) (ReplayFast.packedGroup 6 0x75c643424f85da093e654824f923a093e48a824f9926093e1278c948b67230425345b193de16c64f9856c8a4f2924293c8cf0a4f2f1c10640cb994e032e5d5856080df01bc065450b98e6329a276c8eb09db3244276c869094d13ae29d84eb89d615d221fd083087f26d484041d189da0eea0e4c1c903a30744086440d92aa0ba20ffc43f03ff07fc206c2d3081906ee27f856c82bb149c28540278022009e0138f188153143c054c0a902bb3a740aece9b02bb05740dd42d3a12e0b4e16990988b5f43ac2d7d0ed0b5f16bc2d8ca5f194116be87585af886e43b22d6d15f0b5b09c48ae4011802215ae2b585ad990e16b664685ad9dde16b60eb8eec8ad715ac2d6cc8f0b5b3bbc2d6c7a31dd915ae776856b86123bba287c50f191906ee26581ba86730ce42b5c56b193916ae06281068acf02942b34403977e100a1eaca5d07ab29a42cf41019c9a04060808e4e84e309c465342f385e6327a1a9d03f06a70d0482042d585aa3252179c0a306a506e61ea8ca880ef06e403bc07705e516a664385a7866e00ba2d1cb6d194d167e650859f87a2167e23084828b3b32842cec75d0639166e2cb8ca08b332d7c64f459788c2115227ec4fd09570f842b640f981f212aa18ec31d0ad916561d086e28b272fec2c9cd7917f10c76650831d863a11b22c8c873094d163e326858f8f3a04d2130cc8f04c31494130c22304c1162664585898c9a12222c2c3d30b0b14b42b644c7a0ca131e83c84c7a11e131e22384c78892131e86284c7898e16162628585859a16168248585a24e16162178585889616162128585a18616162088585888616167d38585a11616167c78585a0ea16161f78585a0be161679d8585a0aa1616829858592e2144a18fd0bd063f091c85d4159863e05622bbca9f0aef15dc64f4581a0aa160668f90528aff40fc2bfc347208115f6741857d8dea3a022bccf8f1f4d15de54a85778aee15e61e88ca08aef156c2bbca9509050b4e84182d39a4a42020cac2d3032b17dc0ca456ba07e15ae4af904087130e242b5cd1d053d0d7e82a835f86be414a2b0c561194d159e390834e8acb0ba408343818ab60e065488381952a0e061c08c9e8a67302c299cc010a65158e1a0802e8ab327bc2ac4561980a0e4a2adc2bb0ab72a5c2adcaa10ab7322c2accca10ab3118464f45578f3a321a2a9cb210aa72f145fd455197e615466b78bfc861b140c186454f994e153e60282388a9b028c64f454b96c2152e5b9810e8a871f042a145499802043a2a3cf010a8f07d477f4545a21e1516888854588e6151623b81028a871ef4087453f92b2115a29eca9f193d14e6055825c8a6f2a4464f4533995214c61728c9488f711ec23744a39876128a297c6f70a5f1bbc083451f8a3e325a293c52d193d148e09883de867340fc19cc339208108967998225844a3cc228fc2850a3f17941e4451d981614765af823884e7215c139c273191d146e645851b871a05ea28cc80b0a332014087451794ba3282105c20b1939142e64f850b87a6142a28ac2810a2b140c2bc416980ce05a2289cf330a2710147984511993a14461e9832e86570cac107450f9b96143e0348dcc8a1b3e14286c29d1f0d01ce1de8073966e01ce0e9807380e632720f7cf0103df07bc77f43cb88f20f2e1e5848a83a7340c109410583a61212080c10502030404081431f82360c7a234c3e108d1142e64f850b814e0d4a0a1ce830287050c740435386a6327a284cca10a13322c284c0ab0a130f4401f446987d611a61ec846988d2327a283c08f09bd136605284d888d33274234c61f08d3256423444fb978e041a26fcb2709bf2cc408744bfa2d212fe18f916681d32fcc074c0e917f112065bc8c3888a7298c1a843a7874e328217ac3e11939078e55d8480838313ec0e0c4f10219068e64681a3821a068e0f181a389e2084a088c1dd022304440d1c2f70347077c0d1cef7034707040d1c14b03473c840d1c3dd03470fbc0d1c453034707ac0d1cef903473c340d1cf27034700440d1c02703473c4c0d1cf2903470edc0d1cf4303470fcc0d1c4bf03470bd40d1cf3f03470fc40d143ed80d20fb630f829e83473e640d1cf950347068c1f6cfaf07db3eac1f6cfa707db10ac1f6c41f07db105c1f6c3ed09bf108c26fc1f909bf07dc26fc42509bf130426fc43109bf04b426fc42f09bf413426fd04b09bf412426fd06309bf417c26fd05b09bf41e426fd07509bf41c426fc44909bf424426fd08d09bd0b1e1a282c68a0b3284282c36b0a0b348409b450194aa041a27cca550825133664e84cd94c6133664e84cd92b2133659b84cd8c3e13320f4c1e103d307a408644f5964e13d65e28bf689e701a410944ef867a040a240cab9020d11ee23d8481890232aa270d08309c326c484044c5a0ca131683084c5898a1382276c9ad020d13a659084e997762fea273c3e109cf140c2b644e58556324a271cbbb17fd138683c84e1a0ea138684784e1a116137e22384df8886137e86284dfa186137e26384df8896137e89382cc89bb100464344db8556323226cc82104b9135e65084d787c20eca26ac1230dc5134e22b84d38926134e05984d38186041a268cc8d09a3342c10944cf80ce321a266c9ef08d101a603484cd8c42321a24ec085020d10f606c843d81ca040a209ca49020d0f9e24e83e781ee)))) (q (q (ReplayFast.packedGroup 6 0x327c023cb79008f011c19ecca1067b322c19ecca7067b31d419ecc91067b2eac19ec465067b0f84073429782fa0a5e67b834e8437302c2df40e79942039e23780e79a6e120a023cc8d008f329c023cc75008f1d74023cca1008f17cc023cc9f008f2de4023c74b008f322c023cc91008f2eac023c465008f32a4023c23f008f3004023cc03008f127c023ca99008f039c023cc9d008f3564023c37f008f3254023c75f008f1784023cc87008f011c10dc2dd0437061c10dcc4104370f8410dd0bb04370a5c10dcc93043707bc10dd1690437310c10dd111043730f410dc5f70437405c10dc2df04373d2c10dccf70437019c10dc14304373f8410dc3e504373e7c10dc2e70437114410dd097043741b410dcec50437448410dce9d0437467c10dc50304370ecc10dc32f0437463c10dc5f904372fec10dcbf904370d0410dc33f04370f7c10dc10704371b7410dc6d10437410410dc3ff0437399c10dce4f0437095410dc79f0437090410dc29d0437021410dcf1904372c8410dc0eb04370b3c10dc287043745cc10dd055043704c410dc11104373ccc105c22d0435039e64e80e79ab2039e2f080e7990e039e03380e79922039e5d580e79952039e3ae80e79942039e3af80e798ea039e49a80e7822e039e1f080e78a06039e1d980e7865e039e19e80e788e6039e1ff80e781ce0902023cc75008f2eac023cca1008f322c023c465008f17ec023c17b008f0504023c139008f3274023c067008f3284023c3e1008f11bc023c503008f082c023c32f008f011c27745fb994217ee64585fb88ca17ee64e85fb81ca17ee66185fb82f217ee1c685fb822e17ee1f085fb8a0617ee023820a8bf32ef42fcca4917f1039e65480e79776039e25880e781ce2fea2fbcc750bef093c2fbc08d030d17d61d084ac8be732742f9c75d0be732842f9cd590be7329c2f9cc8d0be7140c2f9c1690be71784643447388ee11ce23985f383c617ce00181028bdf300c08345e1992217865d585db8f3a222a2eccc010471175665385d598ea175665085d58baa176665485d98bc6175e2cb8ca08bab32842eac5d50baf17ac2cb45d5994e17565d585d581d217565fc85d58a96175661e823e862331fc18844358e961b7a0b4c16919390936296824c80cb3284032c3e100cb10d4241405f80ca017e02f821e8aff322c2bfc7530afd0fae65083eb87d6120a2a7cc630a9d16f665085bd94b216f63ae86de8b732a54645457f952a12220a3ce83028f3a040a3c57d028f051c64a421b8a26086e118821a8037321c00dc44f0037006c14341df83be16e22a8c3d919410d1e1a38c8688973c2479042cd9e660b363fd8f30851f4314147c28f059b112c16641bb96f206ee64f81bb96d606ee5be81bb991a06ee14581bb8aa206ee0dd857f8afe16f661485bd8b7a175662e85d5861a175615985d58ada175665485d5993a17561de85d589ee175616085d5823617562a585d591d6175615185d5992617565e285d594c62fda2bfcb6b0aff2df42bfcc8d0aff15442bfc1bb0aff05842bfc57f0bab17c42eac5e50bab32842eac5c31951171e64685c796d6171e5be85c78aa2171e0dd85c782c2171e2bf85c78be2171e65085c78bca171e2e18ca88947128c1c945c38546170e64984028aff32342bfc57f0b87170c2e3cca90b8f2efc2e3c2a31925170e2bf85c3991a170e5b585c38516170e2a885c396fa170e2b685c389ee170e15985c38582170e08d85c38a96170e5e285c38546324a2bfcc8d0aff2dac2bfc28b0aff15442bfcb7d0aff15b42bfc3bd0aff05842bfc1bb0aff23ac5fd43cd91860f322a8cb790aa3327c2a8c3d90aa332842a8cc730aa1121e64884878f3a121e243857f9ad2121219cc57f06730ce464341fd851e07f60fe82cda24e0b322a8c5c70aa3324c2a8cb790aa3327c2a8c3d90aa332842a8c3d30aa332742a8cc8d0aa32d842a8c2b10aa305842a8ca570aa315442e1cb270b8732442e1c2410b85174e78085d38a863bfa2e8cbc517fd121e64884878f3a121a2e3c2a3191916fe64885bf8b7e043a2e2cca10b8b2a542e2c75308d914367c2850d9f0e143628685c590ea32522e1cc910b8715442e1c8c30b87137c2e0c86b095108c679982319e6208c63fd8231846232522dfc2410b7f21c425441bb851606ee2f681ba8b7b31cc2dec5f119410b268b982c9859204c22d7c5af02fd054e6508153883a054e23a81528b5f117c1c645ad85ba32522acc9fb0ab116962b785a58ada169629482c08ad712242b5c07d06e501be138856c804b0094037450f877a143e2d28bf2898f13fc64644c599421316238836a86c70d8c262c9f5090511362d6844d8b5e13121edc5af07b716b426341118ad604462d781118a1e04462d6811083fb16bc0fe41158ad60456287811485d715ac175c50f07b5077628781dd8ad60baa08cc56b0233143c0ee4027804e04621dbc027076d071601381c4815b143c05641eb8a1e113209fc50f027d01de2878076829715ac0a540a9815207aa265c50f099504ae2b5812b8a1e04aa147c5af051d066e2b5819a859b16b4166444b8b5e112a093c50f024f15ac09345b98ad63bda2dac56b1df100460088f12832f11840cbc19708cb119424f407d80fa16d60638106854b3284152ca910549168e5b585a38b4609720ebc7a303af) (q (ReplayFast.packedGroup 6 0x178c028cc8d00a30ee4028c47d00a311e4028c30f00a3090c028c21f00a31504028c1cb00a3022c028c05106790a5e14b8c8a861f3284187c471061f11fc187cc75061f298c187cc91061f2eac187cc8b061f1194187c5e1061f321c187cbff061f2fe4187c493061f324c187c31f061f327c187ca99061d0c7e645831f81460c7e18f8499827205f2249c2ab19190c3e0b2830f87420c3e083830f89320c3e4c0830e826f328409bcca9026f215409bc5e3026f31d409bca63026f324409bcbab026f0ee409bc273026f322c09bc5e1026f321c09bc175026f119409bc2ef026f324c09bc165026f04dc249c47f0927172c249c56f0927091c249c3d90927327c249ca9909270e84249c10709272f1c249cbff09271264187c97d061f0c3c249c649092504de6548137855a04de08b8137993e04de54c8137820e04de5e381378b6e2fe2022cc95008b31d4022cca1008b3244022cbab008b1194022c5e1008b321c022cca9008b298c022c485008b0394022c0d9008b0954022c38f008b0a74022c045026f205409bc5e3026f0ab409bc117026f04dc25bcc9f096f091c25bca99096f124c25bc4b709ab085426ac2ef09ab324c26ac16509ab0e8426ac10709ab1354271cbc709c7262c5ff4045992a011663a8045994201165d5804588ca01166548045830e01162fb80458bd2011616e8045822e01161ad8045808a0e321facca707eb31d41facc9107eb1d2c1fac75d07eb1d7c1facd5907eb011c1faca6307eb035c1fac5e107eb321c1fac17507eb08fc1fac3e507eb32841facbab07eb322c1fac46507eb127c1facca907eb24d41fac2ed07eb178c1fac3f509c703fc271cc0b09c73254271c47309c70394271c0d909c70e3c271c36b098f085425bc243096f16845fc4473991611ce1d984738ace11ce1a78473814212da1d9cc8b07670b7c1d9ccf707670ecc14843f599220fd65d583f5894e0fd61fa84738f1212121faca6307eb137c1facbff07eb2fcc1fac89d07eb324c1fac2ab19190f1e26f8bfe82eb32440bacbab02eb32a40bacca102eb322c0bacc7502eb2dcc0bacb6102eb2de40bacc9f02eb178c0bac46102eb0ab40bac3d902eb028c0bac47102eb11d40bac03f02eb10f40bac17d02eb33dc0bacc9502eb16fc0bac17501d10ee61de83b9898e2fca1d4c053075313dc2d242b38a6a0ace29082b28067187c019c62b00650bce83582f38b020fd20ebd08d03af08140ebc20105e5054e0a981d79942075e1dc81d781ce075e09b81d788e2086203fc07f078d00166ac8005800a075e65381d79922075e5d58484800b3564002c00503af329c0ebcc7503af0ea40ebc1d708e7329c239cc7508e708fc64843a9994e0ea606283a983ae0ea624f83a9975632420ebc81703af061c2e34005800a075e06b81d79952075e02381d794c6075e3ae81d79942075e3a581d79916075e6ac81d78ebe075e65381d798ea075e64881d79756075e3ce81d78f12075e64381d783ae0ea606283a9981a0ea660483a9893e0ea664a83a984820ea65bc83a981d20ea664f83a98bc60ea62cb83a9883a0ea621483a988c20ea605183a9887a0ea61c6817c83af329c0ebcbab03af298c0ebcc8b03af31d40ebc23903af075c1d4c54b0753327c1d4c0e9075316dc2ea431f99420c7e2ef831f8432175a179c2c905e70c7c179d0c3051d075e0eb8ca681af329c06bc0d705e72eac64841d796f2075e543839681af011c06bcd5901af329c06bcc7501af035c0ebc23903af30040ebc48503af298c0ebcca703af31d40ebc1d705e72ffc179cbbb05e7090464841d7964e075e1208c9081af011c06bca6301af356406bcca701af31d406bcb6101af075c06bc0d705e71214179c2411921075e5b081d78a96075e26f84e2808f329c023cc9d008f011c0ebc3a903af0bcc0ebc1d708e732a4239cd5908e7329c239c47309df2eac6484473994e11ce63a8473847211ce6008473992211be120848487531d741d4cca1075310cc1d4ca69075335641d4cc75075303a41d4cbab19210bce64e82f38eba0bce65082f3808e0bce69082f38e960bce64582f39ab20bce65382f396f20bce64f82f388c20bce5bc82f396fa0bce64582f385e60ea62f08c8683af32740ebc75d03af32840ebc04703af34840ebc74b03af322c0ebcd5903af329c0ebc1d707532df41d4cb790753327c1d4c46107530bcc1d4c5e1190d075e65381d783ae0ea65d58c9083af1d2c0ebc75d03af1d7c0ebcd5903af011c0ebca6903af32740ebcca103af10cc0ebcd2103af106c0ebc42703af32340ebc1d70753329c1d4cc75075308e41d443b3814a05f21d4cc0b075303a41d4cc9107530904242433f840a0cfe147833fa1860806221820184020cfe169908683af32840ebcc8b03af329c0ebcc7503af075c19fc465067f2eac64841d7994e075e0eb833f975632420ebcc8b03af32540ebc38d03af32740ebcca103af329c0ebcc7503af127c0ebc23903af03a40ebcbf903af2fcc0ebc0c503af0ef40ebc48503af075c19fcc91067f178419fc241067f321c19fc0ff067f019c19fc33d067f05f419fc0d9067f178c1d4433d814a0cf6051833d81420cf664f833d896e0cf654c833d84e60cf60e9833d99260cf60b284fa808f3274023c75d008f1d2c023c75f008f329c023c5f3008f) (ReplayFast.packedGroup 6 0x75e1f781d79f56075e83181d79f1e075e20a81d7a0f2075e7d381d783ee075e20881d7825a075e21281d7a096075e21781d7a0be075e82481d7a0ea075e82d81d7a122075e83881d78002075a2f9cca70be723ac2f9cc8d0be706ec2f9c2a30be708e42f9c48d0be7324c2f9cc730be731d42f9ca9d0be72a2c2f9cca10be706dc27145bf994e16fe2ca85bf94c616fe47585bf8b7e17ce1e485f3835217ce0d385f3994217ce63985f3991a17ce2c985f3854617ce64985f3978e17ce11385f385120e4a2dfcca70b7f31d42dfc23f0b7f16d42dfc1bb0b7d17866838c8c8bbf0abc64645db90da129a164c2c907bd16561588c8c818302ec060444f8136113e04f8594850f091c143c3d9050f327c143c65707290076227801d803a0a1a27ec4fd1951175e37f8c948bab3d2c2eac2251e7516068328581a0f2160683d8581a0d616062c0905e8b2b0df42ca45cb86fa172e2a781068b1b05042c6c38f0b1b040c2c6c58d04290a9665082a594b20a9221ac61f086901d61d8807580ea098a1a3c95f068d171e54c8c9e84df322c137ca9f04dd170e85e85c3848e42ea2dfc521193d15066498541978e150604f85418136150646785f4896f23242a04309861212de25b8c8e8b7b127c2dec0f5072516d665385b5872616d66be82388a3b147465345b3a0b616ce22185b3a0ee422a29ac2810a6b14d42ba42fd94ce0bf22d4cca70b5331ec24f45a590aa254a2d0c8d30b790a0e1418ca68b2f0b842cbc2390b2f06ec64744cf899e16a228bc1a70a2d0836524820d8dca083605f820c8b1f295c64e455b8a16156e52e8bf28a9f09d4206432b83520cae139832a8a87055c1684541977e15066348bf88627176c648427b893209ee230827b993e07d613d8ca6801300240fa424f8626093e139824f849e061a18ac1a9062b0c5425c413794ba04da248c491168d09be32b8488848f091c1374521991e1486055834c8a1f10dc287ca61194113f62d284fd858213f6694857489f71b8c27dc3a105d113be64984e387421b92004c0090a850e461c88ca082e302940b844d998f6083a15dc273057709f41074171857605c60b8848889ab41b426ac58120d5131e21984c799421d7223fcb6b08fd12f652484bd8d761b921edc30f07b500460088f28815302a42da44b78f42324224cc55b194d06a63af81a98352325a1fbc3f719150bb61768c8a830b361c0c2405190aa014224bc54f194d0c461888c9689270ac42e1448f8b66324223fc58f191d0f2e1e58ca088fb12f428744798546325a0e9c1d3191911ce18484d888df0a7416b445d8a162fca203cb69093d0bce83882f3a0e60bce179906c822f245408b40b7816e2fea1fac5eb09f90f3e3278488867b073c643431f8bd61172187c339061f0f3c64f42fb85be3252176c74b091101be63a82fa80db01bc176405b80da016e02d825c85270a0c149c3e5047109ce13982938526325a176c56d05db0a0c176c52d05db14dc24f421f992e087e48884b8830b06ec0c2c271030b061464741cb877a072e59b806e82eb325c0bac75d02eb239c10741378eba1b7a08bcca9022f0bb410a40db992e036e46380d7923a12e205acc8f016b029c1314091994e0246144849e811709cc045c28b041d011e023856c80a309cc028c407008f350c2b94045847e0116062849e8067329c019cb7900672a1c24f401f9922007e06d801f8aae1212002cca7000b31d4002c74b000b1d74002c743000b1d7c002cd59000b322c002cca1000b011c002ca63000b035c002cca9000b001400fcc91003f178400fcbab003f321c00fc175003f08fc00fc49f003f119400fc3f5003f011400fc01f00671214019c0e500670364019c24100670e3c019c0e90067177c019c5b706d5007e3a5801f8eba007e3a1801f8ebe007e6ac801f808a007e63a801f9942007e648801f9756007e645801f94c6007e2f0801f990e007e0ba801f88ca007e654801f803e00ce64a803380a200ce14b8033814600ce64f8033937a00ce4dd8033812200ce5ff80338066022a048cc9101232eac048cb2701230904242408b97e6022e26b848e80673244019c0f108dd007e63a801f9ab2007e648801f9756007e253801f8eba007e650801f8e96007e645801f88ca007e2f0801f990e007e531801f8ebe007e438801f90e6007e26f801f97fe007e5f9801f890a007e650801f8bbe007e531801f9916007e3d0801f8482007e5e1801f81e2007e083801f816a007e54c801f993e007e051801f8bae007e0be801f8866007e247801f892e007e123801f8066007e00f815280a331d4028cc9100a32eac028c04500a3129c028c3e500a33284028cc8b00a3298c028c5e100a3321c028c17500a31194028cc9500a3045c028c08b00a30144048c091026f137c09bcbff026f2fcc09bc3ff026f090409bc811026f2f1409bc187026f0a9c649408b9942022e654808b8bc6022a08bcc91022f04dc2fb404587ca011663a804599420116648804597560116645804594c601162f08045990e01160ba804588ca0116654804581fe0116605804581fa011664a8045808a045e23981178bc6045e09b811780a2022e263811680a331d4028cca100a33244028cbab00a3322c028ca6300a31784028cc8700a305d4028c46500a30a5c028c47300a304dc028cca900a3))) (q (ReplayFast.packedGroup 6 0x103e0d4840f8eba103e207834e86230c4464b442d885a10222facc970beb1d742facc6f01b517ce2f98c968b1b10542c645f38eba0c6226cc4d9192d0afe15f8c9680eb323c03acc9f00eb149403a42bf98c60afa11bcca1046f091c11bc3d3046f08dc2f9ca591939073664781cd839a17ce10e825e8bdf040c2f7c38f0bdf106c2454357991e0d5e05083568b83043c2e0c2410b8117860e385e1a0ee1786179833fa1220cfa00ec01d190d0cfe000833e86af323c1abc28106ad0b2616483c48b1b07dc2c6c12d061d0c7e296831e825b04b42c6424d87b2093228ccf330a33146479845df94b2177e4f68aee89b31d7426c45c3992e170e65385c398ea170e002820e8b53329c2d4ca910b510fbe1f785de8b17329c2c5cc630b1730142da42e3994e0b8e62e82e284173ccc105c20b1e61142e726850b8d7e393a217c1b9085f162c0864423885e175a183c4ff19190b8e2fc82e38bde16d20d9c2e303670b9418341859f3e06160f5818585ee06160ef81858152061679281858b7e061678481859e4206167a08185836606162d781859f5e06160e28185883206160fd81858816061664a81859fc206160a18185844a06160fc8185815a06162188185825206162bc818583360616261818487b7142c740435387d206820ecc27103b32de40ecc57503b3323c0ecc1d906a7028412e41ad877a06b664e81ad80ce074a0d1cc8f034709cc0d1c2670347073c646402b991a00ae643802b80ce00ae01c802b8056068a0c2c185035903c60c280f085e7061417941df86a6077a187c30f07b7170c1ed411186a604460c281118b86044208ac30f022b0d4c08ac18502290bae18782eb86a60baa0eec35303b904661a9811882530d4c094400b830a002a095c30f02570d4c09541c7830a071a093c30f024f0d4c093440b830a108a0d0c30f034107160e2840b861e102a2efc30f1f1d175e0c290488b93170c860401180223d0a054c0a91e1d16fe0088f448b670c3c7c945af861e3e5a2c6c185209515e60c2904c8aef170c86145518b864312286c0a91e190ede83a83b7a0b60ede84883b68a173a0c285c1430bad0c460028310827332a409cc1390b1911362d7834e82c7329c0b1c3e502c708e40b1c27102c72dac0b144479922111e5d584479186176a147c5c3051f4194147d061051f41ec147d08f051f111c147c001051f0a3c226c44d0a17430c285c4d50b65116e1ec845b8bc60aca1a8ca5706a1103e2308ca0876f41c419fc5c3067d07fe20781fe867f423419f4389992a0e2609c835a8673322c19cc65709490b361c48c9c838b00440e2c1c5059b0ce4166cc95059b0edc166c2cd1e990ce60088339838a0ce61db8339844a3d2a008c0a90023004478c430f8a1a32420c2c30f030b32740c2c339030b061464f41c59e860712221c79f08872ebc24243c798e20f1e5d3845a86f30de464b43ad80d2074a0edca63078d02d664780b5861202d605a81db814e076e68681da815302a41a9cec706a706a476241ad8b8606b664881ad8a1a06b67cf81ad9e7606b60d881ad9f2606b67d581ad882a06b60fb81ad825a06b682581ad889a06b682481ad885e06b621281ad87d206b620881ad835a15e20c2c3ad030b0d4c64341679922059e434848e81e3170c078d06501e341e4078c44901e33244078c50d01e33e7c078c44d01e3423c078d04901e3111c078c42f01e30a3c078c42501e3430c078c41101e3110c078cfa701e3422c078cf8f01e341d4078c3ef01e3417c078cf3b01e34154078cf3301e33cc4078c0f10a3105760b384e2804f329c013c3e5004f009c0aecc9d02bb23ac0aecc8d02bb341c0aec2b102bb0a8c0aecc9302bb15440aec15d030b142c0c2cc71030b31740c2cca1030b32a40c2c3e1030b140c0c2c1850aef15bc2bbc5850aef17242bbcc9f0aef06dc2bbc48d0aef2a7c645415d992205760ae8577990e15de3c58577861215de65385778b6a15de11c8577872615de12a8577993e15de1388577861a15de239857786da15de11485778a4e15de14c8577991615de1fb85778a1e15de0d485768aa323ac24244c1914a1b9222ec869094d05762da815d8726057624c815c83af295c22e4027804e075e64a81d7991a075e15181d7992613b2013c8eb004f0dc4013c5df004f1784013c027090906de63981b798ea06de65081b7834e0f22013cc91004f1654013cca7004f0234013d19f004f298c013c8eb004f0c24013c5bf004f322c013ce9b004f129c013c5f3004f323c013cf4d004f0894013c027036f2fcc0dbc23f036f16d40dbc393036f072c0dbcc9f036f2a542a840279922009e28680279f3e009e01381b7881606de2ca81b794c606de73381b7a31e06de18781b791d606de10381b798e606de63a81b798ba06de63881b7994206de89081b7a03206de65481b7878a06de0db81d78596075e1ef81d79d8e075e36f81d78dca075e64681d79e32075e05481d78546075e00881d79926075e7db81d79e86075e1e081d790d2075e45081d7914a075e1f981d783d6075e7f081d79e02075e5fb81d79f2e075e17b81d78842075e78681d79332075e4c281d79f5e075e0ef81d78846075e79281d7a0d6075e82a81d78832075e78481d79e7e075e26081d783f2075e79081d787e2075e21881d79e76075e7c981d7a09a) (q (ReplayFast.packedGroup 6 0x3e664880f9975603e646a80f9994203e652b80f988fa03e607c85a19926168615485a18b421836082860d862a05d207ccc9501f3244407cc86901f3172407cc0f501f1172646a85c9994217260eb85c989be172643884a682d7323c0b5c5c902d705ac306cc8d0c0b3244302c8e10c0b2eac302c27d0c0b0f24302c2a30c0b0234302cc930c0b325422e45d790d2129a0b5cc8d02d7323c0b5cc9102d72eac0b5c60502d7181c0b5c8d502d7164c0b5c5c902d7175c0b5cc9f02d70a8c0b5c16b0c1b324c306ca9f0c1b0954306c3ad0c1b141c306cc390c1b302430545d7991e175e2e485d784fa175e64885d79756175e46a85d68c0f126424f4605991a181613886059922181646a86058b9218165d58605991e181613e86058bde181664f860596be141a2f7cc8f0bdf02ac2f7c1d504b9172664885c99756172664785c9992e172646a85c98b26172630285c98c0e17262e485ef991a17be2eb85ef993e17be2f7816b993e05ae648816b975605ae0b5860d869e1836052860d8142183624f849d990e12764ac849d95321276543849d8c3e1276124849d83ca1272305cbc70c1321b40834607992e181e64686079922181e46a86078c0e182664f860996be141a303c2710c0f3244303cbab0c0f323c303c0ab0c0f0754303c28104b9181664886059756181664b8605893218162de85068bdf2a7c24f45d7991e175e29081d4847b08f41a745d19922174624f85d1847e174638c85d182d617461a785d191e208f611e846e8b930a0464645079922141e46a85079756141e531850784aa141e24285078a0e05b22dfc28109cd16ce65085b394ba16ce23e859c8a7f327c29fc6530a7d16be54c840c8af30df464e456f8bde32820f4c1e91919081e65382079752081e54c81f4828b051410343c5878a081a228c451040d0ebe2b783af8af215b20f4c1e9075d163e0e0858f9956163e02c858f8426163e0f4858f801e163e02e829e8af314ac16042e794c632720dcc243037330f40dc4231992e08c647385c2840f081c118c20505cd08b6799822d9e6208b6118822c85e7302c24041c7838e0bca2a7cb610a9f152c2a7c4df0ba10b263ae82c991ce12e20a2c2c919510406265810183d6040674181019d0204060a281008a1b0fd418e43f1991e0fc611a825e80c7018c643401180220fc21f9c5bf07e102a60548f248297143479241298252052a095c12b0bad04be097857887e30fcc2d741b1836216ca0efc3f10b65070e0e181de885f1774217444f91aa163a13cc279192d103e3a5840e836f08140db409b8136153a221c5c9192d068e42a81a2846f0f6411b41cd839a323a057c0af089d101e2218c90875b294c206406f80de329a180c30906010b4e2f682d2827b04f464a417d82fa322a19dc20506750c5613983ac85070bc418a418d850606321dbcca7076f2a7c203435f993a0d7e836835f86be0eda301c8ad097112d648884b48bcf003c14f40df94aa037a2e4c74b0971160683c85818b0241b2279cca109e71184279c3d101cd10c6218857880133234004c4ad00131b8c004c00909e50cfe838833e8a17325c285c00501b506560ca8c868807091c19742d3840a0b4e2f282d38be20b4e65482d38806328209bc13705a71794169c13705a70b4c285c5f119410b4e65482d385a6142e09b850b840a142e2498c8c88933934224ce4f0893142c224c6b1020d0b4e65382d3975632420d6cc87035b028c2674137991a04de09b81ad835a0b4e2f582d399420b4e2fa82d38556324a0d6c5e7035b04dc0d6cc8f035b325c0d6c205035b17240d6c8e7035b00140d6c0db035b12e40d6cc93035b32340d6c273035b32440d6c313035b12140d6cc87035b0c240d6c817035b08fc0d6cc3d035b164c0d6c1ad17f50006224800180020b4e169908e8bcf329c2f3cbab192104de64b8137995204de2f181378bba04de6538137994204de3ae813794ba04de13c8137992e04de10281378b9204de65481378bc604de65081378bce04de52e813791ce04de1dc8137991a04de1398137992604de3018137826e18161d6860586120ffa301cc930c070aa464645e7994e179e5d58c90840b179c102c2051951172664b85c991ce17262e18c8e8633325c18cc75d0633234c18c4295992e0a5645e82948b4f32442d3c79d0b2f2eac24245678932159a1a9c0ad06a510b65af842d96e2043a19dc3e504710b6619d842c827b0b7c09ec13d05b3088416c417d82f605f6668817c840b3174653419b8252066a100c3d3040314b42b941ff9afa327a0fed09103fb42340fec20103fb07fc0fec00103fb08140fe406380c6169a1c8c391194112d60c384b59ab212d21c8ca5907210bde17b81de8aef23242cb41fd8b9207f22a8c5a9193d07f62bb81fd8aa207f21acc85506b3323c1acc0a106b117fe64b85ff91aa083a2fecc970bfb23540c341a3991e068e05081a28a9b153414b45fb992e17ee48e85fb917a12e2116c22d0219165e5df8592896332a4258c383096312c42cbcc030b2f2f3c08344819522120210dc2dd04370b8410dc5970437325410dc21b191d163e1de858f8a06163e2c7816c8aeb09ac2bac5750bf7327c2fdc2710b510d4e0948352898b3284262c4590989073605081cc86a706fc0cdc19b06a70d4c0da45f78252066a237c46f1929) (ReplayFast.packedGroup 6 0x2354021cc75008708fc021c04302070f84241406d91aa01b65d5806d820a01b663a806d80e601b60c6806d861a14da01dcc910077235401dcbab0077129c01dcc8f0077045c01dc0bb0077323401dcc750077327401dc5930077114c01dca630077141c01dc03b00db05b4036cca100db0ef4036c24d00db327c036c04d00db127c036c06d0207159c081c0a10939013616f804d8a3a3252021c04d00873244021cbab0087109c021c04302070e74081c10302a332540a8c00302a30d2c0c7411b9922046e63a811b91aa046e5d5811b84e6046e13e811b8576046e2fe811b894e046e08d814f9922053e16f814f847e053e4788c948177323405dc2710177324405dcc750177235405dcbab0177323c05dc105017702ec0a7cc9d029f0a040a7c14f02a332840a8c75d02a301cc0a8c30d02a329740a8c44f02a307fc18e40bb84e202ee08b80bb992202ee63a80bb91aa02ee5d580bb991e02ee2c980bb88a602ee53180bb8a0e02ee0b680bb96be02ee14080bb877a02ee0e580bb993e02ee12380bb815602ee12680bb8b8a02ee14b80bb894e02ee65080bb82a202ee64a80bb8eba02ee43980bb846e02ee05d8288822f31d408bcc91022f2eac08bc499022f127c08bcc8d01f3324407ccbab01f331d407cc0f9022f09c408bc499022f235408bcc8f022f041408bc507022f327408bc18d022f2da408bc1170393327c0e4c27d03930b8429c418d8b7e0636140818d9942063652e815198ea054646a815182da05461de859c822f126408bcc75022f324408bc8d5022f2eac08bc197022d046e648811b91aa046e63a811b849e046e5d5811b847e046e1f285d0821703341cd40f9893216f2065c10b02a100ee648803b975600ee63a803b91aa00ee01d80cb991e032e52b80cb83ae032e1a880cb991a032e07480cb877a032e14080cb819603e616f80f98b5203e611f80f98aea03e664a80f9993e03e61bf80f9981603e629680f9995203e626f80f989d603e629a80f9823603e643880f9839203e616080f9895203e616384dc81970e0424f406d869e01b654f849e8077324401dcc8f007700ec036cc9700db0b84036c8e100db0a1401ecc97007b2eac01ec3c9007b023401ecd17007b325401ec45d192500ee646803b992200ee46a803b975600ee253803b890a00ee047803b819600ee0c6803b8c0e00ee149803b81f200ee01d803d993a00f6647803d857a00f62df803d850200f61f0803d8a0600f604a803d8a5a00f6036803d82da00f6074803d993e00f6241803d81c200f6087803d8a3a00f601e82c985f60b2215ecc91057b235415ecbab057b129c15ec485057b023c15ec0cb057b063415ec607057b0a4c15ec0f9057b00ec15ecc9d057b323c15ec2bd060300f4180c43706030a64180c2c906030b7c180c23f0603302c64a42c999220b2646a82c997560b2620d82c9894e0b261648301992a0c061ce8301853a0c0628d830186b60c063a5830185e20c0604684b885933244164cc0b047d0af607c82bd81960af601d82bd993a0af664882bd991e0af646a82bd86020af603982bd97560af60c682bd8c0e0af61f08482847b09cc11ec27d047b093c11ec28d0479063e605818f981a063e209829880e72354039cbab00e7129c039c75d00e7156c039ca5d00e70aec039cbf900e701cc0c7cc93031f22940c7c279031f0abc372418d81f20636065818d8076063664e818d991e0636646814f84e2053e648814f91aa053e5d5814f8b7e053e5b4814f96ba053e64f814f87aa053e242814f894e053e047829881f3323407ccca101f3324407cc0cb01f32eac07ccc8f01f303e40a7c14f031b0b840c6c2df031b08fc0c6cc95031b32440c6c8d5031b0b240b5c8f1094d053e648814f9756053e065814f81f2053e650814f991e053e1c0849e822f328408bc175022f1d7408bc55b022f297408bcb9d08d903e665080f9992203e646a80f9819603e601d80f9993a03e664780f984e203e607c811785c2045e08b814f8502053e186814f993e053e6be85b2822f235408bcbab022f05d408bcb950ab503e664780f9994203e61c080f984e203e664880f991aa03e606580f9975603e607c8117850216ca07ccc8f01f32da407ccc9f01f302ac07cc10501f3103c07ac2bb0451032e64780cb98ea032e64b80cb85c2032e3028c8c8077324401dcc8f007705ac01dc2e100770b7c01dcc970077325401dc03b019708fc065cc0b0a0d00ee646803b992200ee5d5803b991e00ee0b5803b85c200ee64b803b91aa00ee16f803b992a00ee07c803b86ca00ee533803b88fa00ee074803b8076032e12680cb993e032e21680cb90e2129a01dcbab0077235401dc36500770a0401dca67007705b401dc1cb0077091c01dc03d0077063401dc5830077053c01dc5870077111401dc27100770c0c01dc47d0077164c01dc2430077325401dcca10077110401dc5c50077047c01dc03b0197010c065c0cb01eb32a407ac5c901eb14d407ac0f5022f16f408bc18f022f126408bc289022f045c15e40cb992a032e48a80cb8196166660285998932166614482bd857a05f207ccc9101f32eac07ccc8f01f305ac07cc2e101f3325c07cc8d501f303e42ccc4530b33141c2ccc5990b4332442d0c24d0b43113c2cd40f9991e03e60b580f985c203e664b80f985be))))) (q (q (q (ReplayFast.packedGroup 6 0x2154091cc7902470ac40914151992a054616e815190aa08c2091c4b509c904862eb8c928237324408dc8d302370b7408dc2b5052d040e648810391a6040e18c81038eba040e16e81038b4a040e11c810382d63252061c855018731e4061cc91018706a4061ccfb0bfd01fe12c8c9280db3274036c0a500db02ac036c0a100db327c036cc8700db2da4036c9ef00db187c036c95900db0eac036c6e300db115c036c24900db11ac036c0c300db2a6403f404d991a0136647804d809a01b6055806d814201b664f806d899a321a026cc8f009b3274026c06d009b0134081cc91020700ec081cbab01f30aac07ccc9301f3324407cc8d301f331e407cc19701f3129c07cc34f01f31d2c07cc38b01f3226c06ac6e501ab3534374406d98f201b6650806d8eba01b61c08390809b3234026c2b70077323c01dcc91007700ec026cc97009b0b84026c8e1009b0a1401e403b80760136648804d97560136647804d91aa013663a804d80da01360b7804d85be0136242804d894e013664a804d86120136047804d90d20136439804d9926013605d804d812a01360b6804d81d201361de804d81c20136087804d809a035664f80d5991a035614080d5849a03560e980d59942035609080d58eba01e205dcc9101772eac05dc0bb01ab08e406acc0b020502ee64880bb975602ee22980bb993a02ee5b480bb96ba02ee64f80bb87aa0a62036cc7500db3244036c8d500db2eac036cc8f00db03e4036c06d017702ec06acca101ab119406ac09501ab05b406ac3bd01ab046c06ac0d5024712ac091c3e102471614091cc9f02470114091c49f02472a7c091ca99024700fc091c2530247054425340d59922035646a80d580da035607c80d598ea03565d580d58176035665080d588ca035604a80d582da03561de80d5991e035664e80d5991a035612680d5993e035606a80fb95320eb206acc9d01ab00ec06ac0f901ab01b406acc7501ab324406acbab01ab02ec06acca101ab119406ac8d501ab025406ac16d01ab0ef406acc8f01ab2fe406ac11b01ab323406ac50701ab129c06acf1901ab41ac06ad12101ab463c06ac23f01ab093406ac24301ab45cc06acc9101ab0f9406ac0fb01ab300406acc0b01ab302406ad16901ab32a406acc9501ab182c06acc9301ab0a8c06ac3c301ab0bbc06ad01701ab087406ac21501ab0ebc06ac24701a9046e1408c8c8177324405dc8d501772eac05dcc8f0177121405dcc8d01770c2405dc2810177148405dc5a9193d01b607c806d98ea01b6648806d975601b605d806d812a01b206fcc8d01bf324406fc10f01bf100406fc00701bf321c06fc06701bf068c06fc1d301bf13c411a406d992201b646a806d98ea01b65d5806d88a601b664e806d807601b6647806d991a01b607c806d850201b605d806d831a01b60b6806d97f201b6242806d894e01b6047806d853201b60e4806d80da037e06f811b98ea08fa06fcca101bf324406fc3e501bf302c06fc53301bf0f8406fcc9501bf006406fc29d06ed01b664f806d992201b646a806d975601b6253806d877a01b65d0806c81ab327c06ac43f01ab425c06acc9101ab302406acc0101ab03f406acc0b01ab32a406ac3c501ab0b2c06ac47501ab11c406ac0d501bf10f406fce6701bf321c06fc0df02370e6c08dc4490237182c08dca9f0237324c08dcfb90237467c08dce9d023707bc08dc1850a4501b6648806d91aa01b65d5806d991a01b6117806d98ea01b62fe806d85e201b644e806d823601b6649806d824601b661c806d83a601b6543806d953201b6034806d8dc601b605f806c839332440e4cbab039331d40e4c8d50393323c0e4c453039332740e4c0f9039332340e4c281039308bc0e4c0bb039306340e4c4a7039314240e4c0450393127c0e4ca9d02a1063646a818d97560636646818d845e063663a80728237324408dc8f10237046c0bac29d1929046e650811b87ca046e478811b86ee046e1f0801881f303e408dcc8d023709c408dcc910237235408dcbab0237323c08dc22f02370a0408dc5210237327c08dcb5f023735f408dc5070237063464e40f998ea03e664880f991aa03e65d580f9991e03e622980f996d203e664e80f9993e03e61ea80f982da03e65ca80f9991a03e611780f981f2046e114811b84fa046e0ba811b851a142208bc1d3192502ee24c849e8077324401dcc8f007700ec05dcc9701770b8405dc8e101770a1401e403b817600ee08b803b992200ee63a803b91aa00ee5d5803b991e00ee646803b820a00ee08d803b894e00ee01d81c9812a072629681c9893e072602281c98b8e0546646815198ea054646a8151975605460b6815197f205461de81518c160546649815183a60546665815180d205460f281518dc601b6040810680871524654403b8076010e648804391aa010e5d58043890a010e2538043811e010e6478043822e010e05d8043991a010e08d804398ea010e03680439942010e27380438086054616f8151847e054664a81519816054643981038532040e52a818e8087323c021c117008702ec021cc8d0087046c021c03b00873244021c8d500872eac021c105008731d4021c25d0087127c021c5ef00870284021cc9f0087321c021ca9900872a7c021c17d00873244021cc8d008701b4021c50500873284021c4e70087) (ReplayFast.packedGroup 6 0x53e241814f8b9e053e5d0814f89ae053e234814f993a053e529814f83c612c209ac433026b10dc03641239922048e64a8123853a048e0778123810e048e647812391d6048e08281239942048e63c8123832e048e16f81238562048e0c3812385e2048e07c812386b6048e00c812382b6048e14081238abe097207cc3e5047103be2f58ca081bb323c06ec2df01bb324406ec2f101bb08ac06ec2f902f10366475848481870554061c35b01870f9411c40bb85be02ee65080bb86d602ee28280bb843202ee21b80bb80da040a04cc2b71919021e63c80879922021e5b580878132021e5d5808791aa021e06180878612021e3c480878f3a021e6468087990e021e04380bb817603661a880d9993a036652e80d98532036660580d985e6036661c80d9993e03663ae80d98146036626780d9803e036625380d9841a036643982888177324405dc85501772dac05dc09901772eac05dc8d50177328405dc0870177037405dc0d9017731e405dc1ab0177030c05dc7890177129c05dc8730175037664880dd91aa0c42043cc91010f030c043c79d010f321c043cc8d010f1e24043c309010f0264043c8d5010f2eac043cb6b010f2154043cc79010f021c06ec35101bb327406ec06701bb03bc06ec0f901bb06b406ecc9f01bb120406ec9f501bb2a4406eca5d01bb0a6406ec12301bb158c06e41239922048e3ce8123990e048e6468123814a048e05081238522048e07f81238546048e12081238aa6324a07ccc9101f3235407cc01f01f3129c07cc75d01f3297407cc20d01f31b9407cc081012103be64880ef98f203be04380ef90aa03be2ff875c810f3254043cc91010f030c043c099010f2354043cbab010f021c077c85501df31e4077cca101df06ac077c19701df03e4077c12301df03bc09ac181026b17c409ac453026b0e9c64e40ef992203be5d580ef994203be0cb80ef835603be3ce80ef990e03be3c480ef96d603be05280ef814203be05180ef826e03be14880ef993e03be09a80ef82f603be0de80ef81fe03be12080ef81de0a6209ac137026b328409ac1ab026b114c09acc9d026b0f841d24123992a048e04c81239922048e07c8123811a048e5d5812398f2048e6508123832e048e42a812391aa048e0d581238186048e3ce8123990e048e6468123810e048e6618123894e048e2298123853a048e64e81238652048e1d3812382c60d6a07ccc9101f3235418840ef886e03be59080ef86c603be5fd80ef81de2e9206cc5e901b3125c65440c39922030e5d580c391aa121204ccc9101330264061c0c301b30ca418c40c38132030e2f58ca0813323ac04cc855013331e404cc09901870c9c1084099991a026604c80c3856217ca04cc855013331e404cc09901870ac4061c29b01870aac64940998562026604c80c38246030e63c80c39942030e0cb80c38906030e06180d987c23272061c85501873244061cc790187061c061c28d0187030c06cc79d01b3321c06cc78901b3325406ccb6b01b3026406cc12301b3328406cc19701b30dac06cc08701b30aac06cc2b701b3129c06ccc9301b30a5406cc89d01b332a406cc4c501b311d406cc0d901f310f407cc0f9026b029409ac291026b0cc40ed40c38246121204ccc8d01330ac404ccc7901330264061c85501870a6c061c2ab1925026604c80c3856217ca04cc0c30133325404cc1230133021c04ccb6b0133215404ccc790133328404cc4330133065c04cc41d013310a404ccc9d0133026409ac2b1056902260448135992a04d614e8135913604d60408135925a04d60c88135874624ba04cc38d0133324404cc51b0133026409ac0a5026b330c09ac5570269048e5d58c9082370364081c459020705040bc40d98142036621e844c81873254061c595018731e4061c8550187083c061c4c701873274061ca670187021c061cb6b018717cc061c28d01873284061c43901871074061c429018701b4061c38d013305fc04cc1790133126404cc5590133118404cc459013314fc04cc43d190d021e5b5808790aa021e63c80879922021e0438099826e026619080999756026646a80998bfa02660a784a6810f048c043cc79010f3244043c08701332eac04cc8d50133121404cc79f0133143c04cc0e90133086c04cc8550133324404cc8d50b85021e64680879922021e469808782d6021e04380998132030e1558c928133324404cc869094d021e09180879922021e63c808796d6021e08180879942021e2198087993a021e21480878872021e0cb80878a1e021e46980878186021e42a8087992a021e67b808785ba021e1898087890a021e2538087841e021e0c38087851a021e11c8087990e021e3cf8087853a021e04380998eb20266178809987ca026616780998132036626d8c9281330bc404ccca10133324404cc8d30133247404cc89b013332a404cc6e30133186404cc09901b3036408dc15302370e3c0a8409990aa026608d8099876602660518099880a02663ff8099993e026604c81ec82d72eac64841518aaa1252091cb6b02472154091cc7902473244091cbab02472354091c12302a304dc0a8c32102a3129c0a8c14f030d048e64881238246054646a815197560546061815196d6054663c815188a605460818151993a05466508151832e05461f0848282473234091c1510247)) (q (ReplayFast.packedGroup 6 0x235402dc00700b70afc02dc5e319510136646804d99220136650804d98f20136020804d97560136043804d91aa0136003804d991e013621b804d82da01361de804d809a016e5ca805b80b60176649805d90d2129a02dc27300b7324402dcbab00b70d9402dcc9d00b7041402dc43700b7074c02dc06700b7321c02dc34b00b70a6402dcc0b047d013663c804d9756013646a804d886e01360c3804d894e0136438804d91e201361b682988083001c020cc9100832354020c041009b00fc646402b80560a5a020cbab192100fe1558120806332a4018cc0500632454018cc79006321c4018c87300630c8c018c343006303041c14007810e001e647800798f2001e6488007992a001e16f800791d6001e0038031806200fe195803f845200fe646803f97560412018cca10063001c018cb690063327c018c4610063021c018cc8f006302ac018c271006323ac018cc9500630b7c018cc7900633244018c03f006310dc018c031008305b4020cbab00832cdc020cc8d00833274020c39d008305e4020c22f00831d2c07a4031886e00c60438031991e00c616f8031887200c62198031883a00c62148031993a00c61c6803182f200c621a8031990e00c61ac80318062323201fc007007f2da401fcc9f007f166c01fc007007f021c01fcc8f007f325401fc2df007f00fc020c309008315a4114403f91d600fe648803f97561212003cc91000f2eac003403198f200c615882b480570b7c015c0a10057040c21e4019993a00666468019994200660d28019833200666478019992a006616f8019827a00661ad801985ae00660ab8019873a00661118019842e006612e80198796163a007c5270c11001e00780079922001e650800798f2001e0cb800791d6001e0438007991e001e64a800785be001e0038019807600660d48019835600661958019850600660cf8019833200660d28019870e00660d3801990920066646801988a6006612a8019820a00662428019993a00660478019853a006609e8019803200ae654802b811200ae07c802b8dca00ae374802b88de00ae1ad802b886e00ae034802b844600ae10e802b842e00ae0ab802b879600ae0e0802b84ba00ae655802b805607a200cc08f003331e400cc4530033327400ccc910033021c00ccc8f0033323400cc1050033325400cc2df003313a400cc5fb0033324c00cc0df0033300411c400791d6001e0438007991e001e64a800785be001e63c80079922001e19d8007890a001e25380078612001e14e8007800e00661958019850600661ad801982ae00662ae825c800f3234003c8eb000f129c003c485000f001c00cc019195100ae02e802b8bce084a00cc5e31941001e475800798f2001e0078007810e001e6478007992a001e16f80079922001e2748007800e00662ae801986b200666438019880200666008238800f31e4003c8eb000f003c003c4e9000f114c003cc9d000f3244003cc95000f0a74003c08f000f0cec003cca1000f065c003c087000f323c003c2df000f0064003c46f000f088c003c031000f08f4003c0070057176408740078612001e6488007800e00ae1e3802b8f4a00ae5df802b990e00ae649802b814200aa018cc950063021c018cc8f00630b7c018c33b006331e4018c8eb00630064018c35b00630c24018c15b00631574018c56904b900661788019862e061a007cc8d001f0264007cca1001f23ac007c0ef001f003c00cc4a70033069c00ccc91003331e400cc38700330a0c00cc32b003306a400cc0870033323c00cc1050033065c00ccc9500330b7c00cc29d00330064018c2ab0063342c018cc93006317ec018c89b00631ba4018c6e5006303e4018c06900633534018c46f00630d6c018c21300633274018c22300630874018c157006304e4018c05f0063016c018c2d9021900666478019992a006616f80c2801f03bc007c087001f323c007cca1001f31e4007c197001f3254007c2df001f003c00cc4d70099003e648800f992a003e475800f894e003e14e800f81de003e043800f991e003e082800f8132003e650800f98f2003e0cb800f85be003e091800f84e6003e158800f8556003e685800f9926003e0b2800f807e003e07c800f80da003e133800f81ba003e10b800f8442003e1ad800f8712003e0af800f8032003e0a0800f8266003e09c800f8176003e10c800f823a003e072800f8082003e018800f990e003e00780c5993a031630f80c5815e031608380c5893e0316062823881b3327c06cca8701b3042c61c400f820a003e650800f8b3e003e1f1800f993e003e655800f80b2003e24f800f89a2003e543800f801e036608380d9853e03661f680ae80db3284036c08700db323c036c8eb00db04d4036c3eb00db135c036c0ab00db327c036c0a100db321c036c0a500db3274036c06d01b3187c06cc95901b302bc269403f98f200fe01f80d987ca08e201fcc91007f23ac01fc4a7007f0ac401fc087007f323c01fcc95007f0aac01fc123007f026401fcc93007f31e401fc5fb007f1d2c01fc91d007f059401fc273007f0a7401fc0d9007f023c01fc0ef007f041401fcca1007f065c01fc2df007f053c01fc03f02a3157c12e414f9926053e64a814f85be053e650814f9922053e050814f82b6053e643814f86b6053e3d2814f8646053e09a814f86d6) (q (ReplayFast.packedGroup 6 0x7e4005c0a900173cfc005c1df00173eac005c415001707dc005c12f00170714005c4210017002c020c12d00834194020c43b008304a4020cf2100833cec020c3ef00833e9c020c41100831094020c42300834184020c28f008341ec020c5e1008310fc020c1bf0083174c0cd4031991e00c616f8030805700ac020c2b7191900ae646802b856200ae648802b80be00ae469802b805601066478041862601066438041890a01062538041811e010602680418082016e02d805d9952017602e806d8a16324a02ec2ab1919016e64f805b9942016e003805b991a016e648805b991e016e13d805b80b6017602e806d8556324a02ec5fb00bb0174036c1a90559016e64f805b991a016e648805b91a6016e650805b8b6e016e2cd805b82d2016e0d4805b8506016e1c3805b8356016e06a805b812e0222020c04100b70aac646404180be01060158041992201064698041991e0106019804183ea010654c80419942010613d8041992601060b280418742010608380418082016e26b805b835212f2020cc910083234c020cc9d0083001406a402b991a00ae158802b80be00ae648802b91a600ae242802b8056010640c823080573284015c04d0057017c015cc910057234c015c4850057129c015cc8d00570104015c00700570934015cc9f005716d4015c3e500570a04015cc9500570b7c015c29d00570c24015c05b005732a4015cc0300573004015c02b00db321c036c40100db0494036c03100db0294036c06d00e716fc039c3e100e709c4039c24500e71194039c2d100e7055c241406d990e01b664e806d92b201b630f806d849201b6042806d86fa01b6371806d8b5e01b61d0806d89b6324a015c5b50057300c015c2df00573244015c0a100570d5c015c2710057127c015c4650057136c015ca9900572a7c015cc9300570594015c5fb0057041c015c1a90057047c015405b9942016e026805b80be016e648805b91a6016e242805b894e016e646805b800e016e126805b993e016e2da805b87ca016e047805b992a016e14e805b8612016e043805b993a016e02d806d987e01b660081da80b7324402dc00700b7013402dc05f00b7234c02dc48500b70c2402dcc9500b7129c02dc29d00b7323402dcca100b7093402dcc9f00b716d402dc3e500b7021c02dc28100b70b7c02dc26500b7010402dc05b00db321c036c0a100db0734036c1d900db097c036c06d00e7127c039c46500e70a0c039c2c500e5021e1408087992a021e16f80879942021e2df808784da021e13880878a56021e29d808788ca021e11a80878062021e2a184d680b7328402dcc9100b7017c02dc00700b7323402dc24d00b7327c02dc5b500b7234c02dcc9d00b7121402dc4a700b7023c02dc2ab00b7324c02dc16500b7298c02dcc9d00b7187c02dc0af00b716bc02dc6e300b7041c02dc8a500b730240ed4041992201060038041849a010664f80418b6a01061f280418502010664a804185be01060478041853a01064698041886e010620e8041885201062198041871a010616a804185a2010617880418506010610e80418082016e654805b9806016e600805b8562016a039ca9f02f1016e64e805b85be016e184805b9922016e0c3805b85f2016e40c805b80b601ce643807392b201ce30f80738b5e01ce20080738dc601ce0928073810201ce0188073820e01ce1228073817a01ce2d8846a808310cc020cc9d00831074020c4370083327c020cc91008306cc020c3af00830bbc020c4b900830be4020c24700831284020cc930083016c020c04100e7321c039c6cf00e71aec039c8a500e72564039c5af00e711a4039c07f00e711ac039c0d900e703ac216406d992a01b61ad806d885e01b609c806d869201b622f806d8af601b6072840880bf2eac648405d852a01762e6805d84e609aa02dc2df00b7028408d404d991a0136648804d91a601365d5803e808310dc020c41d008310cc020cc9d00831b8c020c61f0083321c020c0a10055001e47580078082001e003804d809a016e043805b991e016e648805b890a016e184805b98f2016e0398c8c809b3234026c2b7009b31e4026c087009b323c026c04d00b7323402dc04100b7016c02ec2bb00bb041402ec22900bb001c02ec49f00bb2a1402eca8f00bb136c02ecc9300bb05940ae405b9922016e020805b810e016e647805b85be016e01f8c94809b001c3ae404197563242018cc8f00630974018c52b07e1001e63c80079922001e6508007800e00c60188041870e0106469804183560106020804d91e201365cd823e80833244020c8d300832eac2534031800e00c66508031810e00c66478031992200c60208031807600c65d5803191aa00c6018804d85c20136196804d8bd20136654804d86fe0136114804d86121212018c05b00630134018cc9100630104018c8d500632eac018c007006331e4018ca6300632954018cc9d00630174018c871006321cc018c18f00633244018cbab0063001c018cc79006308e4018c5b500630e4c018cb650063327c018c4f300610176648805d9756017646a84a680b7010402dcc9100b72eac02dc8d500b7016c02ec16d00bb2e5402ecc7900bb001c02ec05d00bf21c402fc29900bf302c11f405d9922017646a805d9756129a02dcc9100b7328402dc04100b7021c02dc03b00b7) (ReplayFast.packedGroup 6 0x31ec00ac01500673234019c105006700cc021c03f00872974021c44f00872fe4021c6e5008701e4021c1d30087324c021c3290c0500fe646803f800a00fe2f6803f8bba00fe654803f8bea00fe1558c9280670054019cc8f00670014019c007006700ec019c02d006700dc019c033193d00de6468037992200de6478037820a00de290803785be00de01f8c9480673234019c007006713fc019c00500671d74019cc7b00672a44019c5a900670a94019c27100673274019ca5d0a1900b6646802d89fe00b6082802d8eba00b663d802d863e00b664f802d952200b62d4802d8b6a00b6138802d87ea00b664e802d94b200b607d802d8bbe00b603c802d819200b60e984ee802b2eac6484005994200166488005800a005609b80158be200565d5801591aa005600a802d890a00b640c82308057324c015c4b700572efc015c91d04b500560028015826e0056646801585020056648801591aa00565d58015890a005625380158612005600a802b805600b664f802d815600b61a6802d85be00b664a802d90d200b61548c9280573284015c01500573244015c005005717ac015cbab00572354015c4850057129c015c08f00573234015c5e3005732a4015c205005716d4015cc0300573004015c01900570aa4015cc9300572efc015c91d04b500566488015800e00566508015800a00562f580159756005646a8015890a00561848015894e00567a68015826e00566468015850200568c78015a33e00562f1801588a200561ef80158be2005680b8015995200566958015840a005689080159cce00560158015993e005684c801588c2005605580158a5a00561a6801580ea00561318015876200561ba801585be005600a802d992a00b6434802d86f200b648a802d980a00b61bf802d992600b60d4802d81c600b6019802d8a0600b6100802d866a00b60e9802d82b200b6016803780b200de1bd803780e200de23d838280673284019c00700670014019c5f10067405c019cfdf00673244019c5eb00672eac019c8d50067129c019cc95006721a4019cfb900673e7c019cf1900673234019cc93006707bc019c14b00670fcc019cfaf00671064019c1f9006710c4019d1730067463c019d19f0067178c019c45100670f7c019cca900671214019c08f00670dfc019c0e3006712fc019c13100670714019c4210067102c019c20500670de4019c74b00673a74019c1a900671584019c87300673014019c91500670054019c137006714b4019c461006717e4019c281006734ac019d12100673274019d06b0067164c019c50700670d1c019ca630067130c019cbbb00670e64019c0f3006703dc019c16d00671464019c4b300670e0c019d08300670ef4019cf3f0067031c019c5730067077c019c107006700dc019c02d00673eac019c11d00671054019c101006707dc019c2f7006704b4019cf0900673c84019c0f10067443c019c5450067012c019c477006704ec019c18b006705f4019c39f00670c14019c43d00670d54019c23b00670624019c053046500ae733802b992200ae5d5802b91aa00ae242802b894e00ae047802b861200ae7cf802b838a00ae003802b991a00ae140802b9e3200ae8b9802b8b6a00ae2c5802b980600ae600802b992a00ae7f0802b8a0e00ae0a1802b844a00ae64e802ba0da00ae265802b802200ae281802b9f5e00ae215802b881600ae00c802b94aa00ae171802b889200ae0b2802b810200ae056802b992600ae7dc802b838600ae0f7802b83a600ae20c802b815200ae784802b80d200ae033802b83f200ae79f802b9e4200ae374802b990e00ae0ca802b886200ae0ef802b9e7600ae3a5802b8f4a00ae200802b898600ae7d5802b87de00ae74e802b897e00ae5dd802b882a00ae7d3802b85d600ae08a802b824e00ae098802b82ee00ae0fb802b882200ae0f9802b81d600ae096802b825600ae82a802ba0ca00ae82f802b838e00ae83c802ba0ea07f200cc8d500332eac00cc16d003303a400cc0e1021d00166488005800a00661de8019991a006627f80198a06006664e80199756006646a801998ea00665f98a62800b3244002cbab000b2354002c485000b00ac002cca1000b001400cc19f0033324400ccbab003331d400cc03b003309ec00cc0650033327400cc8d50033164c00cc01f00331e2400cc79d0033321c00cc0190067324c019cbc500672f1c019c54b00670904019c49f006708e4019c0450067302c019cc95006700cc021c107088d00ce1038033953a153200cc2a919190016015800598ea0016648800591aa00165d580059942001612a8005890a00161848005803200160028033862600ce6438033991a00ce0458033806200ce0e98033992600ce0b28033897a00ce0208033886e00ce531803394aa00ce0b48033820e00ce0198c9e808313045fc403180f200c603382e68033324400cc02b00332eac00cc8d50033121400cc3090033095400cc08f003331d400ccca10033001c00ccc8f003300ec00cc32b00330a0c00cc387003333f400ccc8d0033093400ccc9f003316d400cc3e5003323c400ccc9500330a7400cc2df00330ddc00cc2d70033055c00cc21d0033097400cc031003314ac00cc125003306e400cc1770033164c00cc0e100330064021402b98ea00aa005c01100173ebc005c4190017)))) (q (q (ReplayFast.packedGroup 6 0x144019c2710067329c019cc7500672eac019c0450067121c019c0c10065030e64e80c38176030e64680c3856e030e15480c3855e030e64980c39af2030e64880c38076030e65380c39756030e63a80c382ee030e25380c3913a12e2060cc91018309dc2ed40bf98d217ea05eca5d017b298c05ec2f5194100ce0198c86817702f405dc0bb192502f664880bd817a02fe5d58ca6817b00ec05ec8e7017b12f405ec019017b322c05ec485017b129c05ec815017b0fdc05ec489017b1b9405ec56b017b2a7465340bb84e602ee64680bb807602ee00c80bb91ce02ee05d80bd992202f665380bd98ea02f62d380bd975602f664380bd80ea02f601880bd902a02f60e980bd891202f61b980bd8a0602f61dc80bd80c602f66a68c9c8177324405dc3090177121405dcbab194d02e615980b987520f5a01dcca70075026e64f809b90da026e04d80b984ea0742055ce83015714bc740404f992a013e2dd804f809e00ba051cba901472a741c940a1953a021a04cd0630133416c04cd079067d02466868262811741dc045d0750117135482d40879516041a042c0050b7101f6649807d854601f664b807d98ea329a03cc65700f3193c03cc33d191d01d6648807591ba1212039cbb1081901c674180719d0201c637b811280db2454221406b844601ae10e806b874201ae646806b8dd201ae271806b81aa01ae034806b8a1e01ae64e806b87a201ae0e0806b842601ae166806b865e01ae035806d866a08d200ac273002b0a1415a401187b200461d080118bc6004625e80118dd20046372801181aa0046083801180d200462878011993a00460018011829200462818011802a15ba000c1eb00030bdc000c0a900033cfc000c1df00033eac000c415000307dc000c12d00033c24000cf2100033cec000c3ef00033e9c000c41100031094000c42300034184000c01100033ebc000c419000307e4000c43100030714000c42b0003102c000d065000310ec000c03700030004036c35f00db1784036c14706a5019602e856a80c71ba4031c6df00c702cc031c0b900f9017e645805f953e0f3a02ecc8b00bb2a7424440598932016654a8059953e016602c8c9e80b70efc6474059994201662f5845480a71c04029c4c918390136357804d8d76172a025c5d30097324c025c1ef1919010e0f38c8c807f2a741fe403b800a00ee645874a8073329c01cc0050073322c01ccc79076d00de8328580805f0d6c017cd0d059d00a652e80e8800f3244003c0070079007e64b8019800a329a00acc9d002b109c00ac3d1002b0ccc197400591d600160028015802a00661398019991a006614584d8802b005400ccc91003300dc00ccbab003300e400cc01f00330064014c029005f04dc017c0ab005f00fc017c005005f1214017c5a7005f111c017c309005f1e24017c063005f00bc64e4039803200e60148039826e00e66488039975600e601f8039992200e62428039894e00e6184803990d200e617d852080533244014cbab005300a41ff402f98f600be2c9802f94ae00be5e3802f8a9e0242014c019005300fc014cc91005300dc014cbab00530054014c005005331ec014c00700530c24014c03b0053007c014c79d00533234014cc870053113c014c1ad0053028c014c06100533274014c02f005300e4014c213005315dc014c345005300a427e403b991e00ee290803b8076010e170804385be010e0d48043843e325200ccc9100332eac00cc005003331ec00ccc9f003309fc00c402d877600b6029849a8033324400ccbab0033121400ccc91003300dc00ccbab0033001400ccc7b0033327c00ccc8f0033010c00ccc9500330b7c00cc02d0033323400cc3570033321c00cc78b00332a4400cc5bd0033006452e40439922010e5d58043807e010e43484a6807f005401fcc93007f0aa46464037991a00de15b8014805b09c4016c52d0aa100566488015800a00563ae8015805a005652e801598f600565d5801585fe00561de8015802a00de1958037991a00de03c8037809600de1848484805b00fc016cc8d005b13fc016c059005b0014016cc7b005b0054016c32b005b1d74016c02d006f010c01bc27f006f297c01bca59006f013464f402d800e00b6646802d89fe00b602c802d800a00b663d802d802a00b6195802d991e00b601b802d805a016e64f805b9522016e2d4805b84e2016e52e859c80b32eac64840538682327200ac005002b0054029c27300a70c9426c404b8eba012e52e804b83a6012e649804b8082129a021cc8d00871b94021c0790087010c025c3090909010e646804383a6010e15880439926010e25c80439136129a00acc8d002b0054021c00500871d74021cc91008731ec021c04300972eac025ca5d0097113c025cbf9009703a4025c6e5009701e4025c485009702fc025cbab009731ec025c30900971e24025c1d30097152c025cc930097111c0484043991a010e00a8043800a010e63d8043860e010e021804b84fe012e64f804b8096014e52f805394b20136019804d8626321a025cc8d00970ac4025cc9100970014025c75d00971b94025cc7b0097083c025c4b90097012c026cc93009b089c026c6bb009b226c026c091009b205c44b404b85563232021cbab192100ce64e803380ce00ce19b8510802b323c00ac005002b1d7400acc91002b) (q (ReplayFast.packedGroup 6 0xe64a80039916000e1db8003993e000e6538003993a000e070800383aa000e04b800384e6000e64980039952000e04480038dca000e3748003817e000e1fb800394ba000e0348003862a000e0118003814a000e30080039942000e1de800380060036041800d990e00361e8800d86d20036257800d866e0036050800d8542003624c800d806a003615c800d876a003607c800d801a004e024801381ce004e0278013802600860178021804200960a6802581960422011cca700470fdc011c0b300471804011c0a1190d006604a8500802f239c00bcca7002f005c00cc30901dd005e00c80179916005e1938017813e005e64780178352005e4738017994e005e1958017802e008e011802584ba0096079802597563242011c0190047322c011c09f0047239c011c4b900470ad4011c01900470294011c05d0047323c011cc8b0047239c011c489004702d4011c37300472a7c011ca8b00473284011c0630047327c011c0a70047016c011cc8700473234011c61f00473274011c50300470c54011cc9300472444011c06b1929005e00c80179916005e1938017813e005e64780178352005e4738017856a005e65380178506005e1958017804a005e052801784ae005e00b802382e2008e2448023816a008e02e802386e6008e54f80239516008e650802380c6008e64f8023814e008e1ec80238126008e6468023990e008e03480238c3e008e64e80238a06008e18a80238426008e649802381b6008e27180239952008e05f80238bc6008e2458023865e008e28a80238796008e0118057866a015e0f082c0804b239c012c4b9004b0064012cc8b004b027c012cc8f004b3244012c2b5004b329c012c0f1004b129c012c0e1004b03cc012c263004b3434012cc95004b2444012c379004b23c4012c8ef004b21cc012cc93004b32a4012c393004b08e4012c5b5004b0374012c499004b2a2c012ca9d004b2e6c012cc9f004b3284012c107004b0f64012c5e3004b0dd4012c047004b15c4012c3bd004b015c012c02501eb0da407ac2a101eb1afc07aca490dc903ce65380f384e203ce29680f38a7a127a078cbab192103be2cb8c9081cb098c072cd0d1929038643a8174803f007c069cc9301a73244069cca701a72eac16940d19182225a058cc930163329c058cc9101633254058c86904a9010e77f804380863c02025c0d10097034c025408ba0c2022a051c0a3194d01b60368c96813f00cc058409d813a027a06fcca701bf2a5424f40dd800a037664580dd952a119a06ccc8701b3323406ccc9d01b3019c31740d7992a035e1b8819280130024649409b910a026a01ec03d1921003e158800e80c31704648403180c200c2050cb6b014101b6473806c805f00bc64a40638e12018a05ac0050afd027e04f80b481ab0c2424240c38bca030a064c1eb01930bdc064cf0901933c84064cf3b01930f74064cf31019317dc064c2c301933a0405640c7890a031e04784a68187030c063c5f11941030e65480c3991a030e6388492800f3244003cbab000d02d61ed80b58156322a050c27101432da405040b3847202ce24f80b3816616aa050c0b5193d001e00380a185623232003cc71000f23ac003c0070143322c050cc8d01430a8c050cc93014301d4050c1650143123c050c5270143154c050c08f014302ec050c0a1093d02ee5ae80ba800f030c003cc8d000f3244003c8eb000f341c003c2a3000f324c003c4a7000f001c063c8690b59030e63880c391d6030e67780c38186031e06083fa8187030c063cc8f018f2dac063ccef018f06a4063cc71018f23ac063cc8b018f3244063cc8d018f0834063c4a7018f0a8c063cc93018f0104063ca55018f003c062ca8b0189030e0618c8c818b12bc062cc39018b020c1b340c38636030e67780c38616030e0d480c398e2030e47580c38546030e64980c39922030e01380c38a4e030e06080c39916030e24780c38082030e1ae80c394aa030e29780c3801e030e54584ae818306a4060c51701830104253400f8546003e649800e817f297c05fc437194102ee5b2810e8023233c008cca10023322c008c49900232a2c008ca9d00232a7c008cc9f0023004464640b191ce0ad204ac8cf097901be646806f83aa0c52028c05100df0abc037c03300df083c037cc75194d0146653805182c20146019805184620146653805198ea014600c805199160146028806f80de025624c8095953a025654580958032025664580958e96025647380958546025619380959926025604a84e280df329c037c49f03750146028806f995201be648806f806601be03780b18be208c2037c8d500df0814037c03300df3284037c75d00df083c037ca5d00df17b4037cca700df0214037cbab00df128c0584051806601462f28230806700cc028cc75194d01162f880458bc601160228ca8807706fc01dc127007715f47f04033817600ce6468033856e00ce648803391aa00ce019803b817600ee01d8051991a01461548051855e01466498051897201466538051992201465d58051879a014644e84a6808b232406b403391d600ce6468033817600ce1578033803e00ce0198045993e0116648804580de322a019cc9100673234019c0c30067140c019c0bb00670bf4019c03b00670f4c019c2a900670abc019cc93006702fc019cca90067) (ReplayFast.packedGroup 6 0x294015c223005700ac018c1cf006301e4018cc870063327c018c03104c100ae052802b84d200ae01580338a4a327a018c0050b1100ae01d802b814a00ae32b82668007000c648400f81e600ea001cca700072eac001c03b0007000c007cc8f001f239c007c74b001f01446464003800a000e01d8003801e000e4738003809e000e3a5800381e6000e001802b85da00ae257802b893e00ae1c9802b904a00ae47c802b992a00ae0228484800700ec001cca70007239c001c08500073284001c02b00070ad4001c5f1000500ae01d802b800a00ae653802b810a00ae650802b953a00ae545802b81e600ae007802b806200ae473802b809e00ae3a5802b806600ae49b802b800600ae2f5802b8bc600ae0b9802b995200ae1de802b80da00ae2fc802b8056012664a8049820e012603780498dd601260328049810201260228896800700ec001cca700072a7c001cc9f0007000c024c08500933284024c3d9009303cc024c0310093239c024c04f009315b4024c3bd009305cc024c4ff1919003e01d800f994e003e473800f809e003e3a5800f92a6003e25c800f8066003e647800f80ae003e001800f81e6003e02d800f993e003e0078049810a012665080498be201261ec804980b215b2007c03b001f1d2c007c8e7001f254c007c033001f323c007c057001f03cc007c04f001f003c024405b8076016e3a5805b91ce016e4a9805b8066016e647805b80ae016e653805b81e6016e027805b953e016e007804880b3329c02cc03100b30ef402cc17300b313fc646400f8076003e002800f80ae003e3a5800f91ce003e4a9800f8066003e647800f809e003a02bcbab194d00c66538031975600c601d803180b200c60178031991e00c6079803191ce00c602780318e9600c652e8031949200c665080318062015e2f180579952015e036805780ae3252018c005006300ec018ca6300633274018cca700630164018c02f0063323c018c003006303cc018c74b006300c402dc05f00b7327c02dc8e700b7013c02dc30d1919016602d8059806201666538059926e016602c805d80760176001805d88fe323a02cc03100b3298c02cca5d00b3327402ccca100b317c402cc05900bb001402ec03b00bb1d2c02ecca700bb017c02ecc9f00bb239c02ec04f00bb03cc02ec30d1919016e002805b8076016e3a5805b994e016e018805b80be016e64f805b91ce016e027805b92a6016e25c805b8066016e647805b8006016e079805b94c6016e52e805b993a016e650805b8be2016e1868c8c806300c402cc03b00b3323c02cc8e700b31d2c02cc051191900c60188c8680af001402bc4a700af121402bc3f700af2084022c0a5008b0c24022c09108e500c6531803194ba00c664e8031994200c601d8031994e00c602b8031975600c6079803191ce00c602780318e9600c664680318b7e00c60188045839e01162818045808a045a02bc03b00af2eac001404f8076013e139804f864a0ad2020c041004501260028049891201262398484807b001474d403b991600160028ca6805b0eec016c395005b00b420140399182059200fc1df003f17540d84005803e00160028039992e00e61518c8c803f001400fcc97003f02c400fc2dd003f324c00fcc91003f007c01cc19d0073230c01cc0d300730d8401e401f803e00e66498039992200e64608039807200ee002803b992e00ee058803b85ba00ee01d8049975601261b08049879201260db80c08077001401dc209191900e60028039992e00e60588039811a324201ac2b1191900be04f8c96800731e4001c8e70007000c017c2b5005f030c00340178b223242007c02f094d000e4738003991a000e3a5800398f2000e0028003890a000e0638003894e000e00780038546000e25c800385e2000a007c8e7001f3234007c4a7001f031c007c74b001f31e4007c005001f324c007c165001f003c00bc2af002f0adc00bc279002f154c00bc527002f295400bc0bb002f0314083400f91ce003e649800f82ca003e253800f818e003e3a5800f98f2003e002800f801e005e10680178aa6005e020801794aa005e00c801781760312007cc8d001f3244007cc93001f239c007c4a7001f00cc007c273001f1d2c007cc79001f0014007c38b001f226c007c6e5001f02fc007c00f002f00bc00bc01700b1003e00780358072327a007c8e7001f3234007cc91001f129c007c1d5001f00cc007c273001f1d2c007cc79001f0014007c05b001f00d4007ca8b001f2a74007c085001f003c01dcca1007712e401dc049007700ec1b94049991a0126041804991de01260838049992a0126024804f9926013e155804f85520832024cc8d009301ac024c2b70a4d000e64880039a06000e15580038552000a01dc273007700cc01dc0a50699000e44f8002806b239c01acc8d006b075401ac273006b1d2c01acc79006b0fe401ac5a3093d00be473802f81aa00be3a5802f85da00be257802f814a00be1c9802f893e00be480802f84e20392012cf211e31008e648825080430a8c010c4ed1925004e09f80138bee004e1f480138342004e0da803a801b02dc5f94003841a000e22980039916000e6538003801a000e001801391de004e478801390e6004e25780138146021a006cca7001b13a4006c36f001b02ec006c10f001b08e4006cc3d078d))) (q (ReplayFast.packedGroup 6 0x2eac00dc0390037101c00dc0150037096c00dc04f00371b3c00dc02d003700242b24015878200567338015994e0056017801598e600566508015859600568908015975600565e28015978e00563058015914a0056451801597c200562898015823a005600a801b80b6006e780801b8dc6006e01e801b85d2006e000801b83e2006e041801b931e006e4bf801b88ea006e1c7801ba132006e835801ba0aa006e03c801b803601ba016cbf7005b12b4016c98b005b03b4016c07b005b12ec016c49101b100266468009800600260318009806600260228009991e002664b8009851600266488009994e0026017800998e60026650800991d600262f2800980a2002603680098496002620380099756002603a8009992600261e08009809e002602480099cce00267f080098b4e002664380099f6e00261658009a24200268cf8009a31e0026032800998e200260a28009837600267a580099f3e002680c80099e3200265e380098a820026524800997ee002607680098dc600261de80098a260026120800980f600261098009801200b63df802d808e00b6294802d993e00b602b802d80ba00b6005802d870a00b601d802c808f018c023cca7008f3244023c02f008f31cc023cca1008f000c023cc97008f00cc023c5e5008f3234023c045008f0a2c023c8eb008f0144023c06d008f092c023ca49008f2eac023cc93008f2f1c023cbf7008f0ef4023c075008f3f84023cfb7008f0b2c023d19f008f463c023c065008f31c4023c145008f4064023cf19008f011c039c4e700e70f64039cc9d00e7002c64f406d994e01b6648806d975601b6646806d800601b60108c96808b3244022cc97008b0114036c2db00db329c036cc9500db2eac0104045992e01160d4804588f2011628f8045992601161728045814e3252019cca900670194648400ba12e002e531800b991e002e02e800b8782002e733800b83d6002e044800b9922002e203800b808a002e890800b9f3e002e7a5800b89ea002e247800b97ee002e120800b8a26002e036800b801600ce04b8033815a00ce05780339d0600ce4c58033932a00ce01983e680cb329c032cc5d005d018e64680638006018e1588c96802b329c00ac05b0029000e0018c90808729440324007994e001e372800789c6001e01f8007800e02aa01dc1eb0077022401dc2cb0077327401dc41b0077348401dc427007701e401dc001007702b401dc043007702e401d40518546325a017c02f194d000e65380039756000e63a80028083329c020cc71000500d6653803598ba000a017cbab000500a6014802f992e00be646802f804200be0b08ca6805300a4017cc75194d00a66538029992200a65d58002802b06ec246400f90d6003e3c480d0801b022c006c28f001b0264006c4e1001b10fc006d055001b414c006c107001b25e4087400391d6000a003c0cf00c5000e0148003994e000e0018007992e001e2f88007805e001e6478007802a001e0068007992a001e16d8007800e003e1e4800f811a3242003c003000f325c003c1a9000f003c003c007006b324c01ac2a31919003e653800f80b2003e1c9800f819e018a003c029000f000c003cc97000f06bc003c1a9000f00bc003cc8f000f001c007c015001f003c01ac5f1006b323401ac2b1006b139c01ac165006b15e402040078006001e64b80078052001e65380078be2001a00bc43b002f130c00bc4d520c50036001800d992e0036006801782ce005e1538c92801b005c006c00d006b16f401ac49f006b027c01ac8eb006b01cc01ac023006b023c01ac0e3006b043c01ac4f901d1005e4758016801b329c006c057001b327c006c05b001b00a4006c003001b325c006c5f1001b027c006c02f001b323c006c107001b0a14006c035001b003c006c3d9001b15b4006c3bd001b23ac0064035994e00d601480358be2001a014c029006b325c0014029806a00a66538029994200a602880298b7a00a604d8029992200a60398029804600a646e802981c600a604780298052043a01ac2b1191900be0178035991a00d601a80b18546324a01ac02f006b329c01ac1bb006b127c01ac05b006b016401acc91006b230c01ac023006b00e401ac60b006b041c01aca49006b00d45fc4073992201ce46e848480c33244030c8c300c10196032807281571234055cd8b072d029e65380a39922028e434825480d701ac64840a1825a028601b804a80db2ddc036cb6300c101ae3ce8484809701ac025cf4b0097323c025c3dd00970fbc025cfa700971044025c4250097108c025d06100971784025c1bf009706d4025c1a100970fa4025c06d0097012c289409f994e027e02c809f981a0e4a01ec3e5194d00ee64f803ba12e002a009c03d0027004c01d402f805e00ea01fc03f0075026e06f803a812f026c01d4011807a0322002c00500210136026803a802b005401d407180e200ea000c03b000300f40004093815600ea005c03d0015024601e8128811300f417b4087800a09ba042c2870075020e2e5803a8103001419c4079828e00ea037c03d022101b601e81dc80d700f408c4065953600ea031c005095d017e00284a480bb195c01d405b953a00ea02cca8b0075015e54f803a80a32a5401d404f8e9200ea024c73f007501163a6803a80671c2401d4031800a1222015c03b0057) (q (ReplayFast.packedGroup 6 0x6218800180aa000664a8001845a000679d800187de00067d38001882e00060fb8001825a000601b8001838a00060fd80018816000600b80018306000603a80018f3e000601180019cce00061658001a24200060058001992600067db80018782000604a800182ca000602580018036000603880018126000600a80018032000608e800180b60006174800197ee00064c5800080233234008cc910023000c008cc970023329c008cbab0041003e001800f84963232006c4f7001b14a42b6400ba33e002e8c7800b806a002e02081448013000c004cc97001300cc004c5e5001306a4004cc8d00130a2c004c00900170f24005c0290a6100266488009991a0026001800980c600260198009808a002664780099e9600267cf8009838a002664b80098bca00268c78009a032002678c8009994e00268cf800980ca0026017800997560026638800998e600260a2800999420026890800991d60026165800980a200262d38009992600267db800980da002664a80099fc2002617280098496002621080099cce002620580098782002603a800984aa002601c8009801e00260f58009880e00260448009815200261f980099f5e002620c800983f200262188009802e002600d8009802a0026004800b9132002e780800b9e12002e008800b9e42002e1f7800b9e82002e00f800b9f5a002e7d3800b882a002e208800b83ee002e212800b825a002e211800b806e002e830800b8116002e2f0800b8026002e64f800ba12e002e005800d851e0036836800d887e0036006802581320096030802594aa009682a802581d62fda009c0030027325c009c5e500273234009c24b0027399c009c28b00274064009cf1900270f64009c0b900270ea4009c01d0027082c009401b8006006e80c801b838a006e210801b8816006e7a5801b9e32006e64b801b8bca006e646801b8496006e1e0801b9cce006e0f5801b8112006e054801b87e6006e7d7801b8832006e0fc801b8862006e00b801b8596006e647801b994e006e0dd801b8516006e04e801b80b2006e056801b891a006e048801b804a006e067801b819a006e7a0801b803e006e040801b810a006e7d5801b993e006e20a801b8172006e0fb801b803a0282004c00300134064004cf9f00130714004cc8d0013325c004c0330013018c004cca700133244004c02f001331cc004cca100130144004cfb700130114004c8eb001301b4004cfe100131084004c40b00133d2c004cf190013324c004c5e500133254004c24b00130f04004ce67001307ac004c089001302a4004c3f300133ebc004c419001307e4004c4310013005c004cc8f0013101c004cbab0013003c004c03900130954004c2e50013169c004cc8700130b2c004d1210013467c004d18f00130194004cc7100130514004c1bb00130054004c25b00132fdc004c0090037080c00dc0690037019c00dceff00371b8c00dcc9d003741ac00dcf090037004400dc03f0037013400dc4df00373c8400dc3ef0037123400dd099003703f400dcf410037007c00dcfad0037420c2c6400980c6002664680098006002664b800980660026653800999220026017800998e60026650800980a200262f28009808a0026475800980da002664a80098496002678c8009a03200267cf8009991e00267a58009a33e00268c7800980ca00266388009828a00262d38009992600267db80099fc20026172800984aa00265d58009807200262038009802a002612d800981aa002603a80098782002602480099cce00261658009a24200260dd80098012006e246801b803600b6016803b8dc600ee450803b874200ee780803b823a00ee000803b9e6600ee798803b902600ee07f803b858600ee3ff803b80be00ee02980d680133c64004c0030013325c004d0190013018c004c03300131794004cc9100133e7c004cc8d00130114004cc8f00133d2c004d19f0013463c004c065001300bc004cca7001331c4004c145001323ac004c5a700130144004cc9300133edc004c06d00133f84004cc9500130b94004c24b00130954004cbab001300e4004c40700130054004c05b001300fc004c00900fd00b6001802da03200b6646802d80c600b6019802d808a00b664b802d992200b6653802d805e00b6639802d994200b6475802d80a200b6036802d9fc200b67db802d9f3e00b67a5802d9e3200b6649802d8bca00b664a802d849600b61e0802d9cce00b60f5802d811200b6054802d991e00b6203802d975600b68cf802da31e00b6032802d98e200b60a2802d8b4e00b6172802d84aa00b601c802d802a00b612d802d89ea00b6289802d9e7e00b60ef802d9f5600b620a802d83ee00b6096802d97ee00b6007802d89be00b60e2802d884200b6205802d87e600b67d7802d883200b60fc802d886200b600b802d859600b6890802d837600b6246802d81fa00b6841802d803600b6057802d8dc600b627d802d810600b6450802d931a00b684c802d9e0200b6835802d88960c3a00dc0630037323400dc0030037325c00dc0330037329c00dcc91003700bc00dc0510037179400dc045003723ac00dc06d0037325400dc24b00373c6400dd01900373e7c00dcc8f00373d2c00dd19f0037463c00dc065003731c400dc1450037169c00dcc9300373edc00dcfe100370b9400dc2550037) (ReplayFast.packedGroup 4 0x3244000c00900033234000c0030003329c000c065000300bc000cca900030814000cc73000331c4000c001000b001c002c00b000b01f4002cc91000b2eac002c023000b0384002cc97000b0a2c002c8eb000b060c002c075000b0754002c0a3000b0014006cc95001b00c4006c2db001b00ac006c0a5001b2084006c027001b0b5c006c463001b08741eb400b855e325a003c063000f000c003cc8d000f325c003c8eb000f0024003c2af000f3244003cca7000f00bc003cc73000f3284003c3e1000f3274003c3d9000f327c003c043000f2eac003c0bd000f031c003c2a3000f324c003c4f5000f10b40034001994e00066488001805e00066398001994200060048001991e00060438001993e00061ec8001800600066468001992e000615180018006000680c80019f3e00067a580019e3200066468001992e0006145800180c600066488001805e00061028001994e00066388001801200066478001801e00060438001993e0006006800198e60006650800180ca0006654800188b600062a38001829600061f980019f5e000647580019756000603580018172000600e800180ee000604480019e12000679080019e8200060ef80019f56000620f8001802200067f0800183f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000000100001000210000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000100001000210000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000000100001000210000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 148, 153, 168, 188, 249] 0x200000000000000100001000210000010020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
