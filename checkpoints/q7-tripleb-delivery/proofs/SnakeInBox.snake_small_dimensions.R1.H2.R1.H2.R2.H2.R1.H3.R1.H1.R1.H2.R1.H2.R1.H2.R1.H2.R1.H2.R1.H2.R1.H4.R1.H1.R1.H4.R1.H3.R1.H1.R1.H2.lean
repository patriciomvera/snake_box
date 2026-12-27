import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc5382f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11fe38270)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x15623445883) (leaf 0x117e2826c)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10d613266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13b846)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac578ab)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x114e22442)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf15db256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x13a844)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45582d) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11be3026e)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x113e2043e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1378be)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdcdb2362)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10e615266)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1338b6)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c8a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x14224447889) (leaf 0x125643484)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a824)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11de34270)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdfdb836e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11361f26a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1662ac51883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1398c2)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe75c738c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8cb)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x19224444809) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf25dd256)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x10d18f) (leaf 0x124e42274)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x138840)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7))) (.fork (.fork (leaf 0x106a0b) (leaf 0x110619430)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e8ac)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x103e00260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdd5b3364)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x134838)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf85e925a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10ce12266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf45e1258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126645274)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123896)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xecdd2254)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4561234)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x11ee36270)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11161b434)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf025c)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12781e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x1358ba)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1328b4)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16629c51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d5254)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x139842)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe75c7250)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac668cb)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11862926c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc9d8c240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a8c4)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11c63126e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x110619268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12e82c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c578a7)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11462126a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xdd5b324a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615428)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x130830)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf3de0258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x16224447889) (leaf 0x125e44274)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x11a804)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11e635270)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b268)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x6b056)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)) (leaf 0x1de3b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f82e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x113e2026a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe3fa)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13783e)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcad8e240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12c828)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x125643274)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1388c0)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf63ea)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x11b62f26e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf8dea25a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c848)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11762744c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14224446889) (leaf 0x126e46274)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xed5d3254)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456891) (leaf 0x63e))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x111e1c268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd842e34f3f9e763cf611e82391d1d3cee0fd8efa9e73090c1208e8e9e6f089c1168e929e6b35bc6bf4eeb9dd62f3a799ceeb17993cc67758bca9e5f3bac5e44f2d9dd62f1a762cec515c53cae7628ae09e533b1456f4f279d8a2b72792cec515b53ad675a8ad49e473ad45694f219d6a2b4278fceb5159d3c7675a8acc9d673acc55b4f1b9d662ad278cceb315653c5e7598ab09e2b3acc5574f139dae2a9a788cec114a93c3e7608a529e1b3b045284f0b9d82293a784cecd14653b1e7638a229e0f3b1c5104ec99d92285275ecec914253b465028ed11d7a27da782ced113e53c0e47683d29e03239c0524eff91ce013a77ec6e311f53bee145827a9df3139c2af4ef78aca135429d4ef5895e12c44844ef38ce21f643d84ef18ce21f6434c4eef97c22f8c776c68311f53bae5e18e9d17893ba62f585ed0bde17c474a86d50db22422773c11111e13b964758ec301713b8e42388f1007623da770c04d00913b7e477853b12d614e276eca2b145a3b6e20388f29d73106c47d4eb395563a6c5564eb595922b2c761c4f311e202dc27a88f49d7f2ae449b8aba9d772b945738eb781b20394477851511e13b1656b8ea315b13b5654c8a97126229ba76cc09315053b5e76b8a9315063b2c76b8ecf1d822a4c76c8a4514aa299c76b8ec11d9a2a4c76c8a9514f629f45378a6314a63b545214ecb94b224bc52d4ed9950628ec4918a3c9daf3b5c76c8ec114ae3b3c5248ecb14723b1c5148ec51d6e3aec75f8ec31d6a3acc6be8d7b13713ace75989c69d6b3ad44ea4ec39d86277a75fcebf13d93aee75d89fc9d6f3adc5064ec59d8a286a76ccec11d9e3b347638ec914d629b452d8a55148a291c51e8a351446285476c8ebd1d7227d44fb89f113ca37dc4f14ed9940a121c5004ed79d823b3c7668a7f150229bc7698a6714aa291c76aca33145624845164ed394de29644948a5a9da33b444f08e9713c53b4675c89e49d83292c7508a4c9d9f3b347658a369d9b3b347678ec11d7a3ae45038a09140227d44fb89f113ca37d44f14ecf9d92285a766cec714493b2e7658ec91d8a2862765cec7144d3b265078e9f14213b1e50e8e99143d3b1675b8ec114153ade75d8eb713f53aee75f8ebb13d53afe7618ebf13b93b0e7618ec51af635e44db4ec59d662712761ceb513a53b0675b8ebd13f13ade75d8eb713d13aee75f8ebb13b53afe75f8ec11af235dc4da4ec19d66270a75fceb513a13af675b8eb913cd3ade75d8eb713b13aee75d8ebd1aee35d44d94ebd9d66270275dceb5139d3ae675b89d71d723aec6b98d71135d3aee75989bc9d733ad44e54eb79d6e3ae46ba8d7313613ae675989be9d6f273475ac8eb13913ace47389ba9d6300244b4800a9d5f00244b3800a9d5b00244b2800a9d5700244b1800a9d5300244ae800a9d4f00244a7800a9d4b001448c80069d47001448b80069d43001448a80069d3f001448980069d3b000448880029d37000448780029d33000448680029d2f000448580029d2b23b447489049d2723ac47389029d2323a447689009d1f239c47588fe9d1b238c0054e8b91c2002a744c8df00153a1e46e800a9d0b22f40054e839176002a740c8b9001539fe42a800a9cfb214c0054e7b90a2002a73cc84f001539de426800a9ceb1e8c0054e738f42002a738c697000d39be34a80069cdb1a4c0034e6b8d22001a734c68f000d399e34680069ccb1a2c0034e638d12001a730c687000d397e34280069cbb19840014e5b8cbe000a72cc65d0005395e32d80029cab19640014e538caa002a728c509000d393e28380069c9b14140034e4b8a06001a724c501000d391e27f80069c8b13f40034e4389f6001a720c4f9000d38fe27b80069c7b13140014e3b8986000a71cc4c1000538de25f80029c6b12f40014e338976000a718c42f000d38be21680069c5b10ac0034e2b8852001a714c427000d389e21280069c4b108c0034e238842001a710c41f000d387e20e80069c3b0fc40014e1b87de000a70cc3ed0005385e1f480069c2b0f9c0034e1387ca001a708c3e3000d383e1f080069c1b0f7c0034e0b87ba001a704c3db000d381e1ec80069c0b0f5c0034e038756000a700c3a9000537fe1d380029bfb0e940014dfb8746000a6fcc3a1000537de1cf80029beb0e740014df3800e0e6c0024df1800e0e640024def800e0e5c0024ded800e0e540024deb800e0e4c0024de9800e0e440024de780060e3c0004de580060e340004de380060e2c0004de180060e240004ddf80060e1c0004ddd80060e140004ddb80120e0c0054dd986fe00226ebc37d001137561bd80089ba70ddc0044dd1867600226e7c1ed000937360f580049b9707a40024dc983ce00126e3c1e5000937160e480009b87071c0004dc1838a00026dfc1c3001136f60e080089b7706fc0044db9818600126dbc0c1000936d605f80049b6702f40024db1813600026d7c099000136b604b80009b5701840024da980be00126d3c05d0009369602d80049b4701640024da180ae00126cfc0470001367602180049b3701040024d99807e00126cbc023000136560028021000d364e002801f000d3646002801d000d363e002801b000d36360028019000d362e00080170005362600080150005361e00080130005361600080110005360e000800f00053606000800d0005) (ReplayFast.packedGroup 6 0x8dc61a50e1a1c23afc7628eb51e362b1c7598f111e1e3b5c7668ecf1d822a9c54b8aa914b23b4c76c8a5b153211645164ed99466291c76c8a5b153211ec51e4ed994aa290c5298a6914f63b645474f0f9e1e298c7898ed514ed3c467898ed51e2229ec5488ed715513afe75d8af0a1c32c1458190e115e63afc57a50e19e362b0c7918f2b1d933aec5774f1b9e363b247638a9121c23c4453e4ec9954a3b1c5458a8315462a644998a969d8f438453c8a771da6438e7868a5ea1c33c347878a649e1b3c3487090e31d8e3b2486f8ed0a1c73b7451850e1a18a290286fc8f721be28041e889fea1bf23c4500803d13fd43765da8ea7176d436e5f78ea517e1436647b8bfd040e2ffa86bccb51fda32da86acd15107a344a869cd3f20f634f2784cd5f1d5e3582868cd671d6235a2788cf0f14d23c448628ecf14893c3e78790d11dba3c22868d0c51485433e0b088f4a19b23cc44290cb89b6171a864c0ad023e0462863c8f1024600c47ad50c594763ae451e50c38d421dec1db86c29b6b23c40888db50229430647e88850b2621d285fc4e70ab942f636286cb077e397c74a50bb8f0a1dfc48450b9a0f621641a950b59d3a07dc85a50b783aa095a85ac1d3039542ce1ff85d0a163173447950af89b6173281ac293051640d423950ad99ee0bbc67c50ab905e207a854c435076a0eb2853cec31d72176c0b050a5a0f2428e21984351d214286416881ea13f3d9c748509d91e6221c2e4509b99ee0ba467c509991e6390c71f85c8a12f385c74a50958f62267c3d950938e1a23e2848c5c511e5423e47890531c82156a846cb6d16de180c479508b91fa21b44d48874a113059447a5087903a26444115085869e23f2841c44f2103191424a507f91fa229c436507d8a6e23ba83dc89511e541e624c906720ef128c74a507580fa0a8c13e5073910621da838c305061e241a837c2c7058a3a3a836c3070622241a835c8f71fda0892834c6d30dba3a52833c4991c421252832c185031a253430e50638e1e23e2830c35f05620d5282fc4b70972242282ec7db0fae1f543ec8e95096612d4484505b99ee1f7467c505991f23a541fb90579e961c5282ac82d0d3a2072829c55911e141460d780c9030d413e5b6816d16dd41361fd846ea097160c2bf89089b9323c447b8ff506523ef410e81111b9241266da8e92a08f1a6c74850458fca1f84484504388721dba820c55f12e2157281fc75b0eaa3a5281ec939022d40ee3ef87e3121140e67cc886ca06f1ce447d5035880223e2819c69d0d8540c610f88f6a05f2c8459b4fe9894a129c7f4502d91f6229c37a868120571cfc4bd8738a0531c5c47c4fe385563f8a813ce591cba1b0a812c6811d21408e1788906a04323c47cb893b1eb53f467e888ee9f3738e47cd501f89a2131a80ec4ed0f914036367900ca0371d4c4845019914e1f2a80bcd271d5634a280ac9470309404e0d38f9ea0231a043e4500f99ee33e43f387e91d29403625387a4a0173a543378716a01323ec3cc8f5ea00f21c44cc8876a00b09f44ac8278a007144c40f500198ae31a27ffccc11d52330a7f8cd491fe13ff615d83489ff7256c1a84ff98bce23d27fbc2b106953fd647b8329043d3f5637886f904f13f6622e84651fb23f527f9cfdb1fbe1f327dacfb51aa53fc67da8d509f7f3efc47c4fef8fae1f544844fed8f3e23ea7f5c50d09da3db27f4c8a3113224227f3c69f0d853f9632486450ca63e7c47a4fe386be0d4a7f0cfd909353f7e7358e6f0d813f76314843708e13f6e72f8e610d813f664b8849c9fa723bc3148fd29faf22a427487c89fab1174232849a9fa71474723c8ef0a6e391c29a4fcd9f9a23ba7e2ce2b1f893f467268e490a653f167e28e949f673ecc4774fcf88660fca7e6ce4f1c9614ca7e5c4d71d293f2647b832904413f1e3c7877b04f53f167c58e6d0d813f0e2cb84c69f5f22cc7d74fc1866e02ea7dfc25b12a209727c5ce2b1f153ef647883291eb53eee2b3856b12113ee667b82e719f13ede3ab89089f6b35347568d4e9f6319247d84fb39c7e39042994fb191523ebe27885dc9f331bdc7cc4fad88c611ac24d4fab919223927d4c49512fe125a7d3c5ab0b523a427d2c629086e11ba7d1c51d10413e8621f846e9f3f04f40c14f8d8ef63e327cec51310493e6e71985349f331bd47484f97823623c27cace2d1c923a527c9c46f12fe11b27c8ce2f1d293e3e4778535131e14ca7c6c7870f1e23e411d827a9f1739a474a4f8991f61cf44d687369f0f38bc7c2ce711d293e0e5b6816716dd3d367a688f89f0323dc7bf8953043d3dfe11188f69efb0a8c47b4f7b91de18a428e8f749ef30d3447e4f778cd21b0a7bac8ef078220cc29a4f7383ea07bc7474f7191e202d41928ee69cc71cd4731873a9edf23d445585dc9edb3a6c2cf84cf098d3dae0a3813d028a052447a8e8f1166177474e84ef1d213da62bc857f1e953d9e47884ed0ab13d9674d84cf0a32131a7b1ce9b027a052447a84ef098d3d8647d86810e693d7e39e89a10e753d7647d8747113a1cda7adc11511e13d66316863312113d5e15d8f5586de0d227a9c371116e23d27a5c7451e953d46148827b1e9f09141238e8e9e9b3d0c3898f4b8e923a527a4c8f10ac2262c2ad4f47912e221c1a84f458dc21b947484f4391f21c3c73487129e83)) (q (ReplayFast.packedGroup 6 0x2e4c775520d972a3baa905cb6b16fd48265b48b7ea40f2dac5c05205967e2d4a870d0e1165d480e8708b2c9e1b2a1c7924f1b9e363c345304f1b94ba29d279acd571e693c666aa8f349e47355c6ad4f2b9aaa356a900d201162d3b269008b14a1c348048708b189e4f3c9c57e5201a4023b247958f231e323c6c56252019e4e2c028ffcf2715fd3cd66ac8f349f6b352c7da50d39a76434a8fecd3921a5449669b9124a3f734d489250179a22405a8fccd0f202d437e68690dea1af342c86f4f059a123c1275eccb31d793c1e6588f069fff32bc7ff90d719753ffe7ff8cc6a3ef32148facc6f23e7316c8f8cc4d23df30dc885cc211ddf43646064f1797be3c5a78fcbdd1e3d3c865ed8f20a1b72f5c79450d99e5a436486d8bd51dde2f9286dd0db17e5436686c8c009dd72e947754f3397463cca798cba11e6143765ce8f2e9e5b47b479690dd1736442c5d550dda1ba2ee28f6cb8523d72dc48f4cb5b23cf2d148f2cb3523c72c7c78acb0b1e3b3aec57b4f25953a431275dd0d51d763c9478e8abd15363c5275dcebb15d143565428f0994ba29c2785c9f11e1543464f78f0a9e6b3cd48688f091ac943468688d6c9e6b3cd486a8f091ac543568688d6aa02f405c69290d51a35405e80b8d2ea1bf437c69190d51a31437e80b8d2c9e0b3c1469090d51a2d3c1680b8d2a9d7b3af486b8cbe9d7b3ffc6654f079e0e435c65e4f079ffe332276ecedd21ae32e276ecfff19893c5e78b8edd1dde2fb276ed0db17f53c5e86c8c089e3f3c7c78b8eef17d53c5e86d8bf89e3f43646034f219e423c7c7778be89e3f436c5fb4f21a1b23012794cf291e423bbc5f34f21a1b62fd2794d0d918053bae7758f2922162eca794d0dd17813cce7998f2922162ec2794d0dd177d3cc67988f2922162eba794d0dd17793cbe7978f2922162eb2794d0dd17753c9e7938f291e322b047904f279d762bb2862d0c51e4e3c7c78b8abea18b3aec5754f0b9e16431476e8f071d7a3c1486f51e189ba23ca8efc4d30b3e45ba7bec69f0d4a3df413c51dd9d36037c057809ca2370a3c88d50bf91e2159485f51db9d5e230446d51d99fda1d7413f51d79d360abc050809ca0bb3a640318055009142a674b90a8a03f3a6c80f5073a0e623f282fc7d50fae417c82e51d59d3a074c15681ca9f573a6c06e80b101393ac67588faaa09b10f482651d39d323f3a77bcef711dd474687681b89de33a947784f579eae23f28e7ca9909522a5a8e6c3271d620a841c051cb88e225d423b51c9830a25040c451c791e6173c4bb85cc9f373e6c4774e639cc623ea8e2c55b11e1470e1a888fca3830d2447e51bf86a623f28dec5e511e946ee2f088f4a373172c47951b78b9223ca8dac5cf11e546ce2f188f4a363177c47a4ea79d4e195a8d7c55d11e146b62af88f0a35714f447751a984ae23e28d3ce9d0cc53aae7558856a34b3ab445f51a39d4a1a628d0ceaf06f1467e7508430a33b1c5447c519b8e7a23ea8ccc73711f5465e39f88faa32b1c4447c51939d3a072a8c8c71311f1463e74f83eaa31b3a6c04e518b84b223e28c4c25f11f1461e12e88f8a30b3a8c28551839d3201228c0ce97004945fe08b88f0a2fb3a8c062517b9d560cf28bcc11311e145de08288eea2eb040447751739d3e01128b8c10311dd45be74d84c6a2db058c47a516b8a7223ba8b4c53311dd459e29d88eea2cb14d447751639d5e236a8b0c22511ed457e10e88f6a2bb1cec47d515b8e6a23ea8acc87111f9455e43a88fca2ab3ac4472515390da23f28a8c5c711e5453e43b88fca29b21cc47e514b90de23f28a4c34b11f93d7e7af88faa1c73a641f951479d620e02765c8ef0a2620cc29c4ec7907641ec3d65123805e0f144774f199e32448c5508a9709522a62891d1231d8e2a0c7658ec71506448c8a390e314ea297478590c51dba3c1c75e90df1e0a27bc48d89f09d9729bc5398ecb21c5451e52c806b14b545160d4818ca287320481f8c82a28303fc477513f84020824747513d80f601dc747513b8c4a10142395139852e1dcc13e513791e2037c0578ee6a26b0f047ee513391e202ac08f8f96a2632c6c2b68b1ca25f0ad4747512d9d620e0277cc8f10aca3be2895c8f11e92423c2b48e94a253211c893c8211346206a86fd0df14053b1e7638a8aa1a7434c6a15125a1a63502891cec715193b7676e8a2ea18b431451f51219086208288fc8f90cea1e24387511d91e617bc2e5511b91f20a5c33a8716a23334744248d1ea22f30cc1178c34a22b2db42f98b6ea22723cc2f684d50b9d444647988f50bda173c71f85e4a21f32043a58c82a21b3a94749510b975243b45d3510996f62df45b68b6f16c2252c5ac51078bba23d2882c279124e0a0a881c32b11ed440608c88f0a1ff220443e8908a1fb09fc4aa8278a1f71d1c3a18908a1f31b8c3738f559eaa23f287bc287053a0a0a87ac8f508323dba879c329019a0c02878c6a307721b0a877c5190a3e3a42876c1ad0c9e23d2875c193030943a60a381451d1d439e15182a521cb106424a4ed191e213c48294f1391e2211c7b34ed99c1a38543604ed384ca1d2c47c4ec1844223da767c52d0a5e3a42766ce9707593b5e29485231d213c3e47985cf130e172a788c8f3110a3ace26985c69d6b23d427485ed0bc13ec67d888f49d8b20b48434ebf9866) (q (ReplayFast.packedGroup 6 0x13649c94e49a2a239248dc539783c2464a9cace6d1cc240da9c9c1d7105a1eb29c8c02923014e3e70a8e1108d94e3620c8fa8a71739943e4538986ae0d529c3c4ad095624229c2c19301ae061a9c1c8f511524a6299ed33d0d954e0620c85e8a6ff08c4749537d86de0d52996c05326594dee1818906a653069c99453798aca3a529bbc8fb11564dd620c915aa6e733ac67d5371963604b458e50c5a2622c248f84ed586c6468278dcf1b1daa431273dce7b12114ce60c9933911e54dbe58d857d16394db667b87f919f14dae58d812716394da647d8f4b20563d7c33f840f1d294d9e47884e70f9e393c8d6502ba05623ea9b2c8ef09aa15f48b353638e92103c8ae536199b633aa9a0d34111e14c5698a916aa6bf3cac78c533f91e23b44278933ea6bb2c6c2bb8b1ca6b72d0c5a55359835e061a9a2d0ef26894d5e8d98e43220d4d5633491a6a6a708140ff8e8ea6a304e409d8e8ea69f064c0648186a69b3164630534b97a219dc5e9530d85ca4c32712d1971c4a456a9a4c6750f6d4d1e0cb8191120d4d16264916ea68722ac20c90f51c8646ca9a0c4f1108e3b4499fce0923594cc62f59330a67b25bc364533b89b21f6c3d5529991ea17b494c533989b623ba99bd16f1d214cd672590b0a6673a44265916ea66317c4484532f98f2323a996c04b23054cae0d7932981c6060a993c03924bd4c960f19192a64738347028496a64301cc148827b03fa07dc8744f9f83523e7a98fc28f04f54c762698e90a63745947079166a63343bc40e5317882e441a765cecb262b260c83e531399de33fa988c2a322093b4e7698e92a61f48bc86b8fb523f63cac7f88f18a61b0b8c483530b9c16385424b530983264142983c5ef1d294c160d88906a60708140ff90e8a60309fc4ab827aa5ff2d2c5b052fd8b0a45a297cc3bf25f14bee41986c4a5f320cc97bc6c513361b1a972c3fd21c54b8e03992e325ca0a3c13d895711ed4bd647d841922ba398c7c8849aa5e717bc8d952f188061c62977c5ef082246ca976ce9d1d214bae1de86c5255a38544b98474a5d319c436886c6a5cf0fe487152e580e60a3c13f52e391e623e43c3840525854b863d68e4b0f694b7e0c1893f03114b761df86c51c2e41f296dc3b31d994b6647a84e50bda46f296bce511c8a46f296ac49f12f61262969c82d25a319d4967c6c31c221b2a805c8f91e9a3d2c201900aa59b0ef42518474a5973d2c74a866f23394b2641692a6a58f1284207849aa58b0c3487952c391f219d44499062a5830f0441d86c2a57f105487152bd863e0c0295cc78707824ae295dc4a31f294ae6202863108dd4ade289852b21d623ba95ac191034a061a959c8f91d2a3d2c201919ca56323d427884191166441a949c62925254abe76187c8a55b38547088470a557454471490b0a55312841ff8472a54f49a493f52a5862623bc26d883f0f6549be93788f4a54705440a98ee6a23f23e4449911ea06b0a442509034a54301b40388e8ea53f188c943861ca53b0ca447b529b9c2645a2946ce91251a3b3294cc4e9237949ae09e926aa52f20a441152958c464a4e287861ca52323bc8ba893522ed4a3e1db8ecca51b14942908e90a517034c747528992123fbc41b87b0a50f146c28b8e90a50b0ee4766528381624632920c8f90cea4902940c401094211ca93fc7b50f6619c493ec4d91d2949ee3d98e6b0f5949e626c91b6a4ef19ac8d352758c4649ce28e861ca4e323e420191b91c624642937c40d0bde49b67fc898d236549ae0399248a4d31f64933c7db1d2940f6478903d1eb5499628e882f104944be159912ea4c722a447a526183a2464a92fc02700e2032c8c04fe39fc623f292ec0a322e1496e30e813d0c8623d292cc14302823a3a92bc1d523254956057918ca4a70b0c1608e8ea4a3047c0918e92a49f0ae4926c35f06a9492e35c86bf0f5949260d3819301920632923c44721c54916105820d1d1d490e2c988f2a48323e43b99062a47f3364676523d99b233a276ecccf195a3b7291dcc87193148e68f78c76a46f317463b523598ba31c2919cc39189d436686c8c22a463303c61150db981e30a286ed0dd21b5434e5b98b86a3cb2dcc5c651eda3c62d72796cb4716b93ca65a38b629e2b3c5459b4ebb9d762c4a797caf91625442e75d8b0ca3e32be458651f7a3ea47dc64d51f5a3e647d464451f3a3de47cc63951efa3de47c462f51ef9dde47bc6284eef9dde442c61d4eefa1b23bbc61250d9a1b23cbc7948f2d17b1436686c8c109e5f47ac79791ed173d47ae8f491eb171147a68f391e916e9479e8f191e716bd478e8f191e51691478e78a91e316713c5678e8f1516453c7675d8f1d161d3b8674c8d871e723b8275dcf251d762bea806cd831b023a5c01b8f7300493aa63c18ea920193f0e2908e9b09da134c7e14fcf8dee0fe474c85a1082a3f3a757c6331d5e1e14420889111b53c2646c858aa1ab06f40dd4f0d86ea029a78dcf1b1e19431678d8a87218a435454f4f259e363c947848a88a02f405c86951f9a3f2434a8fed01723f948be8fc91fca45b33d4682522b99e63412914ccf51a05489e6798d02a44b3354672522399aa338a910cca51d79487e63f8c94a43b31f464a521b98fe324a90ccc7d1925485e62b8c6aa42b30bc622521398623112908cc31188d483e78b8c1a9dd7) (ReplayFast.packedGroup 6 0x4947ad54f38d4e3b3a823c6a1208d52e647880e3297153c6296881aa9df1ddc3b754eda36626248dd54eb8b22105c97354e9887e0fe42c894d2a9cf034406a8e8ea9cb136c41787aca9c7265484854e1840e23daa6fcdcd1d25537647a8b57222a2d845bb542591de0f04a1254db80fe4912864d0c911e14eee9dd88f89f0722143da4eb18ca23ac2827d04f1f06241a889c8f30c62444aa6cc4d70f59535e47a93cb26ae4bd27d7cfaf11e9535637786f31d21534e379841721c5534612094cf83a207bc9cb54cd910a50ba9bdc30926f544265be910916ae2d82a65c18b124a060aa64d2690f9d531e4539072a98b01e48c054c385d6241aa60c77b078211c2811c511215142b667b8cf9215a408aa5fcb6d28962dbaa5ec0331d2552eea338cdea9730ca477354b78c4e20e48b152afa55e4632a5ac4011d2952ce83b849ca963115c22a8e90a507037c94154af8b4e52b64558878a9573b6c8c554a991f2462448f918aa94f190c88354a58fa2262c3e5549591e25254a51c8f711e200cc19490311b3a3ef2a50c62511e5527e312840508dd52762cd888710f1526e3d789850f69526634091a6a92f221443c549580763722a49c69b24ed52464238f9d8d3e3e72a47c82d27914f7e9ef8e90a9135224479548d8cfe40daa45c8a710f152262cd90cca90f229c7cc8878a90b0a3c11f9300a9071b2c9678e6d1d29520622492bea81f503c09f88f4a70b01cc9c2547f86064af2a3ecb1b163a04cc09a8e92a0ef128483b547b893225e424e547991de136c4179164a52b191494a4ff791fa0d7c7fb5477807a23daa3ac43b08e551ce79e931e9d8f19ac76354719b7e36ec7ad546f91e202b408f917ea4431e0c3c68908a61f23e444393bca05323e481491949e4f434458488f111de2bd49b58f2716222c9288cd119261d47e688c91f8a807500c9104edd999a500c76e4f05a2323c127ffd4031ffd47fe86891fea1bb4d2c86e4f21a6963c828f4d0d11e1647a45c64f1fa6963c7a907d34b241d3b268688ec8a8db43447934ebb9e16434475d5201a1a248028f7cf0b269643448f78c70a1b33c2c868934b21b147b68688f0b23d9479e8688f0b23cd47ce785934b21a247ca777cf0b21a24d2c7778c4ea2173c2c868910aa3d7434478591eaa8d73c2c86891e9170d3c568688f0b1e293c768688f0b1e393c968688f0b1e493c6e8688f0b1e35478e8688f0b23c62d8a902d203240948e6868934b1e1648e2917d119245d405e88c9016a3fb44648fe50dfa232437a86bd11921ad48966669224a44733349114f07a8063c1a75ed403194e3af2a34cccd19a1519e6668cd2a8cb10f42208e90a8c71e348b1546181664632a2fc6252889366e8a08d9b22e1517606e80e11d1d516e05a916ca8b323e474894410cd2418aa2bc4350a524a3aa2ac0e901d63a3aa29c59b0b2623d40d3818aa8a344245a08b4aa89f209c4158908a89b37b41e59078a89718042ff8e94a89323cc2c694478bde3c3aa22c6450a4e1872a21d19513364642a20c6eb0dda3a42a1fc32501623b9aa1ec88322b150ee47791ab130a41f29ddc777277550e60fb81fd1d1d50de47e85a71156454aa1ac0d121d53efe47c828f1f7d50ce54c84a9152d50c652c843b14b550be93487b2a85b038ca15c1a7031550a682d8cfea84f23bc1da94258c6245929f6ccf727da33e2a11cf0b21a23c748178f1522622c22a10c2290456241a9b1d36311f53b361e383b11d99507e47881a7283b02d4880541b983e23dc6208c432833445c61394179816304aa0acc3d187e445c6059230a8273ed48fd8ff1280150468d88995220d503e2ca88f2a81b20cc98c540b8bde10348dd4e799cf239f43e7540985064c040ff92a0a1c320b441153ff8c4623caa03c66d0f59480e8689203280e2c1ca0293ff21c1501e76490e0a80b4dac57950d19572478455d4f0b9e160f0c868540399561e3c65454019aba3cd29ffcf2724014b2e96588f8a7fb112420990e29ccf0ee48788e670d894fee06b93f986460c029fbd13115e94fd6039931e9c3303549e84e1b9c36386424a53f39cc239b48cd53f19cd2397c8cd53ef983e309a9f6c7f90fee3a529f5c0e301ca207292ec11f24b94c260339308a7d322a443c53e79d223b5c22683cd1d994f96332867d234d4e2e9c587cea7c70a3c14253e189b24f7e33587aca7bb11242268e90a7b739b47309198a62f23d4478934109e24c5c76b4ecb91de15a42898ecaa7b33a442778f64a5df4bbc47a53d791a221e29eace691cbe465a9e9c8ab116e46fa9e8c02723014f3e7048e13092d4f3626791649bef37dc6fa8494a797126c7038494a7933a5493f86711cde1b2a9e3c8fd115645629e2c4a3077a4b349e1c97308e14bce47a840d25e54f0625284a712114efe36888290d954ef647c867927771014831502992ea40a29dccedb080a3efa9dbd3ab12e649e29dac4a1081a126a9d9c8f31bd637bc26c927f1ca242c29d8c32506014ebe20991d2a75b18c41e08f92a4f323cc2f69278a75723cc2f684d921613e764198f9ca75323bc41d84db1f1d4e9e252862f08ed4e9647783c1106643bc72353a383aa4e5a9d0c6c51cce1b0a9cfc3c30782460406a88eea73b23c401c88f1065e02d40708ee6a6673a4476b84df26654e6e31b8631030e0324477539983aa)))) (q (q (ReplayFast.packedGroup 6 0x139c2b791acac4750b44929328ac432c6c2c28b1cac3f2de45a08f2caa0b4c6ca829166ac3748046738f2916ee2e2c7988c13184e30f46298c6118ea322ca858f1719de48b479690d321ba48c4919923524763374675961aac3b192427885e8ac37340486b90171f6a4d7c7f891251e0a4dfe82d8cfa9d7f30cc61a8ebf26fd5866441948aac2f46ac4b79166ac2b37b46f892caa2db05b48b654b5a96a23e2b09d37909b63b7a8cbc8fb1e96465c2088f5eac235634876818aa96b52d47a64ed1879a3b42ad4c8f90e8a56a2b07d2690cfe1f42b06c0e52025582e2cf85a11d21582661990691869581e26a85ed0aca4612b02c4ef22dd580e277916eac03164c9f455ff91fa56ac8a955fda0f60d7c8ab55fb91e2069c0718f70ab4356844b59280abf323d444f95f78be246ea900cb992b1a2e5a912d225240257d45885201a4022ca2afacb1b163a2c244a28b06ab1f563c47b55f391e622148a855f188824a3a98fc23b263d57be26d86750f5957b683d834122ad440e88183230f9d57ae76184eb297157a620c93caabcf07748c94ffd8b1a166c2ce88f511fa0dbc11d8ffcabcb23bc3119478abc71a7c423882d104957863d7899d0f65577e223844b1d21577647b803b0546457aaedc1250242241aaecc3fb21c5575e48485f1111646e2aeac8fb22b6269c8cc55d38ed6538413d55d181c60632aaec8f3110e18c42cf955cab9f43a4927918cab9b2bd479788ef164a2c9c9b58b0723e1572e0398193202b40540c355c985464d4c80255a383e2568aae3c8af22a957167248e94ab870c1c95e55c191ea22a42c99299260e46f2adfc8f11dae414aadec643086e126aaddd0ed034e46ca939c8d30c8610dc93955b991a63b3c32195b7886e1872adac8fb0dea3d82a1dc8ef077650ea7dbc74f1f6d56ce27888470f9156c620c95af20be3fbc3ca947aab5f18f4252849eab5b3b8c77355ab8df223eaad4c6732051465e47d8f4b1d2a19fc8cb543b9c1250ea854cde12151569e83b947aab4b0f3c81855a385160a0a960c66b25813b4647886491da1568620084a108e9567e15e82bf2a8142a687790a8ab3b0ed423b559b8d4e1aa47d35207830a24ac0c55319905e4c62905d20b240e2db45b78b6516b2252c5ab5599a0de4702acbc8850f59565647988852555389e2388e2708dd564e44988f29e4330cc36d8c34a8cf3854705849ca79b4f444778e9723023a4489193ccaa4b549447e4ebd9d7a519a911cebd24453cc67988f209d933b245945225a4022caaa33d46724493c5ea338ce09fff3ffc6438c9ea3ef3b749a58f0b21a247da78fcf1f26963c5c60e55919e3e3062a34cf1f182d3ffe7ff94689e0f328c783554180fe5502ac7c847066623c2ac6c63711e537262ce851d0c46496aa51d4a31b9154e66f59538aa973624aa554fd8cfa53f2a2fc43728bd49c693888f2a74707fc11c93a2aacb1e1cab251b5a36a23caa90c6e32a413ac64258eb0a4bb4974477540ba81623d2a26cdeb289950fe06f943ea673064c0cc933922c94ede9db88f2a6874d0c47a558b855a4e8a9cdc62527354d5634e9354ab1307440eb882d0d954e4e0ea9392a56f149c95b52a586164a92a61c59907fa491a770cd811dc155661009558a8af1a8ca2b55159bce5452a7bc03529ed534616094d0a0470f3481154818de6520284dccf719f2426ca615283857e4a0aa21d44311f138660378e18ab0f16441fa840b21c556162cb84cf0a2e45baac1c59908120fd49235581a0f62174842557fa81e3adc30981829dff3b6c77f4f2fa3fe3cbaabed0ed0c86061aa69c59129a55046a0888f4aaf71aa43538e90aaf3229c8a7557790664e82abac675105a1b0aab9c07d260155c615e82bf1d1d55be2cd914aaadb23f48379148aad74c0447b5569810209eaab3c18f20d95596202955eaac70ef43645561a0de464aaafc67511261c62aaec4cf22a150f647e86e3114e50f2aadc6312199556615e9396aaaf3284783508f91e2211c847555591f61b9420a8f5eaaa70384aa8c0392301553e7488ed709d6163ca9a554d9c0a11d2aa5d253272d551eaa388fcaa9320cc1e086c2aa8f1b8c44395458b264f1aaa1c6e32a4155060408e8eaa7f23f498091490102493aa9ed3a11d2954ee1508282aa7349a426c87aeaa6f23bc1da9478aa6b134c8b75457879a515aa99c3cd251d54c63ec867f0f9554be9c58e94a9f71b8434094faaa5b0fec8e9552b9122458aa94c67f26823a52a93d0ed25bd54968a49183249d46d626585ed2369548e09e937caa43221ca8fc59329595476a8a8e90a49f0adc15c8e8ea49b493492782b71d1d538e47994e322a1546ea7288eea9a70ff4a69551985460a12a8bc07f2305429674890ed0352069c47883cd1dae423c85255159bc6377c2c793d8aa2701d403c8e8eaa2319d49605403a806488aa7bc06501964f42a7cd4f929ee241aa87cf1d1e2a40bc9b58b06aa07540c47d910f11f151dea3b83d111e15436645950ba8d232747ff55098fde33e29bcc56926f1541e2d285a31d2154167278e94aa0732041348c82a85319dc3d8540199ae336c678922d245e3ed4a008ff123f650a486b5501911a458aa7fc41911f553de61994f7186953f633391a6a9f719b48d354f9986a30cc11988f6a9ef08d447b523ba4763b72a7ac9070642) (q (ReplayFast.packedGroup 6 0x23ec45a84050f0e10e49e296c0ae3f063c0d2818aae3b1f247769192a75f16449d7571b85ee23cc040807f238247d4b5d82f305f223dc87988f128ae23c43c3840505ee0be4ac788fb116a4b0c7a28e9b09da1f249928e8ead8323ec47887872b1e1a7c36f96c10f324da43a387430ede139c40b88c31196440c9b387e10c7e24228fac32311ed43460c781a5030d39ee73a8e7a9e1723f41ab8365237d47ee86f91fd23f64d2e7da8ff126bd3b7620c88b32ba9543e87988f111ea192495888faa6ff339c675937ea86347ec7f8561b91fa0d5c1b391c2ac8f0d5c1ad8906ae23101495c971122813e564798f9511f6221c469859b0dc6229c43c56d3ada6591ab68d6d32da2586ab5ed6bd2862543a8fbd6d128625af48fb5201ada250c4b5e92011dba4d2c78590d123ea3262a00d6d32801508eb5e943128454466b699118a4675b4491951e9a8625af48f45217ada2485a800d6d120013aeea188ebaa3df5b44a1896bd240247ba86cd4312d7a43628f6d4312d7a47b28f3d4312d7a479a8f9d6d12d7a50c490091f2a21750c488551eba8625af48f5546ba8625af4a354f15a8625af478a4f1ba8623c6a817d6bd205d478eb5e943123c54816b5e9204a4075af49018b3f16a948e6b6896bd2862480491c4fb5ada63ed27f8d6d31fe15c66b688c52ae2f5af459e5715ad7a2ceab89d6d118a941ce4539072a2233b3c4124f959f2a4442b88c787078611bab87c78725853e5617b82f905f6570c47b570b9032205430e511191f64444b8588f6ae1b13bc3e4511191f623dc47e82f722220924b8488f3080a18941ab835b20f65a2c36f89a705f20bec193970d05f20bdc17990f311e2444447986e12e095c3678791510f0e5afcb8684371f295c36882829d120e066c0d1813d00e60632b7ac3bd27163a52888d11111ee23f4b7a88f3080a1e1c11d92c2adeb5bd417c82f705e643cc47888f32e0a5c3409e88fcae1b23f4b4588f3080a189417b878711f6452483d8e491e865c0c1de9706a22323ec4798405222223dab85c8f3080a444647a88f30b1a189417b82f305f20bec87993f911e2149c32088b322224bbca9495b2ae1323f48df894922915c1e21b907708f15c16a2b9680ae0739247a657019e865b12b7fc8f10c8a0f34adf56fd84f624b414156fb854601f413c56f989ce1f6cb3556f5adea53ec47d53078bda4c1ab7bc0a123195bd66f28de72d0d5bce45995b2addb5bb48488e4b1c7e59aab78d13d04f15bbe46b84450c395bb67218e510f995baeac690149ddf5af4b689431183e3bbaa09d6d323fa504ab74d1e10f5d5b9e5bc8b431e595b96417851d10395b8e2699596adc35af4a18910b205e501478a56df878e4b6ab6ecf2d23cb479479856db905a2072b6cc6430b1a49d2b6bc3bf1d295b56054809f23195b4e47d8d45116a351ab68cc492da2312447d86e718955b4647c823f189544265b39108ad9f0ffcb66d6c52d915b2e47e88d322ad5b26239896d08ed4cd672893349c2b17cc0b588f49db33b6470a89a30d913e562de913b08de38347ca56c78a56033c47856c5a2a23e548dc56c381424952b60c8f90dbe1ddc8c856bf91f219bcb4656bd9662503c599545191ea2d645b29450ad7723f41af823b22915ae6039829104f53fde47e823b1fed5ade61986d318695a0e47e9683238159e63c39678acb733ac645965aad6b37c46f688fb0cfe49a4a5256b3a97633ba801c83320055ac62939128ad5f1f643da528b81b64a2ab56d0d321b938ee71d8e90ad5748d491d549b8fb2526ab54cb6d02d22dbab53c1a900fa4b7ab52c8fb0cfe5294b51ce7120555a86b43881ead3f0a8c034827cad3b23ec81b89ab23315a6e74894d5234d5a6647b83290406457ab4bc77b2d2b1e3c141569380fa4ca278ed431150650cc78e4f25a8623c92b0fcb4d16c2587ab48d46918555a3647c87872d195a3e47c82830f125a362029092ad170d7c1588ff7129246fab44c28f00d209fab43c69d0d463a42b42c82d0f695a0e4af9084ad03165c2cc8e909e4b50cc792567f9fda3e2420c88faacfb503c8a4567b88321d02b3cc3b70d9159de7a587230e4a4f2ab3ac821134a207ab39c847103d59c69298faaacdf1abc358846eacdb14b48b7566b8f9a26843e74f1391e20f2c7898f491d2210549e7566981be039c7a75667853a0a2413e566591ea1924958566388864a3ab30cf3116ee2e2ab2fd18f1d2959761a381849b7336e4749565baa16336ab29d65322a5596627887d2ab8b4474ae24da9a35236a48c4565591f21014b2a56578166475a798d2011e6147de90091f6a1bb480486e4f33a4023cca906d20124193bae9008eeaa1b3480486c4eefa4023bbab2ac8f9110e418ab29c997229d594643d93c0ac9f10e43bd876eac9b136483b564ba25e0c2c18056498eda020c13d564799ce3c5c677922d2232416c67f555d91e61014aae5645834e060ab21c07b006a4602b20c35906ba576a8d0c35d234158fe47a864909e21034a08563d89d6477ab1dd5e124f6394474a54ad8de252b2b1cc0b505c158dea3b83cd1dcd58d601c939eac6720f418693a1078223bab18c8fd110e1b8c8ac562f985a506ab16c8fd11aa1bc48a9562b886e189430e535b96f6442488a935aa90738ac3838703290558a61e695f0ac4f512c479562591e2) (ReplayFast.packedGroup 6 0x3c426e9cdd511a65d142cd88f2ae731014759c8931d65375647e8dd5049208ecb8788f29bab23dc6ea9739255e0bdc17982f905f643cc6e988f12cca23ea6e9d70911fa0c9c09e91c11ba6570a6eacdd511ed4eee3c7877704f53f6629184eb2a69513696992c89bab0be417b82f321e63754b9c88fb2cca23c26eac2fb1f2a4abc6ea88f311261014ae590152b1a5b2425084a32591576620b95d89bab23f46ea823b04925c3c4794dd591f63e5417d82f705f20bcc47b93f921e623c4293973911fa4abcac796f91baa1b7c4d3827904f63fb4151878f2cca3f94b84944d258e41ec1298e9524d219ccb99867f21261ffc3e8861d0e5a3f626eac2f905ee0bcc47b90f311e25ce447e92af11e63754b32813d05ee452420282f904f6094c88f4dd585f20bdc17990f311e2149c46b95e2ae7f442cb9f573991fa5ce4124823b2e1e23cab9cd739281e4abc17b82f905f645248e08dd51ba623dcae1d07b2b8610dc0c288f3032a063c4838675053a09e4142876904a64eeab9cc8fd2e7208ec124970f11e55ce6b9c88f32e4a23c4a0788fd05ee45248e088f71ba623ec17b82fb05f2570c6ea8893080a503c95792412b1e0be495785970b325ad433a968729325c12920c185032a063c483829d04f20a1436f828724815ce619188f6a0b341647484e1d83460632b5ac6df1ea65be437082792d6a0a8c70e5725865223dab87c4052e1d59de7168e94a3a71e1c33a86c2a55f4abc8e996772b565c94441973922b2229c47d4fb1a3c24632b9cc8f311e210ec040807d2b56220c17b82f305f20becac7823b068e3d3c47d8e9b2b523f3cb9c958d0c4a062c87688f727f23ec4845974508d62054a7d90a4ae8b586447d52af865223da958d58d285959de8e9972508763e5417b82f305f20becac788fd048a08ec12488fb11e6101444992bf2b525ce4ac6862500fa0204aa090e91d36062c876967711e223dc9fc92b121165be423592af214a478433694fb10061eb2b3bc32911ed5ce64798893080a10ec78791512576478426d97392d914abe03e843b21da429433692af2cee40a2923c3fb082a491a8e9d1d32e8a23cc44997252b1e543c7d89747027a50f447d4fb191e223d47d888a90c9213c42069441267e5322ba3cf9511e6224cba38ded1be24b22ba3d58f05f20bdc21d97252e8a474c03e950f1f2a23c4ba3971d1c7623cc039974105f623ec2028fcf2e855d1eba288a711f538ee47888f31126101417d958f09ce50bc26c8e49100a42743128e3b1c9a25c48d6550f864623da8e9c32911ed5d167ca88f32e4a0bdc17982f92e8a474ca8788f6ae8b23c419488f6a3a701f403988fd080a10ec17b82f905f6563c09e91c11eae23ec7a9971d2df25d048e997430cfe1f643e85743ab1e5be483b96c92b1a062c852968729f5474e20a86e523a55d06449840528be18943ff96c92e6641dab9cc0872e71510640b85290a46510443c534ba02e44949a556198dc65862b9fd02f27ee5af2a0acc1f11ee30546139414ae7b1e748aa573ba58e3a52b9cc08522815cde33a90629c7723cc47884d909ce423c8d790ed1c9a38ec0c55735ab1a062a852d0ed1d2242941e69072a85f37ac6f784d9285d5cce33996ae9c77563484857318ae615dc74a5725ae4a224c4794fc19f82014270ece1d0c8a41dcb988e95081e4b1c24f8727079a38ec3e45731a89a0f2c394849eae4b5c9420288f2a11756a4b7c94b51dfb41dca2683cb20e725ec24f51f5aaf61e643b7572588763e5403988f3238b1e1c4168675259a1eb495385b32551384e7038e1323893e567ca972523ea41cc77e908aae5f3a8474a57279e961c62839c88711e5422ea079159114e23eaa99d14f2a653e5647b91f52e4a23cc443914f1f2a47d4b928815211647d4479859f0b425a1a7cacf95086a41cc8ac88a711f53e568fa914f1f2a23ea839d60b29f623ea8a7c6e311f53e568fa82fb05ee0be417993f921e623c47ca914f030a23cc202958d25be43b487597252b1e41cc453881726ce5ad483b96c8a117422c45388faa29f47d48a786e311f5453e8fa88f3110e5c948a7940f22b2229c47d514f91ee47d4b9288f3110e453c05082fb05f20bdc17990f311e24fe48fa88f32e4a5c9c47d572d8b2654ce4549158a29f550447d8e9d05f20bdc17990f311e210ec4538fcf22b2453c76b960b102a54caa2cc78728b15c9e44382f705f6563c4539159255e515cb0552af9d3a1a049579540a5870f2c7b35725a3ea5c94ad5823b11e610143c392c2ae4b3e54b9288f323ea0bec47d9727202623c49aa94571f9e3b5c74884ed23bd5c9e47982f705e60be4b93572b8b3e1684a2c571d9d3613b4b8e9540ae4b47d4b9288fb114e23cc7e7935511ee0bdc17982f92b1e43cc47894571d223a6c2769541264a1f22b94d60b076e515c7c988f12b1a514a9aac6e30d024d52b93c8fb11ea164cb3288f721e623c29c4c36727115c9619188f6ae47063c0d1818aae43436491956c19ea63d1ab86d70d1d2136ee22183b708dd47d68fa88f6ae3717bc2f692caa3eb23f48fa813d05f20bdc17990f311e2503cb3288faa3eb23f4479840523ea092417b96bb0f0e4b0a8fad1f51f2a5c6c47b82fb030a4b7c6dd90eb11fa0bdc8a488f3238237541ad835720f65aec17982f921e6570c483829d04f2))) (q (ReplayFast.packedGroup 6 0xa3c79e93009e273fb478957518f325d42bf7d7f711f623c4bf7979111e55fc6207919eaf234d5445394572fc15fbebfb88fb11de563c479878726aa229c4788887080a518cbf796a51f9e515c09e97912fe25fccb0596eb119213b48b79333278a411474a8f4b08e6103c2dd919ea0f313b48ef5073a0ee41cc83c508d96da2dbc84695c0a91b22cc9838f4b29195fde47d97f72fd54ace0a293031e9e4412bfbc8f32b1e23bc47e88f12f9e01cc09e94352b96035447e88f12f9e04f403992b72f6a5c3cbfb97b2a58723c433a97b329c2574ca398789223e4b0c95957f7a9c251cabf5c8fb2b1e23bc47e97ef027a5bac479878711e24f14bf557f599ce335c82d9312add723c4a2b843b08664b7cbf897f321da13b47b396eb2cd55fceb438e3b1d215fc629196871c763b5aa95c787106254aabf7c8f12f9e23cabf6d24f2e115faeb7c8f4b2ac95fa63a4919ca05f40bc794507583e241d2b75d1ad1c9e5baaa87cdef2a1d5f9e0d4813d25bd5f965a0946aaa5718d4a9557e38476568abeec8f111ea5f7427886490a52414e1e69052afc3582cb18504391a21a7c3cc9042a08b129483b84a709ce4114b35534ba1ae3c149a551f58eee10e48fa57dfa1ae4492beec8f52cca5f5c7d357dba60e46eabecc13d2d4d5f5e45986812b655f5620a8fe0afa713b4a9a57d1a9c255ec14157cf91ea22cc20c86492f9b13c4a084f279e4e5c52ae6d5cd2e295c6661f9718a4e320b429696872f014516a7391449c935edc5bb572b91e63d0cb958e4924e15f2e4788b0926d63bbaa31c8c1106218d4a3157c9a8724e42be3d077214611d27f8d39b1f254d7e66d90d719d6405c67d8fb526bd449680b8f051f6a44947918ff11e695e1641686752f095f1683d835f20c55b0e06396c2af630814bd89352a89b224ca264dd991de064c06a8027252237640c355bfa60e17542e9938aaadf23f4469956e9bfb3a446fe95beaf8749bcbe0d2991d294276479888721321f3c7258e5121395efe4bc8eb4abaf575c47957bdab764e6abddcea31d7d5ee69e096c8af6f44545ac57b5905a59d2869d0d321b95ece4169672af0b23bcbc2917791264a448bb91e10f595ec69279758a5db4bb4aa057afa5be5eb6ac69474af57539c0c257a994de2bd44778a8328665af2bd3c0c72eb149f693e9094af4b23f409e9682af472db45b794bf02d605a488657a19e2e33babcfc18f03195e7692796baa1a75dd4869575f8b1e5d7a85ad24f21695e6e83b8fe09ba7374c2374dd9821a3762bcccaf511de23c4584936b2f0d5e5e03990eaaf2b309cbc45793865e23c2bc8ced7224d5e3e5c78f32a9bf3674a6f578d964a5c52a00d557191652eca859400af170ff49fe5789987a5c6277acef524d15e1e8f8902eaf0b448c01686c2af07318463a53fd8b224ff2bc0c81f1326208abbfc82d21c2264c40f577d9e0a33fc86b934aaef713a43ed84d90bda4612bbcd02f16995dde541943323c55dd68178f2caee730cc61a8f210dae24229afd35f2ee33c14bb7d1251fe15db660a8c26a13f23c476b909eaed73cb4b5650d59916309c63a91d1987a5c646304dbd986608c461a5415a82a5c62b9bc8832e6d374633a96849bb33764ac78dd0ae632c6c58e947d1d425cc2b73cb4d2dcd37466e88dbd066a474486a8338adcf2d5ca6e8b612dcd5da64418878aecf2e2c798511994de2a0ca1991eca827555c91394bb19de33fc86b9412ae231894b8851eba3d64372a97d3672a5d4c4e91394bb26264462bb2c3bd0d895d8e67b87dd19f15d864848ead2bb55d7e2779534aebb4e249a357438cea20b4ba1575b8996138cb36575982825b0ababc89325915d564439600aea7542c8fd57518ee61a7c3b754839122222c484511b8432464a88fc291105a224c88f911b07fa5a1ca41574f9d22530e20a94c2add723ec1e5848709125baaba6c675105a224c3d650d9a1b23bbc919974ba22e302aba4d2cb12ee402aa4ec8d3114e5272ba1c4d90f6d5d0691892329c7719a4a4c571d8c66458aa20c3b922c95d1e2c785911d21543e6f488fb1e96103c80450a59fda44e2845c74928855c1633987b6aadf23f4443956ead6b0ca447b50cb91e6224c8655241a1ba434c70acb6d1c2a2dba938d2711d295c96a3b9180a3f7339c66e937f19d647ea7f4cec321115abe454970ca29f06a403e8182abe70eec25191caa4e7169c93955c591de0f044198e46a2573be44788e95079644aa6eacdd511de571431888f2a3f734048fd56eb9e963d7aae2cdd52b8a5baaba2c67f20555716477851311e6136c7ba532b80fa4caab75c8f1065223daae0c5fb12114fa683b91caaa6719d484955d98b4a57628e2d0ed29954abe26d94e2ae7f2c1cb9f88f09bab375495786e311f5374e7068472a55f4abc6ea8dd31f2a220c8e288f705f63e5417b82f305f2563c87993f92a6623c47f284f127d222a4479938b102e101499f95c12dd657128e2c88311a621e445588fa9f2b164c4794dd3a55e37546e982fb11ea40547ca958d238a570c85188fb29f62054ba24f959f2a4abc6ea88f51ba6471417d901511e61014ac695f31e1e572cb64914f11064aec33996af0ffe20ac4138fe910f147164798dd50b3e471485185a12d0e53ec47d51c59ba623d46ea82fb2b9623cc2028f9511064712ae1c8f3080a) (q (ReplayFast.packedGroup 6 0x576621e95d8acb7596c67d57dd99ee1f7467c54ad91564f5aa00cc612801566e468959b29595c9e26c9184a42f09149cb4f1f9d2a3d2c8cf55cf9b16361cae75671828a361cb3856ff9bc23774b7f52738c5249cabadc5972eb548369068f1e9dd73bac78f520fa41a483a791ceeb241d3ed67da8f229e573ed47955713ae26485aa78d71318cd5c5eb898c649d933b24b8b5225a44a5c5a799cb911e655c565939714a28b019c8a2579daf3a23f2bf0d7e111f95666acc88fca7cf55ec9f35333ac164cca92dd40f24b55cdeb9b88f8ae5b5cb447e568bad1623f2b0acdf32c2958a62929628ac670c2cb1950a99bba42a2a9ccdef2a71552e6c2954aa8a7503ca2950dd8552033418693b09db356340cf578b8dd25e2abd3c2b92f4d3f662c78fd8a75f0fe49d7570fae1e23e2b31c6a12cc538367068ed8a7470ab49d1543fa87e23c2780d1e11e013c0ea3b8f02afcb5f9486e57f7afee53c430d958f11f65fdcb9397f7088e53c2b93d727224d5a2611d9688a6ab1b4436793309f5f23d42d284170c823eba8a2c193228953c6ac788fb2fee53c49aa509d89de529a96dc3c925b557067e19686a6ab23f446993552b8241faa78d7f729e21854a78958f2fee184c89354f1ab1e23ecbfb94f111ee427447797dd11ae264c92397fd1c965fdc31288f29c9701ccb94958f1c96415cbfd97b0a0af563c72597812ff6415abfed6872fe658a493588f0af631e1cb0a97b12e0d5fee20288f2a0af1e1cb0a9707077a1ac482b57ddab1e449c9239726a13b23d484e858d11e5427647a88b3213a13bca53509d91ea5764b93912711a623f446b87872fe60edc84e80732e525f7420288f2afbb23d4bee841923695f76b0a9706af630ef435d9056ae5308ec1479300a13b189447957278a5a14bcbf954f1afee23ecac794f1087a1104bf9852d0c36449aa78d7f729e21854ac797f72e4e5e0441494f1119a231447d909d1c965ca4479509dafee5c9c47d8e3b11e61e1ca4f83b7248e3a42b94c787080a527c89d83bd0d763d2c38c888b2781529e47a8419294d5c9ebfb869d0d465c9cb4088f2ae4f23ecbfb94f1248e5c9c4794e4b89c659ac725966caddb59ac7199094aeb35d6474a92691de638ccb3557598fb6138cb3557278d461a7474888cd118a1e1c3128405293e44ecbad966f077a1ab47a5972711164f0483b867f0fbe468ab93c78708de59bc1de9726a9e35fdc47d958f29e25d6447954f1a9e223caae0c5af1d9e449aa78c787293e0edca7894c32fe55d6634e912729863b3a822c1db23253ace75988f2a5cb105c97252e38f1654026ecd66b0fa222d485356d39a665b4aa35d46b21b950066478c75280153eea7d8ecea2ef18ac3108feea827500c6479412af9b23d445986412f99497e123925e9d0f163430e525f9e9e493cbd3578596ee4792724ce492c3d5b4e63d8c8f2aae3af4b69950b19163fc66368c74ac33234cb0c4efd9bda3bf2798c23b1df547a68f48f30afef23bcbfb80c91fe2572c47d88f52f0a551c479578591f623d445988ef1fe2064cbfb80c926121064bc280732f2e4d3cabe940f11e6043c88384ef24be3a1c8bb8dd9133620b444987b50f7e57528bbc8ef11f65fdc7f893090192064cbc2979700e64d3c087925f11ea1064abe88b3281e441c27788f325de04347438dd92eae20b433a930b264645dc01686c09bb305140398dd91e9e4b8a743c69f1c764f7292fcfed0f3223dc959930324bd5e1647d88f511de3fc4bfb9309083222cc0c980c92b1e01ccbcb934f2afa503c479810d24de50448d992e509de17acb43978511f623d44778ff12fee4c2420c80c92f2e22cc0398147028a376492790e91e9e23dc0ff92e3264a1e64aea5785aeae20b433a9785112643849e587b50efe1e147438fee9fe323bcbfb80c911f63fc4bfb9045034e23bc064813d2eb210ec0c1575991f65fdc822958f027a069c3c388ef0192062c80988f32b1a01fc0408405278a4aa4b649757249e5d64aa08f4f2b823a744798405027a1e1c06496ed114e5ca484e56ed827a03248a4907b2dda23dcbd89324ab8310143c38f4b20ee4b2c33796bb110e1c627f8c8fd114e4d5447e878711e658c4202940f2e515bd636489a30d8146d647a88b309d259ac72891baaff313bc87a504591de5fdc06488fb2b1e23cc82281af00fa060c9cd940f2ff246d2822c40511ea22cc3c38419275e411421d84352fe613bc2c7940b28223ad487696f51fe1411647a8405275e10644598787278a411487695bf2b8223d420293af0f0e121423a83b72fba379cbf955c1afd65fcc1db8f932b1a062ca078eb5232d41163c393c511ea10149d784191166504482284ef09d21e743ca96872fe638ec1db8f93274e5f1c31a95c0aff3101447a88b308324ebc2458435282213bcbf951b591e6101447a88b30f0e53ac23783bd076e5fcc6f391b52fba465abf5c8f509de163c8dd55c18cfe40ec3e8504591ea10644599411093613a483b8f4b0cfe1d02961d24f22915f7647a88b3077a0edcbf9970d09de163c33f87312fb55fbe20c88b3276a126c9e592692cd61f44274867f20ed5e466ff8e90afef5fdc47d979111e65fbc47d88f100e65fdcac788ef2fba064c80a96c7224e234406880d51e9e229c09e92df21da4d9cb5292c2af2323ccbc888f0add7) (ReplayFast.packedGroup 6 0x19b4a7253e9886e18a472393e8a883080c419851d28824b14c6188f30c46080ca2092c511f620ccc5f851d102a231440588cd31924d1c12296692d824f3474b83b91e9e45940a098c6a68f62fca208815118a202c46698c92e120d5c101910505420a7410180e328fe01cc09e81a7268d630e31484370f0e0f04af995a11c8e3a5440a93a0b18f47848ee56c18cd252629a3d347031946d647984d522ce39348e358c991e6188c10192c511f60ca4419851d11ea190c20c858d319208ec1229669236a3fb4b608fed048a08ec47a858d0832190c228844b2272631ab60c0732272631c74b83b9250a569495992f71c8e5b0483451b591ea163447d84190c8646d412382450c46630c9e68e9707723a3cc629164a36b46d42f5926cb19323cc47a858d040620cc98891051fda372ac63d3cd0cd2469c967872f26ae4672c62d1e12ce1630e3348681234d46d647d88f5083246d44598f5f26d243ec36c92f8a88319d441988f31126136c3d6533da67a23eac5fc203317e4b1428e88fb0dc220cca2058c191e6101431190cb2a6e5a02a20c8fb11e6188c33a94411126136c2cb92ab0f6e4c6c9344fcba4d21eccb998fcab17f23cc26d8893105e19d43d658bdaa0a1ecac5dcf1b1e4a2a0c9888a6ea7d318a49f458b9907657ba932d57b24c962de47e859b110e452ac5ace7f278162ce24e8981092d56de31495b69ee3038c1805885b10a3a3c01c8f70b16304a474958af85d60ba4483589f8e863d2c1df989eb15b44f41405413982658bc6169717242231e4b89921f2825531e47e86e3298d62ae3c39882a0b30dcc0da91cca883188c26d94412e9d4cf699e92cf21e24e5482c58a99fda0a8ca6b54d388aa534a8d2d1a5121146768058f4b23394f3612494c32e9e3a6c7a792a100724f32baec07301c6069c09e947f2eba5742ba7cf452e9d62160739884b14f3b0c2a78ee6b14b15ec87d58a385da45ea862d0c531435014bc6589fa09641f2a84d50919ed4c461019310b13b10647a5867f11661d02c4dc8d72af61dba6e5c8fb083222cc8ad864326ae42746e59196a2d74c8c9e7916a9b970efc98593cb25ee396caef57fdaffa48ca6e3cdc71b963b027a8c2c71ea162667668e90a363391472891b0b12f09c48b04ef58faa1f5c77a5895a8ee00ec24a58939126607ac48ceed1d81623e47a836f016a433ac46c36f2c71516e47a836f28b5622e6e38dcb20d5622618990f2a18b3cbcbc690c52e29621e32190e4ade30a8cb78588581be3a3ac41c3c110665a1c3615881a1da4d5a7a8d2a11ea161fe37188faa22320b4888581d96822d2cc0e88f2b0fb2ddc7994e1b9fda386ac3dcecf224d61e62f790b2b0ef1f444c687cca13b23d4459909cb0c722cc32197ef0e4e5c343e487d11c02618ac3ac60b0c12206ac0dcdeb09b2606ac39c8f511661a8cb439507213961c61de84a308e16036220980ca4db49b447a586f883246cac36c4ef0f9d61ae093918eb0d356342385867877a11c2b46c9a72d1961966209712b0c713a43ec9072b0c34464c2fd6ad222a23cabfbcdd52fed47b647991ed222a5ab29a7c073269d617603e939ab0b7563420291509da33b4447851bda64a1f226ddd58d032610146dd533f91e223d4278933f25af441c96b91bca6434c84bcb52d79c464b5ac2cc4eb1e89615e75f8ea12c1152d60f896b8a873051c0a290e92872464aa00ccd72e2e31e490e9403280153765a594dcad834bbcb60908aa2bb10648ae5029a05252d2bcac8f7183e445cbca4f1f88023c7a850d687214161567a5857521f5614e3208527309961463cb88b10c964552c27c0812b9e550290bc1ff242d40a63379028a5af1f3c9c592d71d295dbe5ab976f11e93cd661391d0acab1e1cb2a4fb59f6a3cd2c26c6252ddd5d4646b844f2ea1612ea07859b238161260a09656b08f41ec4439708b08b23d4320858d1ff1610ec139268b08310ecac696c8b07f43a4bcb51e99d22134c85857b79126422a8f2d1e52f6e47a2845c403211560f61de94c89dfb37ac77e4f0799163c1ac1dd541202560e683b96c8b06f1884239551980d25462829c8f10c8a414ac1ad591185560ce7178fe0b063323478357bbaf76582282ec14320b960be0ce91a09ff323d427285ed1ff14bc63a492f0b05b3a64837582b9fde242441a87b0b05344f4a8c57e988025fa2c13c4010e921c62c12ce271d29608e60f88f7182a392c6138c0b222e5e22c10c4d32bc1607e74884d30f5960767948e48b037163498385d0b03341ec44191489f2313647c84f1989e24e2a795cf2b1e31605e33f87c8b02b5be43cc966b1dfa4b1c93452d98f325fba7fccff912fa4b62c09d4dd2ecd60461db8e90b01f15bc2b88908b01b1e1c1db949eb017100c208919eb0130b6c16b91c0b00f25848a4580583e25462b9cc8f30b2e1894b9c58039e3647c2c00cc412e2d5ffe63692349f7308ec14596fcaf57091412395412f55460e02a9182a8570324a1550d5a1aa542a782c58d2c555dbe4798b41222a5daa80bccdd19d6340486b90171f6a3cd4bb78f0519f633f47dc8cd724795ec66058e4aae632c1c4788af511de5e2472596b71b7a5cc2bfdcc7b191d4fbe9f79788a0af22c4b9e4e4ba1b65c64bfecc1f24615cc6b9891e72d59449667d9124af8b19a4be2519d92ee4672923c7492335))))) (q (q (q (ReplayFast.packedGroup 6 0x51dc7358e8509021244c9f8e2b2cfd64fe47b82032d2e11c423a897311e53a1647b820311e2038c2f48e511d0a64fcc744e6ba1da069c7b758b7876e3b0c0718ddf04060ca485196df251e51dcb1b98a7316e39ac7378e710d9259fcb4b58b7a0ee3a54c5b8e1f2d2e11d2ad2cd072de623c40718ddf0f961f4476184e92b1e1ff4421884511ee080cb7d93f50832428c1db96df251e51dcb1b98a72b763a14b4b95a527425f1c70f92b09d0b3fb4b3f991909363a1474a84a524424e827facd072de623c4071828b03f63cecb5c82832dfa020c7f696df251e0edc20c947711ee0ca4b3f882d1c561f2c3e88ec309d2629c42188452c6e126cadd84a520ee3a149108e6d1cd21b32715c41911e21f6c738926920ee4b1cc538e2ab27b1bd437b8f992d5e341c408993cb1d363a47fa54a380e65212c74d8e91cd61b2a7fac8f11fea528c75092b19d2a41a4bb24e2b91e238c471591bb2d924a8c958593fad2e3f1c7f6967f010639c47409077244218f424d593daebe23cac9dcd070d46203cb57593987fe467aba8c6df2ea162b615198acb19740f48808033319564de33b91869b3344046cc8ee6b26b629cc99c93d22f164c6312847108e60ef41ff9268ab9b3b0c77350c5a18a5732c97cda929be4622c96c4db110a49eac95c8fd11aa1bc4a1b555ba30e3b6caad88f2b253166cc93c88522b15586ab08e8ea9133b6ca44592589b622143d94f859d1e517401c811ca3ab07848ea54d9a9b23e143da592391ea4cc42c6926cb24331ec90f9403244e48bc7da943121ae33fc67794bb2aae3fc4648591f9bd237ac8344f7f91ee3fb4835891d1efd647683d88852e11646e483906d25796466c5b88fab22f472c23b84711db61e3c8d45915905a421ac89d78d22625732bc3cb0711e223bc57991312f0d4076423901cb2231d443ac8908b21f3d4c45591c0b21b19aca4c590b80e65ca2c84c77b27893e764238f9cb20f23dc19181e122bd64168f79903a4764804c80d10f18b1392672488f2b1ff3fccbb358fd991a542aa4bc59b292d63ee3cc8f60b1f3229c47d50498cee075441d87ac9b3b367482458f789b6565ac7ac11f01564402c79d1432475522e44286f1291563c68bf8ec3207a63be47a8643282163b647880cd065249d2befcec323754dfe6738cdd19d64dfc68097deb1d74aac99a8e949ef33de447e4fe7905a3f9ac74ce611cde1f2ac3fd87f0d9e3ba2c73d58d032611bac72c0c92d8e23c4b3ac8472ce93dce7478f7331c75174aa858c591e20324c6250c5a3fe23c45848b11218963865a5945116ce4d6a6d0cda11b4a462a957c8f30c624abac6fc4050eee11ca6d3cdab1b4e462ac6ece9127ba4a12c6dd4e10d3e4012c6cc43b04f1635e7f6879904fd4f36a7096da9fe73c948ff8b112f1a2d348f18e4911e54fce1e0883b0a7d3e6e1479518ac67166487158278f0e609a9f4d3c12b7962c66f683bd2e0d47968f391e4a8d72d64a3553719d86440270fce291c3e56ea8aec8fb0f324572a3ecb1b163a51f4477913111e24dc4c58575d9cce3a52832d40f0b3643aa821c77b0de2410ab16c8fd114e58b26e4d40f2c8a490c47a5275824600cc81e56d9aa824d44b224ed586323b52affc23b2bfd6346454840d0bd14d964798885236d469687f91a4aa031dd4a8058c786264feac12c30d27f562de7f682a3258d372e1018dcab0ff4cc43688ee8a883113c7434f7986de3de26e5cdcb11fa23cca20987f316d38de3c383c108d957be2c2918ea527191494955b7878241f26e5cdcb0c5256dcaf782b10652147496280e3060220f418583c10f0e57147bd904d1c6e62acb4386690cde4b74a3298249b97372c07195b7281e57bc15883290a3a091c12288fb258a0c0441e88f30c4616342cb859911ea5fcc74b83b91d1e631c8b24dcb9b9656dc479858d11ea57bc158984b0b32165c31180e3281e0ca428e88fb258a51fc1809105271220f4184829d120e5a1cbf9844b07724a1483e9477079a04ac81e57f39e8a5fcac25c58d11ea0db4c254ef79dee4d947ad55b7ab6e634447d4dcbb1a223eaadbd5ef05625104194851d258a038c18095b711f60ca4af782b101c60c0428e94411b9623cc31196d924ea372403988f521da599c83281912eba0924a4e961b225a4deabaec0732cce0ac488282a12eb956de18587870c520f04826883d056244d4adb843727d211fc242864324b658cc33788f5101e5a1c3608f9b11f64fcc87c8ff2a25b0a841b6912c9b9723ecaf783290562038c180883d0a3a112c22388f30c46372c1248245279a379cbf94dcb88a2599c22588fb2bde0ca415880e306020c2c41e9311220a3fb4150975d213a3d146e558d59d8643d2c69ce63260d629e87698a69ea73d4c47d58d18dbe5d42743c6431d0d57be4798893105e57bac67c67329354d1e4179346b19b400490c52f5a7964bd2c65c0ab1d256316aed9100ad834a8413d5669a6de588474a51678c46136c8b3534789ae1f6c84a5305834a4c12c64d1e124a9388e711969ca883510446988fcb17f221c805544191ae5102c60c0890129627e3a3989e9dbb3b7447d55118f0e5442a20c8d32881372e6e588f4ae8b23ec7a597451d295106a2082b111e662e644998b8a883080ca20832931820c2c0718300b183080ca2098890a3a23ccc6088933187) (ReplayFast.packedGroup 6 0x49c928993f230952f67ad941f237623dcc9f94bc9dd33fb4683959f1d3655041928f71107a01f420c808301c63ba468383252b3e3dc447984d31ee93ba683b849b093a51dcc5388f31a0e3d9447788f721ba3ba4aac586985061e3c145986908323a6caa08d072b3e020c07183251f4e4dc468390dd064a3dc441e8fa709c213347d68127230a17b44794fad81c60c94a0f91bb1ca21ec433b955911ed4dc69b8878f2bce3eb426988f29f5b49447508d07064a3dc44798f751f594dc6a0f93711a0e43743c7959f1d365504af383251ee220f403e8083320e3a84ae288f2b20f341cc83947711ee00cc07183251d2643248768e6b20e623cc7198f74a6e356ec9b8586991de43bcc3488ef0782579c68383251ee220f420c80e31c06407c7618e330ba63f7c41e8d0701c63fd408599069fbf45fca3b907311ee3f7ca144e0391de579c68380e3064a56ec7018ff51eca23caaf5c6e311f256ac3788d07327a1bdc7158f990dea3cec80295eb0dea38ac7d38f9921da069c27790f4abd7341c13d878f1fda038c7d395eb2df623daaf5cdf9086e190c47b8419312a57ecaf590f4b0d313849a24ff591de0f0468383251d8638cc6cc8edf0b0a04a47498ea11d2a3f7c47b9429ab1650a4aac4e03a83e4dc69b891baab8b134c44293c52c753eb69e28e94a30b1f6c8c2593f9bde37ac728963b0f6241ec33b8da8abcf0734af34ee98cee5b8a7bac83d1a0e3dd477490ef11dd53664b686c6b27704840958ede9dd350947bad0dd0ce2565a6fccd07064a061c479958d1bf2437447790ef1ee937e647984191a0e20b444284d328c61ecc93d90b131d60ef46fc953510321b14774864d261537e676185d31dce51dc9c64f75899e3dd2715c6f12b5638ac6fc8d07040623da6fcd6fb11ed44761ff911cabe31a8c76795f09c57341c715820311ed38ae378993d0dc623e44d695ab0dea38ac37a8ddf0dc623e4ad586f11a0e4fd48518419327a26b47f68df92b1e20443fe880f11ee59fcc9d83b7251e515cb6f947711e2038ca6c993f1a0e1b8c47c95ab0de24fd4c9e86f51bbe428c7f68df92b1e20443fe880f0dee23dcb3f993b28ae4a3ca3b95fb076e0a847d695c50cee55647018f952685571647886f121ba038cafd95ab0dc623e487b958f083226b436386c31cee3f1cacf83010622571487691b11fe9571681095db1d5a57144d691b11fe93eb647c8ddf1a0e428cac788110ffa203c47b993b1f5a341c47c93f51bbe428c1db928f28ae23bc939986911e251dcafd9343274a503cac691c92a8223c49479477287e05d494191e1284e23cac9fce951d424b1c8768e0320425564c9f8fac9c570a0c7ea878f051623dc35188f91a0e4fd41db959f28ae23c41928f71107a1b0c33b80e31bbe428caac9541016238aca2b88f10162341c0718325076e1a8c74b90ed1c06440494790a9102e23bc07898b69c5738aca3b8dff2c6e45fc0ba928323c203c4a1388f29c575504683959f28ae23c41928f71107a0edc3518ddf21463a5c94790a91c56205c4779385034e490c9a1538591e202c40718325220203c4c5bc8f32ce24302c9fcdc724a1380e3219868ab8b193431e9220a9b34f6c73486c6b0d323c4071947721da1204a1f9541030e3f1cc344fad91de515c4788d07101e204494794772dbe0edc3fe8419274655640f086771f9243c4363878d1cee3eb4326863d24423edc43d94d89f5b4ed47d695c520d164ee6838e971e7664ec7eb807f11de5504a2a90231d9a42a4b2588f128ee02c4a1f917f21da05d49da928323c23b7c2be8e951ce239a43d84df991ee37e47f686f51bbe341c8518419327a1bdc40290ef1dae37fc47b88ef11e2439c24e967f21ba19347018e711d0241dc3f693c110fe518c4794e038946128470188f29bf33fb4b3f8df9327a341c19186f51bbe1b8c47c95ab0de24fd485189ad01ae64ec351928f28ae5b7ca3b88f12bf64374416882510ce216cc9f86f51bbe428c20c89ad2b5643b4735849b26ae62dc83b8e691fe964feb1b8ec311e64edca058e951ce249fa6fccdf911e53f5e0e895589bf323bc1da863128f1380e442927e9feb3e0c479593b9e76567cc63593db27a164c479593d8de2341cb7988f1327a377c37a86f732761b8c47c89ad2b563fd4402852f102237fc8778e031bf21f447eb88ef327e23dc10196fb08324e14ad18fed31d14e1620c95af040638ac32693852d2e1e0c3c68fed207652ca9c2d385274241dcbe3847112e623ca7fac6f11a0e64f437a86f732765bcc47886e311f226b4ad58ff51d0613a470f81791e7623dcad294a3316d387e7418ec31fea5bccc9e86f50dee64ec7428d06b1d359fc24e8e7120ed38ae83990e72d2e4e82c9fcd0721da06bc47b820321ce0a0cad1878f274241ca742d5f128ee52e447b4e839fea1bc4683993d0dea1bdcc9d96f311e21b8c47c89ad2b561f243e588f70ffa210c42282032df6106422595b90c8657c41db8e6b2dbe18ac2f494771d063a149f48fed2b453fd63788d072de623c4071993d1bbe1bd437b993b0dc623e44d695ab1fea5694c9f95ab0de21b8c47c8e2b051e01cc98088f69c571bd4ad586f1135a1b8c47c86f7327664f47fa95a509d2341cb7988f1316e23dac9fc7c911ee563c3fe8843108a080cb7d93f50832428c1db96df251e)) (q (ReplayFast.packedGroup 6 0x4c32bcdc67723513a367c188f51d1a23c40d38e8d2f361bd437b8fd7268a2a0c7c1929d0de21b8c4d695ab2482341c37881fb0dc623e4ad593f4a483490444288f2a4833c6c8ff9225218a2d44a28920324162d64a198b0911e229bcb70961f1e6648348518d07019a0c4c7488e9719ae07ec47c88f5192e316492088f11a0e0c4c74888f911e6234c74b8d0703f6166c8ab8f3b00fe41bcb5a524197063cec03f96b52ece23cc5a08e2b05ee41bcac88f2d19ce63d4698905b11ee445cc76921318da400460f8c2b18825c5c63c92411d263a9468381fb11e2089c41686a3076e50bc83b935528a65634b6484710b6a492a9aad157102e4a3ca3b91371d82076caa04ed39906540c7695241aa064864a019227191e555ca5d8cef19fe47f4795943121be33ec6758cdb2a16322c63a8c6124825052c9cc2a10505571635196df24d15e6e37a86f71fae5e6a951c7c91c7b1c9c395849caf3723bc8778e91076a51e44794fd78dea1b8cad586f1135a1bdc74688f1253a341c0fd88f905163cec1418fd711e616b476788d311f23a6caa081d11fda01fc0408d0703f60a2c44284d30c4a455c83795611dda5e6c68381fb311223dabcdc8ef2f36556c207875b1f113f5e37188f90de2341cad58f3b1d3655040e88e8d11e201fc04081fb0dee26b437a8fd71022205c8778e3d1c7223bc1898e2b11e61f244428eed25453f5e37188f90de2341cad581fb05160a0c7f68f8311ea3a349fa86f5135a3f5c6ef929d11e6582c44284d323be571409e9157118223243ff927b0f663914c9c862f12e61f543df9355081e3edc8cc53559d2a492c96659398f6649ecc75924b30e1571647984d3110a23e468388f1034e038c0fd93f50316563485892ab105a492cae252a3aac2455abcdc8ef105e6494c9695049faf23e4683843b1e753a367468e9b268a1bc468381fb0dc623e414589ad2b563cec14180832a823fb447b8fd7203a583c423872b2df25e6a746c6f50dee515c748560f9be237b4423960e9b3b04f48ab4ee9a0ee3a54207849cab3f567c9fc5081879a112c840529da53a23c437195ab0de226b447c8d0703f63cec040807f28ae3e6474d8e8f1dd23bb480e91d511ed4a7637186f12b5623e4683830b03f63cec040807f01c644bc94e83009c6b10d4af884812d915ad668396b51ee14d163788d0703f61b8c47c828b2b565bf2b4cc59b110a455a7cac8ef0c520f048b24e2b81c6567c9d84f838dee1bd47c18e2b0b2623ca715c6f51c563e54393872b00fa537cb4c86f70dea515caa788f2ad335a6487693451cd55a66a6f8d071c565a6437a95ab0dee1b8c7ca89ad0e4e1cac040807f11ee080c7b7871d1c6a367444288f29b3b23e4683808100fa01fc04188f704063674469880b102a20b44798329040601f404180d71d1a569c24d849d28ee629ca9a8e91076e5b7c951959f299256fcc9c52a38652622487980f703164a8ca058e611d293a368808f5b1d8651dca9a928f1d213e0e47894572a9e23ca7b7d12f1edd569e25190770942399493f4d9d9a0e0ca406b882d22ae41bcc4490f3258a367447995a728c6455c4168eed1a0e0514874813d2ac219dc9c98f8309a63994748968720ee0edc94788252dbe1b1c24d94771d1a629c47a940b23764d5474a55a7831603dc8808f5b1d8651dca9a8e912d0e4a3a71acf950dea56ac37b86e311f238ac4d687270e565a64a6f88f7105a38d444288f29c6b341c40b820300fa020c03f808122ae41bc47992c51c6a3a6c7488dff0cfe569a71ac07d010601fc0408eed1a0e5504ab0867727263e0c71a8e651d2241dc6ff849ca9bf23cc44293b69edf4b1447b4f95ad3238ac39587270de21b8c47c86f7135a56ac37a8d071f2a3dbcac694df01ae3ceca5e8ed711e2341c4798eed110a4edc88e95dd1a0e201440c993f1dae23c468388172182583444294631022201440c8e9b1c7250448dd8e6b0c9a060cc3f8147248a3f1c6fc983d0d8964fe74890a31bfe0edca3d8e6120ed52f67b7969911e6064c68395ab0dc623e43788f3b2b1a3e5437b86f5105a22149db88f704063f1cbaf98e39d225a1c85183b7274241dc2384f859f0a03d4c71511da23a23caa6fc6f50dee3dbcac68f952b713dbe37b86f51ede3b3c4698f950c8658ac4794d9dab7a56e423584671fb641da7b7cd072d32035c7ca8e2b0e561bdc37a8187202a43b47b78d9d1c561cac68396991f2a035c80a818721da3dbc4d693570e4e1bd40d793449b3b23c427594571d21577647b82032bb94d1633f84ef20ee4d129d2c0331eb5431e47881af218d5a6637a86f711de43bc1e0947911e53f26683945711e223bc877843b251e51dc03e8eed11ee080c7e4969904d60ca40718ecd00e64e9433f947720ee3a5424d96c91d4243b476d96371eb636d46ce94df1b8e461aa3cc8ef0c6251e29a2d0a30935398672f8e610d8d577619495dc9dd3536c03f80812a8244bc92b586991de64f626794249c5738ac7cc993d11e23f6447958258552080cc1255eb84065beac9ecd07327a080c47b593d8dee38ac37a993d2a9e23cac9ec6e311f256ac3788d0727ea38ac7cc8e9b0dee1bd47d3993d135a57ac041807d2b3e5504c3488f91a0e567c74d95412bce0c947b8883d0832038c7d3826b1dd23a8c2708e6b268a23bc86e84cd297a) (q (ReplayFast.packedGroup 6 0x211c80153ffa7fe522293ad27511e14f3610193ccb1cb035cc72567d8b2659f2c44c1f3311160be14d982ea5cb1b9497257e9afd223e2845d08b11f15956b2a88f8af6f5edc47c58538b1a614a80bd01726fd3c163218f049c771b8471d549d8dc65272ae7cd832b9d452e161814128c13fee47e8ffb2381455e47e9157135a452aa76d4ed11e9401e80388fca3ab07bc8ea5327840a4c9aa31c88128c5415e3269056a42f0b0490b55d98dca5762a61c6e5298559c66c19670a3b31e3c8ec4ed39da63202c89d9132189608e09e9722aaf355e447e55a783f63ee281ccde11bce23f445390389b2336446c6947c9b2736546c9947cb1eb144c85555c591e20324a0f529da1da190c8675837894a60da94bc843252d62ee4198513103d3f6e95492c89f4b503c83d8861229142e644292a69ea73d4c85c4fdd91e65a04c8e91509f8f503c7a9886523814f569ea8e94a6eb23ec4599374af0f3a8c8a1565190fe59426e1d15f1dce370c6d89540ae7f5cfcbc3518fa4d21ec27e4d3cb1d2936e68808d991b713f2e4178fcab14f41ec9c984d311e53e0e83b8e3c9d531d343ca8ea8a483490437a86f71dae23cca2b90791f31565647993c909a65652746c8d328bd490692088f3135a23dc3788e8d2b561b8c47c8f8311ea1bdc37a8ecf314e3f247cc8e9b0b36234c683820311e220b4442953509a6455c71a8ec328ee23c406683290f661eb493d8e450cee463c101828f220a5b0410d82c52325463e21b862520ee069cb64910107fe049c74a83bd30e21ad48c74e3585624b127e4d4772be1629e92088f30b36341c4788e8d019a1bdc37a8ecf11a623dc19486f104061b8c47c95ab2c56629c9fa8fc91a0e3b3c469859b0c4a58ac21b82031d2e1a8c1db95f11c6a5b7c24083ff08e23f1c03f8e85110a4b227e4d1df1f313a1689792c49fab41dcc8b4fd391de20cc1e08fd29d1b3a3447788330dee1bd49208ecf11a623c468388f706521bc41018f8311ea1b8c47c89ad2b56038c0d393f5086e18a41e08fd320fa3f5474288ef106661a44794e859d225a1cc7195f11d0a3b343c1878d2d2e51dc76180b51fda3d6c2c38581104a21149108fc90e56103c7ee87ca9f933f243e58e811f113f7681d8e949fab0f04314843710661bdc37a8ecf11a626b4ad58fd51f8e3fb47ee8fa530e23f14c7190770b5a3f6c30e847f2331490637b92410dea62ec47790ef1d220edca3c88f2b1771bd437b92411d223a5c68395ab0de21b8c47c88f704064fd4af590a31d1a5a1c62c8c0b17063e0cc5d91ff244a43145a894512f1e51a4901920b241e2d64a198a6f161223c454196e12c3e5d9c6098c2d24224004b17971711ea069c0718329192e26b49b588f3253a335c41688852b8a136426d8af52fca392c6308c7b243e500cc7a8811102e37fcad38885237a128425192a6ab4f455cad381a701c6080cb06813d00fe608c0c555a7a202507c76195a6b1eb50cc5c188f126d62c24bf281a71a0e0ca407198f530ae4a7466b8b4111e63a5c101928f2dbe307ca3b96372ec6450c91895fb1eb644dc7618c8f2466339ca9896d92aae48dc9649227297e3624a5d8c8b1d4247cc677950b24a248ec0ed8dc723f6558469855c59a0e56ac37886e311f223dc10193f511e2038c7c188f511e64a744429463105a1bd437b92411d220edc74b90a32d0e069c19489ad2b8a341c40288f101c61bc47c188f511e623dc94e95970dea1bdc9208e911bfe205c4088e972b561b8c47c820327ea428c0d383291d1a26b444292a31d86440409387b324f63914b2f958d28a636740c5565fa0ee3a441db90a331c611dc35a83ff2cbd4a8e47880e30de223cc44295ab0406069caf589ad2546514cabf807f2b3e3dbcad352a391e2038c0d383290406455cb06813d00fe062c837958d258a43cc9d9927b01ee41dca0f92a2ab8b565c3d9927b251e571433b94771bde3a8425083ff1eb644dc92896c9274e5f1cb6c958d0f061f5c3ea8d89208a514c484906f1192455ac11d06f01ee43ca8dec5b50b665b2294ec20311e24a7415a92c4ab3f23c407183290406507c07b959eab4f22144d687c9285e569c71e52419a0e56ac47b820311e2038c7c188f50dee26b437a8e9b11e6167cc9e929d105a221426995970cee490440888171c72455cc1d954b058a46f2920c6f1192e341c7c188f511ee3a6c37a86f71d1a56ac37188f904064fd44d688f12bd623ccc9e929d19ae31646058b83317647fc91290c516a25144bc7946916b250cc5378b0915065b84b0f9767182658bcb8b92032416483c616921120024dac19480e3034e167c41684d324822bd4bf2982318c231ec90f9403183e48c4acb8677110a1ecca31927b31ea45bc7618e4529724404c2b907728ee00e4092812724665b6491b95591922339caab87b920b61f5c3ea94bb244e33bcc6c958d0c5e4e6c0c58083027a455c46488151fde48843ca9344b1b32d0453795ab21ee325cc7583bd231e1aac35a882508e221a4b2498d91a620a341508c6d209e47bc9008c8d2ea54906c9e88f121de0f043188f650a7e3b0c0939100b27b23bc877883332794a7647881a701c60ca410192c505665b64aa095510072405407a8f5aa68b20b4975888509a649eca178ee8a6cb25cc9b257919c725e427ebc28d050e576a986c28d050e) (ReplayFast.packedGroup 6 0x10149e2913b20c65c043349680a4c70ffcb64527391de4a1c6d9c83b09b65092ad2c8332b49656ecad88f902fe5aec6d988f6b2c3658493958f9a0f60d7c8ab4db39b6623cac6ac30b06520c026d9cdb31d1a23c4312859b31aa234ccad88f9030211440b9808100e65b2476d83f907fe63e474688f1030205fc93992631d1a23c40bf818124e65b0c47d58f99e7a63e4aa090b71d3a075482293252bfa1e3c767918b322e44d4c3883c3076e23bc9488e91258a4944bad881d04d23a543568ef0a4e723bc7bd927323c26292b61d6c32ded36ce74688f10c4a166cc6a88d332b606040bf8451106623bc03996c91db623ec6d9862508a263540bf995b11f201ccb6483f91db602040c08173107a3a34478883324ba23bc2cd88d302f20f0c1db914122ea478405081231e7a63e4aa095fd1d3a0754822918b2b723a447498dab1b4a3fa4b364db388e21e3c85b9961adee498cb61d6c332c142de04088f91e7a63e4aa095fd216d36de6db8db31f2d635641698d4a74b23c409193a4a4c75b0c93158d5b1aa0204c2484a1094e129425188d332b623e40c0817f02f2114447d995f2a823cf40ea93a3208a4c9445399531d1a23caca9c8f1258a4484410958f108a654c479859b0c4a3a1cb1590ff2bfa11fc2428da71b4236a48cc90890f1e3b0c8ed87cb1d024f02ca9c8f124a2654cc6599619d865bfacafd6f7114e3b0cb7f96c3016623c432288472a5d5bfe47a85a7294d6356c24818102fe149c307852f0c2614b447888f311f63f3c7488e9d2a825b0cc6a96f6b09323bc93988f50c521474469995b11f206040bf84511ef63f4c8f090773092166c4795849a88a1874478847f0902121492a95411d3a075411c93a3264a57c447d8f89114e39c48ad87cb1c663e62a40c3f9290165761858dd5060155fe1e09164b2a73e5c92881cf20895fc625087492fe1656e479973932b605fcca981812afe657447d98492a823a74a618073301a3a42c24ce9b30925e9cb7b88f11d86211cb7f90112e9d6576cad80812afe654c0c0817f23f663e48e088fb11e63d3c92f94c31d365bdc4788ec3108e5bfcbf9595b91ea23ec459807311e6189420299532afe23d447d995b20f6538ca61858d030205fca538ec31c665bdcaa08e9d301a3a42cadc8f502fe655c47a858d0c4a02040c0817f2986529c76196f72a823d3c74e95b92291656670291cab2af47ec45591c2b2ab37c46f68df311f622ccba2557f80e655fac52d25511e93da67b498a4aaff23bcabf88f2b2a723f4479949d11f5653ebad9744a5eb13a497a54ff9fda53fcade56e1961223c453794332dc138fe71f994eb2a343b4321934eb29f390c858594d8d3e5b6ac90d22d202d651e70a9946a827307c615921118b2400447b8c0b1826504ca0d8c271902320ca8197170eb66484a88cc612f765e22c55d1fb114e5a0aca5c675329616842cf98aab297652c4429511329a456445388fab29b19d4ca5994d2caa23dc34f97291c6d653603980832571652e37188fa9c6f4ae4318840512fe38daca4c8ef07824ea2ca3d115297e23d474f96a91d254a166ee90472509490e47883cb0ad23d22896c1ab064e44b2b6bc8ef2dae490aca2c6e3290a23e28e2d8ef238a5042ca1d40f027a5992c05d3071e96602c74a519f8806467aa4ad49511ed58ce767861707fa1b9420b9632ab4b1a7cad25941a1da06bc9a054a391fa47ec45991c3027a23d27cbc8f1220224747cb55a58a3a235c40e58fb91f6106445998fa9c3f10643cc8643089e126ab97d36f2e5e51f2741c51d0a263adcb2288f0a96709f47f68edca9bb04f44798b4129b963a6a07859b1ea9572e06a95caa48723bc289937926294e168a18e9f1da562de4798887080a46e26dccdb9015a3a4aa13c8ef09b620bc92290ef317950fe0a296f6a85347ec4558ffa9feb23cc5a096dc9fbf5354c86501f91664cfab6ec8f516ae4454b6e4e03910a455aa7bc20d29ed641e47e90e9300d3eb641d98f6a6e32674364544991e60ffca244f75a27e43ca8c2c2c71e9d60f6b63958f132249d26fcc23b3239491626d882f24f53de647e835f05563de2c9fd07b11064df411d88f8a97b23c44238ef89f6f517480953559b96622447756b583e223daba9c2d91dcd413e4539579132e454a9a2d58d0326391ac6ccec309e252e2bffd50b2ffe32328b7c4191bed4a1628d9284b00f23f4c039084aed31b8cbb453d7a0f64f5a883cec3016a441a7b7c5132ce9567e477928722c955fe21b92b89b3b372c477545384763e6ab2fc1b300760472951c3f92d915076478832528395366a6c86caad7b23f47cc907ea76303349d8573f9e4a5cfaa11d4232d7a23ba8fdc8b511f5371e21b84010f0e12841e0862908f13c7e6f88de91bde3c7aafdc4390f323f82946ce91079a4a32a36d58d0c4a0612c31ce5d30c53b267648b1b244a51b457a8af312862c727f9c8f111de049c2c458738d3a61cac4fd89f11dd447e88f88f8a91b523447d58cbb19623c2c6ed04731b947968f288f2a4cb235c932502991f21e1c8145885b10a23c28ced19d11f147d636f91f4ab73169cadc4f159e2a3fcac7fcf1531fd62c66f598b0a36b46d447752dda5ba23ba6ddc7731b75606e6f9981aa95b1bc4a56574391265d0a746c59b1d1964f66f3993cabe33774af854898562)))) (q (q (ReplayFast.packedGroup 6 0x8ec479991d0c8641dc312962d223a41ccb648dad28ee0fe447894b92d0e5bb4bc04e8182fe370c27888f10bb23fec0af88fd32a64e9c0c0817908a201cc03e823b11e66474839907711ee189488e8e492dda53fc74a944b23b75a5c9e24da18f32621a6d3c8f31f9353a4767984c9c5b387c3cc8e2d1f9143febf1907729fd499642392649d0f1fac3f88e6527821e74aea59538b1a23cacafd1cb1bea4b52c24d07720e637d48e5566d89d263be3ed87caa74f4e9c47a8419116613a4c7788f29fd323c40588da5865e3b9a829c8f109ce414a6d5c52f29a945d647783c122d14d36887934ca703190c9c055fd91fa0dbc7fd53a79bde37ac6e1995b0fb620b49d3995b105a37bc6f590b911e54e9e47e88f32eae49fc47c823b3239463e416918f24bb0fe4b435777839a4112b88d6f911e1366e1db91d2a2e3049c2be88eeafeb3bf42ab855324d259aab31d6631fbf3a448238fdea5cf32041318c829c9351dc76185532971419e3388e94af53155c2a9966a9b87370c479529395065b8494997a8af33190cbf75959894637ac306860732b241cabf8c4012fe136b632288471dfa5322939c3c71d21512ea70977e9bb30db4844c331228d463eb64966f094612848c7593bb276576c483812f1dbd433e7618f969b835a1cc8a5759894e1e5424d56eda8ee563c2ab8ee69b8b206cb80958f1dcd370e6e18dc50c261854b7690552d0151d63da89870f615bb6b768dc51b86184c30a8e01105a2072b76cde12be1370e6e2859b11fa0b1c1629540a5db136c29f4db18d3e20b440e4f838cfe3e0a6cbcb4123c958b6296975e9b8b37143cc94812c5a235c6cb852d0a5e53cca6a964e9b2f235c34f807f010241bc416881c9b8b020403f8dc520de23f444288a72d9537164168dc4ac9b20f495356738e561c9c24d4dc588a205fccad8dc500e659cca2f807f0102380c929964d0c4a5b241fc83ff1b2e207489396872eb654d426987b91de61ec474a86af30e1365e03e818102f211443078ecf24e23a74ac795411b2e36c44bd8ee728ee1262760c8f9020e3b04b20992eac9b12842519757105a5cf425184a12c9a223c964564d89461284934964d0946128493488f90cfe4b2483d8885111223f49e0823b10864bb4842564da0ee13643d987b111124f0442197812cd639043558eaaae7b22b432388452e794bb68fd87d0ace701fc040995b02fe234c46288cd11fa494c4169673100e4bb425084a320be593447c823b1b8619fc3e891fb2b024b226e1d05f2cd641dc26c8e410f661ec444493c10d563aaa976c82d2ce6201c03f808111a623f492988cd118a184430c807d00e61894cad845125da530c89d91cb0f0237ec6e18e570df61c0474895352dda1ef43df902aa5db20b4b39880700fe020446988fd24a6184430c807d00e63714312995b08a223e411d92ed0f1e4aa4a3a847107f20ef4bac90a0a5db0a0c9768fed1b82126caa084151d365a1a976c8f9047601fc040925300fa01cc6e2862502fe05e422882831fda4b1c24d97ef09323ae420a88f51c024bb48679089067e46a4c8b8edb1c0a49a47878dd90cfe512ab26c8932e66593484a4dc391265ccc20287b525c23fbc8398e0524d217e4bf852ed9d8636c4a9a92ecace718646e297812ce6563c42188f711e2234c47e88cd118a184403e80730c4a656c0c0817908a26294b648edb07f2101447c8d97047625ec87b849928ee370c7738f5b04d60a846d895411d3a370493996412351365e03e818102f2114424d849f1fda51dc6e14dc5b2b606040bc845129c237146cb82fd1b5a20f4bc0958f04ee325c03f807300fa55045378e9b1b625e6430888c5119a211c4219066af333c948ff922524062a0ca198ebb32262d4490582fd29c25e04ac78d0719ae5b94a2f881d11de2bd4bcc88f116123b9c8808d990a5e4dac5a6811f2212478c7698e491e6648349738f451f32316447e8d3324a623dc60f81f10426302c6199469242a30ac8008c412e2e486ca0197f52aae323c6368c78a5cf5384c868ecf082a4b9aae6d5351f8657326d6cdc529c2656c0c0817908a205cc17e8277192e01cc03e95411b6236b430c8611118a2334bbf97b32b1e210c8334dad9b6236b474d82fd22e20b0c7015171a9c25b948b888ef28be23c408f91411b365c4462c977729c214bc416881caeef29bc79291ff244a480c54194331d76644c5a8920b29c25b94bd48b4d22122c2457a88ef11e24dacbbb8e491e6648347698d070c4a335c416977f252e0f0c10788f7183e2074ac788451816183c773946928ee084c6158c332422310480097172436500c92e841507f2125424f8f93274e1e5425084a30f1a57f292ece91321a1bd469997f52aae323c6368c78a0cf3b9ca3b906712f6127cc52c4a13149419e24c9067314b128c9e088892591380e70188fcabfb242444492a6ab5b563cad6595bb2b657f447e82b705725502948d911190557f603f88fb32b6020492788d32bfa166c47955fda2ae221447950b7908e5be2b61c4a3077a645a886d6a9221a52facb0c87d11364562b80c527108e206acadd95b02fe114403f807304e623dc9a98e9b2e02656c47b820300fe4d4c0c0817f11a65ac4478996111f55c06b5d970111e623e4c068f4511f53dde3c38f76ae034524b5d907b11e623e4312980d0f0e) (q (ReplayFast.packedGroup 6 0x1cc87f818102f21144a3b8e05091a12441e3847707f23714aa08e9d1d2254d4ae68e492b1e449a6e2ce9b015e3a44a5c8dc51cba3d82be8c62500fa128c6f6807321fe38b447a93a7030205e4228860d0c2616642cb8efd20e623dca3b943b1c0a0f1c2388e910f1e3a74aa080af1f2e52e46e295db053a5f428e1d1c30b3623ca8e1c8d3238658640398451278a23ca8e1ce0311e5586647b8de921fe656cc87845111a6586442f86f70dea23cc31294271d1a3b3c378878f114e57fc0c08179279a43dca9d91c32c823e5c761953530323e628e1d95b0dee1bd4c87885f0c4a128c0398451238601cc2288e05078e645c7cc8e9b09a6472a8e1c625105a0ef4af891c3303d606635196dea38719dcc8b51cba7265502b0cc8a7292e23cacaccded32b258642518ffb23f623ccb9c86252276530c8e587050dfa0ebc812902ab21f23e43c3990f11f21014479590fb21e55366f693a708a201cc03e8dd30c0a128caa69072b21f23e49d38f4b32b6370c0bf990f11f237c48e1907b3032220c37394a32e89470e47c87d91ba1643ec878e94a1ff4e9c6e1817f08a223c4039807d21fe23c4228807d1c5a23d49d38dc302fe564cafe8e8d11e543fe87f960f23f6229c8e188fd1ff656a48e050ff91e2191477e8e9520ee498c47955a9a0f60924ad4590f91f2100433a87872fd2424c3739818a4c7189493159539cde5362ac9c6451dfa23d447c90f92b263d2c81457f78cee5fda716ce2d11f24e9ccad845100e601f4aec86430832654cc8788b321fe41dcade879d3092224c4795849b09240dcb9c88f8a06f5d6474886810cda40dc7a587471c0a472c31091771f05612620c90772b7a1e7432197591bfe0f1cc248e011d2a182c310862b1e3e17d44848843104e20927c1d44f0f6943fecaa88f8b21f190c47c90732b52224c4795953b2a601f40bf8dc31c5a23e437386e3238223f4c8790ff32b66064370864300e657649d3818102f2114476788f71f0623dc71688f90dce370c0bf86e311fa643c03e864332a64e9c0c0817908a243e4a538ec330b2654c71688f91b8605fc87c95b308a205e40c0995b274e01f471688f92bb21b844d38dc302fe1b9cc0c86e311fa643c47b995321f2529c732879d1d861b7cb7497930fe2190c20c975925aa56bc743944f25c55ba647c995b0ce63fb447b817f303201fc0c096e9231a4d4cb4788f29ccb3b0c20c95bd310e466483b8e651cbe38ccbc98e90ab6742747a25859a0e651dc6d283cd30b13e0e7c1960f2b6641dcb394f8391e23e0ca3b94b90dc2190caec96ed2f32618c393848330ea657cb864f838dc241cc7c195312e661f6427787d11d221fec94750ff9d86057ca534da59b4a23c2971c8c50c564b8abc9c3cd2f2658da719ce330f5d38b647b807d00e638b40c0817908a243fc3cc988728ee3a2cc298fe89d17550474e8e8aa1ff43fcca9817f1b8650a43218e2d030205e422895ff1d02533cad1954121ce51dca5094451fd13a06ca9817f1b8650a487f95ff00fe2a0c78d91ff244a480ca198a6f1d76644c5a8920b1d022d5c5b2935b08a24a4cb738f33241a190c71693a7030205e4605946923b6656c4168c0b32a605fc6e194290c863a0420c91b3274e11446f696b70ce2450c9098ff50ce239bc3da87b10b7e23ca7fad4d90d3a307c6158c412e26325c32188f31fea18947828c132e1658cc7678c271a0e31647e797891a6631b4a0051dba0e651dc47992ef28be476c7f49352b0a7614c47950ff88a2190c20c975932a605fc6e194291d0246cc9d3995b0c16234c46288cd11fa08ec4799449229217c42f5933120f6513c87f94e123b637b47d850ff918a233446b817f1b86234c479995328523a043218419236623f411d914920f617ac22897590be2513c87f987f2662182ca248e2d274e06040bc94af28ee536433b8671242e3a54aa08efd1fd13ec63f5927ea3b741dc74a94ff23b543feca98e8102fe370ca1494a71d8638b49d3995b0302534487f95411f6249eaa57d2d521ce41ccad192e908d219c49df4e8bb2a6190c7e488f2b2cb18a4cb24da78ce25362abfd57f11dd38b67168e8102fe370ca14995332b606040bc845100fa190ca539665213a3b0c4788da71bda37c433f98772dda621c96a8e8b108652bcb2886f52be23e626d3d9531d0201f4b3288f102fe370ca1494a71d86190c20c91b3213a01cc71693a7030205e4228907720e623dcade8e492dda369c393868132d238046fa83c730ea3a547148476b2d33a44a7588f2a95f23f411d88f3229241ec9645651aca252ba716ce8102fe370ca149953274e05e422887d900fa190c20c94a72cca46cc3dc88f11c5a01cc47b907720e65d64bf794ff1c921e74a25917728923a5470284710f1e0a0c11d95ff11a623f2716c4190c8638b2740ce8102fe370ca1488d332d214b42978f99292e23cacb4ce8111a63c1447954af91a652bacb3c4190f32398acb2c51d2ddd658e6f88ded25913a066e18e8111fa656c11d88f3323a23cc6f88ded2591369e27888f12dda1f426d0c625289136b674a9307082217a2740ce8102fe370cafe8ffb02be23f4a149953274e06040bc845111ee20b46d69953030205e4228869f0c863684296852f29aa64346d34da18d3e235c4168db12bc62094a5c95ad28ee36826d6d90b00fa) (ReplayFast.packedGroup 6 0x5adcbed595f868e5384acd82791fda598cb868345027a23d41a188fb27a65bec20c88f3281e3a746c2995f11de3ad4b438ddf09de5fac7b5940b32a255f4ac68f63068e09e47f68345027a23d41a188fb27a6106433f8e6322de59fc42f88f91ce239a43e5958b2d093d8e83b8e951d163d8c22d8f109ec73e4c20285bd0b8223e47b19393101a552cc29d3252d5d3a2e9e18e0509395c36479813d11ea051ca07987511e20324a2e88ef32bf3a7435193d8b0eb04f447d940f2f325a1ac31c13d11ea23cc40c975f2d0d5e6647a864909d643d277fcda91dfe46a2b39c6772649566e479813d11ea2214acd88fa9c671e64872568f9d1e00a47b9518dac165a04ba388fd2fb223d2b3dc8b32cf54b8e3ea8eaab253229cc944e8788324662bc9c885300d5ba63358e909ccb40fc47d55b383f60c02c2cc1f301c6635278fc03b1f79595e9a896571d1d4f0e9e184749f0723bc6f08ddd10760ee4acf5177ab1a188c0c45037a3f6229c7fd5849854601f411d8284ab7b210c4148824ac4f37ccb1355a991e200eca5c4f9d91a23e72a0dcc1f283542be4798631215d3b7e477882f1dbd472e12486e322916066c8c903504f964cec998ee6ac330aecafe574b983e23dc90892152e9651a2a0dd59128356456a709914a83730aca0d4dab91ae1e6434f8db12c9e14b46d54f6191f23d846ea586f915661ba7b0c67720c5461e06b9014a08b23c4583913128753f76c70978ea20323c40649100a06720b43359032aa9b1a74c8651af9c9e39148d75413a8ba5912b31c78f26015cfeb9f8f2cb2b34404478561f8a4e211c41252938f0e19d4940987125c23a52bc3d7871da54a469488c809b8b065418e91a0ad830a3cb605211a422307c6154f41a6a6514ab79d54b264a5bcc47d58179166605c6d65695abb25fca8f8cf2523e1446e05a8da4b037189420288933035573611d8fe29cbb19c43ec9474a9bb2e0ca6e9766a9df1b7ca77543b96225e32b6ed4dd1e6560764798b41303a04f4b6e51c391fa08ec842590f83f2464ac9fc13d285536e645386e310f1623e0d181ab120d57b609b856d11dd45be13c8fed1db955de1e09576a7cf378432493e70f3245bab4dc67b0cce5a6abb4c649083250426e6cb6516f541ae3f687f3121156de41995b6b1171a7cc8a560789ca581abb5d73f2ed5516e47e813d2bf9439632490e4a2a7370c47d5161810201fc92955939bba23cc312968107f213648a853a78c721872a25c203289551269db94491d295cbeb10972e9b9f101423c50ffa0ee498aba9c2d72ea53d5676182d90f9559664239658b0ef49a4c3b4da38d3e43827d1c82f1f45444634f9110a53b126424e8eb9253938b69348e950ce25a12880c0ab023e3e5a92ac0af24aa03c48805833b0664022be8d6df2591370e47b817f1b865f4471688f51b4623f47aa90ff02f206046e7817f1b865f4471688f51b4657f49d3845100fa564a6e7c32f11ea36640ef988d1b9e09cc13791609b4738b447a97d11b8605fc4698da30c2614b42978f99114e454a6d1cda31d1a23ca6d1c8f711a64f34be890ff00e601f471688f5016a4e9c6e1818102fe05e42288da528ee368ca2d88f7065e234c75281df311641dc839906b114e18343028dcf1b9a5da48a996c92c7256ac76d95ed2315516ea2d859b11e5368e0bc81811c5a23d487f97d1016a23dc6d2947711a601f49d3817f1b461834a2d8ea520ee62cc75c988f1c0623ca6d1c8f30b3658aaa2dc32f1b32380c4794d9991ea02d46cc945b311e368c6dc5153a2a664fc43c57d191e65f44c8791c3047608fc82751c39c5a23d46e1991d238601cc9d3995b08a250ec74a907724c5413e82788fca87737c496457d1a38601ccc87995b1c5a23d46e184510c2a182c46988fd047623ccc8e88f32592658cb6751c380fa01ccc8790ff1c5a23d49d38dc3030205fc0bc84511bda128c8e188fd1ff608ec1b3836d11e64524312835d2fa2185446b86190c223bf483988f728ee50ec70283c708ee11c41fc878f1cba08ec74e81ff1d220a0cae698a722353976aa080af2dda3e5ca5c95db289643dabe8c07d321e05fc6e191c311e623f411d8e2d11ea3fec1b3836d22920d74be8945f0c4a128c6f6807321fe4e9c0c0817908a223dc72e860f20e651dc702847707f23b3c74e9541015e5bb4a5c92709cbb23dc0bf8dc311e6189487f8e2d11ea060472e954124aa4784b4a88f71cba550474d990f02fe370c8e188f30c4a23f411d91491c5a23d47fd836706da0d74be890ff030249548f08f4107f21144cad8dc500fa517c0bc80af1f2e01cc5378f2523fe4894901943315063aecc898b51241651445ac92932c3e3ccc9068b0918da34cccac905b19ce335c9b595db01e62bd46cb95912cc623dc14e823b192e43dcbf182031a0e504ab4ac8ef105e4c6a72ecdc500fa643c0bf8dc3238623cc47e823b1c5a23d47fd836706da45241ae97d128be656cc8e862508a201cccac8de921fe06040bc8e9d03fe397403e84a308a21054a4083f9093a5a54aa64e5da84e57c40ff8e9d06ba23cc312823b1d2254d426998a71cba3b0c7ee9045123a3e5c76d9251318a3f5c13091869cbb5734ac78329224d5a567f696949b8b643c0bf8dc3238623cc47e823b1c5a23d47fd836706da45241ae97d12c56517c31291fb0946))) (q (ReplayFast.packedGroup 6 0x5e34b8a95f523e1654603e81af030564cec9988f0afb72d0447996612ece44545ac97749ecb41ec4429084ae0b47ec1b787d0a32b1f6c9348f4b080646528dad1b525563a549349704a93719c4a4d560591e200ec0d78db4a0432a0c810537f9f3255e2810d433221539aebc694051e3548b6a70869f0505640e3c9950b8ee21dba796d775280a3cb2adcd58f06522082923c8fb081e491a9a4c83b2691465647c8893232947be76d98e6ab5323c40d795a8b0ab1d1cc079854a4671e64c4a4e6d9cd239b43635167a2ce23bac8fd59328a165263189948a7b323cc2028893255d600e5b0987ca8b3516447c4f1b9e365e34b8a95f530054846b688b112e2a411457a9802aedf3f7447c51319e5e5de457a91312ede2bca7eec67511265a34b875205a40a3f72775cf292b26482ca288eeab0b7616c47957d18d465f42bfac5552fe93aeeb688ebaae2f310cb8b54f1988653c2b89cc432e255646ac89210a83756446165469a8d24842c0ed46918593cce5bc8f32aecf2de4bb356dd96ca2df2764cec916a1480e7649202a44b48945a75593a44a2d42794d2252405508ea118f289e5b508c7964f2fa8462d32792cf251e5d47fe79291fe9e373c6c7974d9791e2377c6f38de3108e427a92ad25511e1447e147911ea61f20ec987569bad363a427e4c58d1f9136666cc88f0a223235c8884f159e2a365aa46c5ed2919657e2cb995eacaf539cb2b4e879fda3a1ac6ac1f331a94a36aef928ca3cb3c548f24ee3908e3b8aa99d53311f13dae7b588fab22b080cc8a4f1f9e3e23c26f2cde52b2556b642395acad335a6447e5967b2ce23eaa7fc2a329fd52de44794b6a87f0ae4a1f54a3914e528aca2c6f132894a166ef9284a18b16a4b0151d7818e475aafccde12bf1594eb2988fc9b8b0a646e2573d919a5cf271dc69d1c7557c66f095f0b27b378cc9e52e58b224b92b13cdeb2c4d39c67c69614aaa31e64a6a876eb0a75a1c843530f89b649a433a88930f6d548634d86ef32195c1e3c388ef1fa60f04b8354eb8dee53aa7eed20b1fb9461e0c991869dd75e3c7754fdd9fba3baab68cf1b23fd4ec615d93b09b9b23d45ab91151b99443670a8d912c424432bf8c5ef2fe150de7cc9436ab7f09f487388faa8d71b8c47d552f8c6a4cc2c2dd85b0309475e05891d6b0bf1e1c1db98e6a3cf479cc2f4e5b91de396c7e995771d2945e637188830cea609ab0bd61711dd5a7e101969e9dc73b8cac788f122f224f4ad6593591e243b476199349ecf23c47b384ed235a3824a97528b861a4a2c1804d9da58a3672844c1b7054e4222c2fd85f28d5471e47988ef0c4613548e38e4d23555dcebad8e90aa8720b4acb570d851a09fab17c78f0ec609fa8a3c373228d54ce4499532abf3379c7cc9498a80f224ca035619ac3223f27b5c4190f32456aa9cc88521723a544ce9538a74f163430f93a6aed35da447a5913877a38342364e5b8782389abb7d36b11e14beeb4392faadc33d14c134efb88a611140c14d879b0e360479e8efaae0f18942029706a4630aec1aa5719ae32307c9185799865a451acafc5212c55618ec31995f0dee23eacafc13d11ea23cc9d79862ab3719dc0ea96e2b0c704f4a0788fb30c6566cb435863acca23c2b3fd6e32d0d566eacd834729c259fc141878f281e0d14c31813d11ea23cc0a2995f2a82545457a9153170601ccb7d8a8311f65e64b70976f1612377c1a180831cb64dac78d91ff14de50cc75d991329ba02049e9841916822d5c75a8f6b09de5facafc940b2c5e552cb86958b13464062b17d4e105061e3c902911524123c6c8ff9225169e2d945bd978f241a56449088c152c5e5c4c6ef8a6f28663aecc898b4b1d3a31b447d8c97183e505486c94f118c631e463a921f1922555c75e95430c7a1934a7082830f1e31b447d91151a0e325cad18c0b28c64f14bb991432b7e5b44403952118b1550e47c86e32a864c3c4039852a0334f1485c570d91f21b8c987567fa81e04f41a3959b29c25bec47d8343068a23d4caf8083028a550403988f31bbe3a7404093d308323fb475a8f6b09de5fac326863d2bf259fc09e88f511e60d141a1834711f64f4cacd94e12df61064bf5940f1d6a552cb8686770cfe1f0483b93071d164064a70958b134651d280cc78711f159feb3f88fb08325384776867f264a41dc98386771d16406492b9550a0331e1c47c567facfe5abc80c88431ce261d69839221278955464d196e2ae1b552c47d841926ee575442f88f909a64e4a72dc8f311de545474e88ef21de23cc31895371d21657e09e88f5068e23ecacd94e111e605140a3940f04f23fb4caf8e8f1d2e396cc318145028e657c7478e9729c25c34aa88039027a2d5c5a0920511e623d488a9209068e566cb7d8a831e3647fc9128b4f16ca2decc3a90c52dba48345849663068a0d0c47d93d3083231b464b940f2d1e4dac9938c0b14de5b8434e9687273e50ccc0e8c1f2e96506c6098c272e264f6457a991f23d65e2491894f1246631e4631921f18ea3244aab8ebd23de1894adc51ef970650cc537936b161223d488a8b5723de3234a858f17320623d420c940f19ba33c49168e6b11ea341ca07958d02de03d47c9902126fe5fac40985bd2c0939ae0c384ef1cd5396e72d88ef09de3d9272dce911f32396c9bb591f91ea30cc61a991f09de) (q (ReplayFast.packedGroup 6 0x14b4bad970d12ae07fc1029259086e58acc5588d33216370c06481a72f4a4c04b3198191bb20d9c9549867031e52aab86c52d047651dc21b813d0c3a642c6e180c9034e62ac469900504f6598cc0c97a505426464c33818f06ce52aa924c8f911f63fcccc7835f047657fca3b96872492255c0ff820524b210dcc55990b1b8603240d393012e1a6064143818f1bb24042924d68711f20d7c11d88fb1fe6663caff9477086e43dc09e990b1b8603240d398ab200a09ecc0c82a1051a063c80856c191fa234c81c8ecf2c55406e74d9352a9573a54a57867f2039404680888fb2e7a189406488f928c6234c746861d252e53d47678ead205a57e4bdc82670cee52aa808d7a506ce52bc2a994570aae4044748598fabfe1894477993d1fa620cc28e9687331e207446988fd203623f41af823b2e120adc15c88f72d8207c421b990b24915b0611d84372d82487c924501b91ea22cc9778e9511ee524eb43823b243e370cb319576a493370c9244ff391f623e47f9940f0b1a166c2cb88f511fa524c7fb877b088a235c7bd94b720364444422884324d66294931549391ae524c6d8501b8d361bbcc8654939bfe524a7f9c77b088a23ecaff88d7277a1a7cc268dff2aa1558e7059562a38f382cbb2568fa8ee1514093903c9ee737ac6f792a6b03304f489a596d96b265b2b5cc4371d9e23ec459858d2bfe18946e196b9048e091412498191bea0f0c7b98e90b0336064caa968f04923a5c1e38f4f2e8a5f0cbd391c6ad1f547474888ef2d1e4272b5cd6b911f540d679794052ef143f6158995cb03307c4c0c568faf4e5a3a8cac66d23295ae60f884050c4a5ae46e18e07260243f49dd90351fda11cca4f847d1bea575433f86812ee75dcc74a56bd91fa234cb5e4f099d4e3fba859d30721653c0eb2095db06ce421290fc1f122a63cc278ace3f25563a5289ac1a71b860632a45c59b11aa522ab8ad97b222a61f2ba5d1fb1ec965be7b287b2b2f75de4cbd53bd8b2e14b4c264e35840638d2886cb61221957fe30695fea32b46543db550999ee33e4a8487f524415a3647c87870cee5a349de50f3840643caa91c23b06be548a899c67703b25362859d0b31d2939ae7a2866923395b46bc494f0b17f23e437198beb12719d4c49598ba0f64a9aaffc6112bfd44de1018d9caf3751d483d979ab2634a84b9450259d6a59b420b9024a4c720b472e862530ce11c493192a3326237d474a94752eb65ba2924d6631cb557fe30795feaba31dec901525b9dc6512a901c69f2aa15fb647e835f2fd957fe21b862511f6370caff88fd11ee480c1018f8d06521554876947701c652e47de8f7b0902190c92d88f52ba2492489b80f501ee5b2493198672aa63dc4afa8edb1e9e41bc964951702ba3d92901c62511f6370caff88fd11ee31b42aa8b092406662cb688b111cd63b2490590ed28ee124c4c094330902190c92d88f516b2647c7bd936b01924924cc29133168229bccb796c9221665ec202920d2e963164800971529c220b440e57158c4a5b242028c5914de23f4a198d07183e23dc5848f8d2e2a44d457a8f15306a50648938c792b1e487c93a8ed32f4647aca0a8c612da636c464b55ffa8c6234c47b88fb0aaa1894453949d11f2191c31d8981090212442468fcf208656d4aff8dc32602598c1479867255244d49e18df51e063a441ea975b1e123a547f9997f0cfe3e243a6901aa4c307dc930597b96b22d84cbd8f32a95b2214a565993815e3b8acc8d83528314436b30910d2fb565f6609997c9ee73a6c7b9598f9c12381483e5975ad363a52cb6d77932d9381e7039974b31b38247029168b317124c5415989a9865fcacc3d75b1d29661605a832f32653dee47784db1ef5660e462952ab303080c742597f8da220a442187df1d5565f6a0d9444b2f72d04bba557f91de136cabf4dcf9c0e38146e7597989b64fcac33ce0730cd65dea749492b2eb381423b597391f207641af9188ad8b381cb6259719bd637bc6f99538a52b454c5c1596f950629bc908996f086e50cc9b58e6b2ef22d2c797910b16862bd494a8b08a42348448e7cb0711e22a0c53794332216473acb7ca6f28663aeac02c23b05166012a0cd80128325c5acb6cb612fb53b2e1df8ecab2d71b7c8054e2986d60d94483596983b20842c5fd8bf11f15946296881ca54718949515173824600cc8b954af850e0a347eb890706423d6a7d8cdcd168663826e7c6251b9d50061af97089b43368447954939d2253543409492b1ab0ac4c6a5155908a22b48aa516d91ea0d9c8b6563388a209ea8eecd8324b247727face050d8d3c36876864303055cd6b9a911c9db33b6478681a0b2433c5c6779920a4271e6422786432bd1476e6e5932711dd5c7641d88c3111e1de4b8e55c791962114ae3535980ce4d629fbcc811906540c95dd7410eb65eeabc9d07b2f25628e09898a2a2a346e48a892bb2d9158e61929638ae6f1e1cb9b5935a36653b4c9a91baa39f2a0c8e793f6adcf0c4cad94ebf9d7e23da9add4a12e254116792904515e948465839210a88b5c5ca50cc1f184d533e47988f9080a221c1de83b72e5551661db94589ee3080c1948f709d03479cba04e63ab1a188c0c24f63a1da19140c153f7aef24fdc79755f585620c02abfc8ef107655fa833d87f0d8a1b2c1de9066ae2b3e34c334f259e4a) (ReplayFast.packedGroup 6 0x4ffc7df9936b25364a447e5937a7fe64dc7d6524991fa166c924569991fa22a4b4c516f91de136c449931b281e46d2c50d8a11e493f8e60597b121b653c294cd299091e3ad2b66c779296d4c4eaab8d332625540646b862710565402971c843104e4b8aa7dd77b1d2953cea7994fa9feb45c4bbd54099fda5022b97d79d00da5ca26dec8f51166105c9989934a33f17e48cf56b786ce0d52b8cd7892e325adc6de972f23d9382e7058ff49fbb0ff43729442a4bf224c33a92e10ee61b7c96892f1279162f6477862309b64aacc5e4f9b84063e6ac75d5e124f663aa6e7c31722f562f6477851d105e136c92298bcb09b0fe485058e9886e63a4b6588fb293a6134a07858d0b2e166447a87871c765fcc6e78ecf1d2e497c33a88931fba5a14b0c87bb2141497e3c3836f080a0aacb5d968324be43e47a38fd31e99613647d95ff309a63a4b668fdcb09b23d494c88b325de23dcc7487871b9e3a5433f96cb2eae0aac7a588f51b8661342028fe325965afc373907b22de4c0c8e5584db1d257fc9de88d7309a16648fa584db1d257fc9de984d1bfe6622c74c8fb086e63a4aff88f50b1a22cc977929911f208ec3128dc330ce1634aff93bd11ae61343bd8dff2405619e47b97292cc63f8cc338e95105a39727f1c35f2d960aac31288f50b1a57fc6e188b325de4a6411d9477065e5ca4b3193a330ce3a547f1862511ea1634aff88b311a65bfca75861d09de61cc6ff8ecf1f324f927f1cfe3320e452416f80e1040a05dca7f8ee71f5e61cac74c43711f208ecb65836f2d9a166c7f1940f300e41ecc7482c305823ff42cc85972bfe6024b43977f11ee2114c9890feb01308ecb6596cd0b36503c7fe98090b32165c05a947711ae55ecb72970111de069cc9956cd886e5b2c11d8625027a370cb6681a72d9602d41b795ff28ee4ef4cb2984d11de37fc2a580e532665354ba99809206e4f5c1aa56cdaa465e4c41696cd260223daa91c2ab2a454a0647e88a72c615b2e21b96caab4b497cb4156cb91ee5b2c202878711f6373caff95a511ea163494c8f4b11664bbc74a866f250223f4aec99832e7a38ecbab909d2ea21064b5c9687331249b4c3f9678a503221c3718718ab4b23dcad2928111f65b2c6e588ef293a49ac47e55a5ad9623dc47d949d11fa569493592818c4a5b2c47d949d11fa04f43c38dcf301a44eccc49281090611f4bad97571d2a3d2c33f919b2baa1b9cc5555a5ad9623ec3c38dcf11de4ae4ad288ef106664f47e996cb293a23f43c384053216371ccc497072596380473386e729695a2647e8f993251378ea3b8ec30aa645faae7d1e12b9d558e81797daa38f471c4ce9562af831decb3150079db65ee2cc9d99326a55b2eb6588fb200e23dcb65859911f623e4aff97c111f223ec6f196caaf8323d4459841725de49b4a088ec32f8253a447b843d07f2189415196891c0e4c1c33f8f7b30ee06bc77157c191f623d445995ff082e504476194e91f5e10f42cc8e990c4a3dec06497c1321650fc9519353090653fcbf7880d100e1872803c8fd110a229c37b90069bc723dc6f196770fb6166447b8de32f5210f4a4097c0acef10f41fc85990c4a3dec416926b1cba4a8c70396769bc7378c6ee85992d7a08ec3128dc307f23a64a408fcf3216598cbf68f93040a58d27a9d6351f255c363c19330acef59dc78756cd8f1e0a3cc3396cca53323d44599298ad9723ecb6588f72e1a080c19488f9086e3d4c2c688f5281e08ecb858ff311f657fca3b8f7b105a033472e973d30960b14163993121fe498c83d85b7111e22247b284a7094a41dc250847d1dea62948fd836d06ce60ac75190b731e2210c33b8fd70fa264bcc4856cb91fa166c44288a72d95612eb9e8f7b019a08ec10190f7065210dc2c688f50b36503caff94771f4a4524c2590ff2c824c44882903d32325fd2b86c82d1ea6165cb43970ca4c71894b6485b921ff20b472e8f7320ee189487f9263237a5b24953878d0f0657842d88e091e113d4e47c823b2e1623dc7f988fb1ea640e421b8203058a0b1cb789931105a5f0472e90b721fe5fd281cd039086e5f064168e5d047657fc31294771b86642c980966330ce5f047bd8625019220b411d813d034e6064b66818f1eca0db41b394aeaf8323d445997c0a073152c2ab8fc321413d4e11d95ff086e20b472e86251b86642cb3198672d9a64747a997c1a5de5f02b66ce5d2d9a0ffc953570b91f65c2c81c82b1105a5b042cb96872e195b0647c8ff3207223dc15882cf059623ecaff96c111ea61cc459977f29fe4a6497781f1116658b44168f7b0476370c0649663238e3a54934867f29264e847aa83c32dda05c48a0570b91fa166c44288a72d955c3630a8613103940e647d88f920725c3447c88f71fe623ecb85843711f20d7c11d8ff311f657fc31296c1105a23d46e1921f3216528cb16966330ce4a6497796871d2a53fc9d093031bea5aec7cc88d3292d5c3647e924991a6380a81cd40f0b365aeab85d5ff0c4a5c2acc7cdf121fd5c2e21b970b1b86663c47e88d320723b3c30e598f840610dc71a921f32163e34c338e5aa9ff08ec47d88f51166189421b921f3216370cb31900530ce3fb4a7f973d2f86106433f926d23324f6c2f88e690d964efc41893c0ad8323ecaff96c111f223ec7f9998f2bfe1894a3b823b2492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a649faccff27ea3caa7b4d22b2bb1627e477989f09aa3da4b0b5501a45e5402aefccff1f6a4fd686b93e6abaf50c479553a799fe626e66d8d9aa4533ed467f9228af1b486499794d3a806555c91396b32bb348bc67f95019e5648a686b94309fff322c7ff523da47a33f278bcf17245163a678b8cf0a97752ec9144d9ba97633c2c6bcc7b1921487663c921ca41331e46484f299e524822905cf29241548be698922ea3fb34c48fe54319a6250c2b4ccd33245d467e69991fca7cf34cca1850e39db6438abcdc78f0ec209fab98d73111ed53d6a7a88f0ad3f5a7c47c575d8a3e5d7293ad8ed24e9425684a979aaba310e4ae8517fa07a45fabe4cd812f9161563a19854a99f25b4a67537fa6fe23f2ae6d5cd11f93f767ee88f89bb306d46ec54ad8b2652b2cbcc63132f1446e88d88f0b30b66144785737ae6e23e2cafc64532bd37766ee8ddf27cd478e79791e2a4c308e493058a3862a628aa11cf2f284550fe068943eb323664447b4f2f9e4a3cbaadbd5b711dd4e1ea419387233d4a6647a88b325315a2647d968924925a64c6b8d9b31d21ddc222950111f61b7c46b84050c4a1634b1695d929a65e34c4d93a729e21e5c3c895d6b1d349ac47a4d9b91f65a64924926b31ae23ec47a962d2bb2366cc6b88f500e623dc0f898e89b3720b4b438d9b2d29635eb4c88fb2492635c9fa978d24d623d29fad8d729c223ec92488f904764fd2bc6d62d29d255eac6bd69911f6492447c926b31ad3aee75d978cab7f211c2938820a967086492b58e9852258b447d92490c8623ecc7494b32b7e1a04aef58d780e623ecb44924931d223d420c864311ee08ec14796992e52635c2279449312a5462a78c82710865e02a8cc069249208ec14788f52c5a1634b94951911ae512c94b958f108a53c4a9096cd0a5e52c476794d51b7a1e44a854fa3a5c24f22cb4c31b32d157966c79788ad335a24477851d29e25a64b4488f711de1474af2882f09b623ec7d188cd22cd3e8e40e8fa31bf6501c477882f2492147431184db263645bca4e88932e5e46d42cb96811e8a4652a03d095280e1ee4ac2974eae5f5cbcb94516791de20bc924851d0c46136c98d916f293a224c8b398b91c763e0c33a930f26925a043a484031cfa1f5c2e88e5321764bc4a9994852e5f01c4b97569991f6492447c990b11ed372ebd88c60ad1323ec92488fb2d12372cb4c88f70cea224c41687ad09a6476ca6182c5058e3d3c950944d2ea24d52a26d44d208e497aa26d7292cc65a7cb43944cad330ac447e859b2879372e47d92491b9623dc194820311f20a3cb4496991ea223ecc7482c5058e08ecc9892a131ae0a14b19948b053a0a8494280cd264e60bc83792591e064cb47708eb93166420c24a90ed1f2e632c0ae8ea51eca20b47b99076a50b5a6447c828f1b9623dc101823b2c665a2416282c7254223ecc6b993131d20ca47a888ef0c46136cb66952110764a147799681250e039c01c918122464ea48b4959f207a45c437995831ff94a1e477906f250e3a6432388cf253d4a1e47784db0c460b1447c906f24b23a640268ee1250e5e6c75c95050faa1f5c9ff4ffd9ffa3a529ffd3873165372eb4488fb05624922b19c44f2c655a2647d92491ea249ac47796891b9623dab44c8fb249223e44778f512d1250049ff88fb2916221414784db04760d7c8d4904905a24774c9888f6ad1323e414788ef0c46136c7c1883b11f65a2447c88ef0c46136c7c1883b1ea237e43d6866b2d0262f2b44c8fd2d1264a4442948b285e3a6c28b8f6d2b563efcaf0931b24fa1efc81f840f11ee50247c4569991f64924b4c94f71ea206cc0348f5b058a0b1c8c2906f00aa417417e88f7054600ecc6098289eb73d6c33a889300d223ecc958f9b11ee367441687ad1c76134ca6197512bbe5fcc767969f2fa164ae10188f6ad333d6c4778dcb11ed3d6e47d88f924923e6e11d8f9b11ed4696c8891a49ea323ec7a888f72ea23d6cbb7569f8e92100cbdb95330dce598a7a8cf5111ea23ec47c88f704065a7c321969911ea23ec47c88f72d3e190c20c82031ea216347ad992b24261e642279895288252b47e488ef0d4e3864b775699ad965a64a799808ad3f080c147969f28a664aaa20c6230a3a5104039931e9ea323ecbb788d71eb623da9aad1db04064d541628f50b0130a3c11d931f050611448734f5b91f6642c924517fa2fe3d6c76190ed282157de47a88a12bed3ff647783bf25f94a6e47783bf253553ce3cc9448a9a7534ca79579baf361eca7d7cd8d2e8153fe6c79786a893113cc4353bd9c2e45a2b77c58d11fa08ec31294e92dde4ef47e4852f1d3a43a4b4d979328914f960a291d6b00723d45ab911530055696ad288fcb0e72c24be597e516da2dbcb1397410c025822844c36d2111500647e823b280153ae83b96c8b023134cc0859899db6662293ed31b299946d698d91b4b1a34c1cc6856cd918e5b32c17c311305d44367f79474a06b1ae49e258a1a3fe2c44c50910b206a4432b99c8932e6649a493e56ff8ce6424abaec8331d9a5d72901d1fb2d05619e2cc9686a9e3235c6d8598f886e37bccc74f19908e3c62a50d4a129e15b5616196d4a4eb49d4ac79126b3135b242548094b26f363cba04ebfa60e64d2b13cb6f2c4e2db26c7cde91bd658226c6cd8d1b1e3afa7dfc8f9051e) (ReplayFast.packedGroup 6 0x486ca86940319b63c5c6759124abd31e64af45321908e400ac4ec7990dbe6272753c63d1d4d3dbe4178f6eab8f19343cd95c6b1e7502c934543ba8763c92a65cd0721ad4f8eb4493e3034e04f4a6580c92d1263cc9f181a7027a039499088ef10661a7c6fb88cb11f61e6407080dd317201cc7a791c922ee62ac9ab9555327a1a7c47d86df0f3220cc71d97f331320ee49a29368a6435a2407080dd27c604f447b80731e9e4c0404891c89e6b307c79a53e3ad124f8c06488f7264223ecc798e3b2d124f8c0c980c9261223d445984190f321b7cb11945d25e94c869909327048a60fa990d68927c6064c064930911f623d4459841931e623dc99080732f2e4c9cb31957d281e4acc7f68edd0cfe5f0c991930b0cea5bd2a2ed0ed269d4f8e47d98f327c623bc47a951504920914123945d00e662e44598419238a23ec47788f52a2a09241228419281e43a474b952d2fe547168e28e631d864ebc47788331c765fcc8778e9707724594ae78f4ea7c723bc47a9515106623ecc798e3b317223dc9f180e331aa642c3cc86df2a1e1dccbc5869f27ba3b74bf990ef31ba3bb403995dd1bea5d74a1293452af9642eb4493e301c623dcc7988ef31726354158883311f623d44598419321657ac0398203256a09ecb319667220a51fc7f682a12c8e59f475a93cf31a6051c0a298f31dba3bb407188f711de62e4c6a9515106623ec71d88b30832563404695532ac219dc87897f31e8a55541fe933d20c6205440788191122415cc4f58d3a996472c8a498d3102a5d529e7c8fb11ea3b7433f80e32a2a20cc4598419030e55f4add94112f864c2c9e785eb0f8a1efc1df92f91d564bec40a95551d5e455487d53e391de23d4a8a883311f663cc71d88b308324f8c87587990dbe5e2c34f8f5f21de207403998991186232c8cb989f20123ad2875c8f72d1201cc98090eb11ee01cc98098f3260649ac0479552a1d702448e45009a81e398a9f1c8ef11ea545441988fb31e638ec45984192d1203949f186df2f161a7c80497f331ba62647a580731bea3ad49a2940f23914f8eb4480e1128263cc47b8073260249ac0488188a4d723ec47a807326020a44b3188ef2a2a20ccc5c88b30832503c0a390e925664c0c75a924f1fda3b74992867721e23d1488f58f3b1e649acb4498f301925e5c9f188f72d1223e4c85882d31e64c2447d80c9032623d420c88b331f6588ca0790eb21da4d3a86fccff21bd43ae47d88f508321e6487553e391f208ecc79926b2d1263cc06493e32f2d588e47a845327ba52ceabe8da989de50429f1d8f311f65f3c47b88f51166106447c828f2d12051c06488f900e64c0c993983f27c636a492794b29b535a240a388f906be03240399303264e60fc9f1924f03aa5ddc8c9821b1b5249448bf58f3ad1263cc09e9623034e362c47b88f93216532c0728db0b1f723ec37798faa5870d7c96158f380e6362c47b88f932161a7c47788331bee63cc47d88f5083222cca078eb52d12051c0a288ef106623dc47c990b0d3e54546c587992a424fac9ee935911f2362c47d88f7321623bc47a951529ae3a5cae854d791f20d7c6c588fb11ee642c3cc869f11de23d4a8a9521047620cc9f584191166503c75a8147028a493ca6b81d529524ff498c94b121de626489f957d2f86399499293db1de14d6672e935911de20cc72e990b0f321a7ca8a952127ba08ecb8e84db08325634a5886f32b0e438c14799031d2a42547a091690faa1f5c85e5359a6b255f49e597c29bef038c072881ca7fb0fe49fe50eba79623ec47a88b3083249bcbe192690cfe51d4734969c9b17362c47b88f93216269446588c3105a01cc47d95212d12064cc9f88f51166106406493090f3243acabe940f282249b4277987f27ba50949e5875f29aa4c1c6fb86710d99362e0398d8b027a23bc741813d034e23bc8bb957e9b1723e46c58d811b06038494d88f6b1e720bc47a951511f610643cc96892392532c78681af284a1bcc37794d521de37dc99c542591f623d420c879931f64f7497a4d8b91ee23e4c8594d71b12362c94d88ef09b620cc0729424a537642c47788f52a2a23eca9093dd09b620cc45984190f321d9c7a0996725ea3c34abe940f2b1a52c475a95871d2a4a6ccc6947aa5eb23ec47a88b325ea5042a6bc8ef09b623eca90883311ea22ccb4490e9239252c474c86f30b225174a6b94caa17b18f43268908a6af23bc419989f11863aba904cc812a0648228cfd0df233d634e87688fb11ea1064aea936331a64d5c98590bcacb744fc96254d7835e43b447788fb11ea10643cc94d6aec75d8cbc3965aa6db5394477516b9f6646eaa6bd8d329ae45ac28c93dca47b437c67d923d26da63ca722ce452375467e8cf9510a2d34f3c9919168b1a7634cadd5449ad66416ca2453fd8de64ff2c4cd3dd313136f6443960b1b714fd6b4c950d27e94ef640887c8a963548487794b09c2338449de54b190764ce4baf83b91fbd64dec9b9234ad9b302cbd88c6118ea635caab8ebd244e5a6479593e721ae33fcbd0950d31fa320ca8192bb2469546691a8ffea893489cb0b53f5af424fd2914d22f245150eea02943aaa234f9c7954f1b9e36501475d5209b2fa304c90e8c272806489cb4c8f2b27ce435c67f96b32aae4cbc9048c8318ea1d6ca885313a4324cbca019312ac2f)) (q (ReplayFast.packedGroup 6 0x512cad69352a3cb2a0c8f28c1332fa577c8a981a72202184c30798192f824b540ca93c52efe08ec6d5915326020a1cbe094b7034e5cf421b882d2b7e439c6ec98db200a4384a7882052b1e62949e095a51d5a057cc62577f96b25dfcc1e8ed32f465b4c8f58dcaaeff10dcbbf927131b60fe470d92bea243207482a91211e0a5384b408b5922a6069c88080c930325bec80297c12c5651145b09275032a063c63690211fda0a849e294b72bfe5c5476997a328d25e148008c1332fa4864613932f2aae3af4c6b843706de02d47bc98a52539635eb69944918c2335cbc498d72f4956b605795acb15b06cc29686252d923b6c1fc8ecf24e23a74ad680af227a460cc5658fd86de0cbc11d81a722a657148e1914731fa4c026d0c8f311ea3c1447988f50b1a368441688f9047649b4297852d11ea23e411d88f332ee23d4459858d294e06bcb7d8ec324b549b621b864308325d648a997c1278a52dc459973d24da49a4be193311cba19fc42198f9300e1f42c7ec2872c81614e416945f32be1664c295643af8211bac56d3532d920fe47488e9d1d1e62b4b21878f07864f0ac6bc36729f14ac629786a310395ffe91b97fe9b4f41a46d392b09fe33fc4c6b55df98da487290dd21b2a1a500caef5937b1b64c048738fd71bc55d8ebb1993731f94d7e63a98d72aae416c673921d2806489c605935f2eaa4fdc91a533daa1a4cf48cf5623992e588abaad05b19ce5acc67f921b2a1a500c78b9754ae6f23e4a359736a3ef318463a98d71e0e3af491a8fff23ed4beebc79691241251a4a0b501ba41264049895209981665f49049312a063560433f9704a76b622c42384f10eca4ed4a6455e9883210ec416877b0d3e09dc13887992bd24b649638fa91d2a563ca3b867120621b4c3654ded9bd637b49e590731fda382c1e396970cd6406c74851c79bd637b48e390729d57080c87b92f9a0da43ca908d433150629bc5a58f1b24215d569a5933d99b64dca963c799258d5c46ac783292e2143c68a186d92521634e91b93f4a79f23dcb3ed1532f81441616282c705fa55047c652b5858a0b1caa0964eabd74874b6653f5aaae486c75e922727e94dce673905b26e53e7ea898f9ea6bf31d4c6b983126bd431626890c4abbb0c24aee5425a0663a42814d02911f15c961e19724a88b29bc54190211e596076c0e9444af07555cbc49782a18b1464862586fb0de23d2b84c2b12e11475604095411e9e4752b4ad54104de4752a83c8f51c76541cb4a575dad0e207a6fad2172a81593e1019004a69f23449a75391819207c401c8081272153fe74e90a29b1b3634a7f5507aa0e4272869c7990d3e434c377964ea1a71e6434f964f0de65032af2c8ef0c5210dcc388e5aa69b4d34af290d2a8fb302c60f88f71902320ca8182650eb651f2aeec28d23413dde34e8f76a6bf5acc67f98fd26bd63760159172a5af23d445983b7077a5a5427792d6a5cf320464192e71da6099c6da833129e94f761589858af1750848bd590ba44a482ac90c22d3241573e6058c132af9398e72a9376aa5b080cb7a51c58cee3b6c385918aadeb01f41519004af2b3054a0d935b269a5e54bd8530b881e3f829a6d4a126994c8e252903aa69b4874a699451269a4cbaabed57d2f614ace7779236aafb50cc8f35797a46e3c1ac1fd4572fe54c9ec4e90769ecf4d9c7b38f452e895176b4398baa7c738ec9f1580580fa60127d3d7d72cca515c7d3573f94de5cfa777ca6f1ddd648601599689ddf2a0c777502194de40828fbd1f732413a06a3b909ea8fb51f4bdd8e80a82f61949ad9117282d588ea0195572893339ca24573f950650ccb9f5125b0024c4abc1d7832249549e74a8ee9081e10eca938fa8a613336c91f905b19f540a67a59028a4534cbcaab8ebd246a48ec63a950d24513bbea198eeea4533374c74905b2451576666e98e920b63c5caec5345aaae5406a869250add75434bd0905b1ed14fb68a193ed2dd5494666d98e924a24d5ca805899a0ee5f529abd05b19fd48a678b9228a19f20bc2898820a4a3416ca5d517789425b22bcec07f01025e72b96c1fb1e61434e90e8c5928a2534c630932f2f123634bc3507f91a641fa9a7cc9729a5405e9159016a8a331b490e8c7531ae534a822d1ff2089453647e88ab229958c647e88ab2c613b267649450a7c73b5c894514d8dc64532b44d68927c6069c9a790d2a7c723dc9f188fd11ea23ec0398885328a5cb28a3c2a1228d3726a72866d284d434e86993e311fa2214b4480731b9223dc47d88a7328a45628e6d305239956de47786312b6d3d66318911c9d6322947585947aaae4cbc6408c832a0609943aa947d328d4a0637b86f52d0e5032abcc1392c895baea8697a11ed151ce47e86f111a2413a869d0d301ca038c9f188fd11a223bc419869f10395516aa288fca1a7434c34e93e311fa1a8cb0588fb28e6221c37188a722b151cea70807301c20374a3988f8a1a723dc47d93e311fa434c371888711de20cc07280e3103e01cc070894101ba5bacabc8e3b108a210c94088c12c16503c7ac83b922ee510c2da9164a1a701cc07080dd11f23cf4147930111ed627ebd08ebd1ed13d6647787430e8e3d64c4f5947b28e434aaefd4bb19b65a64c7495deac2f5acc6839616ac7f3a84b1f940b24a2433a6fbd0ed31294496b598cff21ae) (q (ReplayFast.packedGroup 6 0x43bc477859328c620b48eb957f32c63e64b43942f252e41dc6ff90e128f656bc3e388450f2a57dc4844e399dae23c407288f311ea164c41697c128da3c34a6f90f51c72638aabfce9b2dc6550433b9216a3af4e8c8eb9540add35ba4abf88f32dd236cc76298532fb250cc5418b831a0e316447c8c0b14de47fc9b580c9034e3c6cb228b412b26638403f80812f3a48145a5978f21a6335ca34900120b636c48949275192e2c24cac90211da6558ccbe9312aaff44a44784ec5add23b14c2988f904762e0c6058b5714de47fc47988f5222a3ca479196e91b66341c62c957f26d6032454194331e36564c7d8978f28d24004c8a88f32dd236cc19788f511e6614cb748419019248b478688b3224e1f1ca08591599ce416cbe78db1183e2c2464b90212ef2604ccbe99152f3a51b4c9b591599ae31b480d4ec5a25223c26d9cdb311dd48b606488f911e623d411d980706be55fc1ac9793083220b421d975f103a3dcc72e968720ee0fe491696c8aaff06bcca8807d01924e6cabf56e9b0a623e447996e911e2463cb7488f12f9e23ca8c7c51311de148c4c8852b105a08ecbec918f2fb257f416082c31d8a6454aa0869d31b65a1c7c68fe5030a428c7f68e9907f21054c738fa92e4a434a8c7d0e1216e1a74b4390a307f210548c78e5d3156583a8c7d0772d923f84ac6862f0c6a1e743ca818b1fde43b4b35854720e55ba6c2996e9034e039441688f911e608ec0c5960d2b1a10ecbce918f18b2614c5c18c0b14de47fc0729951150650cc78d959324163c8cb74960d087623e403f808121a623ccbce882d1cba634c584902122624424bc79469200208ec0d3818b2b1a368c64b8cd71a0e4dac88095e918b2614c5c18c0b14de47fc0729951150650cc78d959324163c8cb7481a716826384bc7946920022d2c0c5936b11f2583403f808121a6416c673979d19ae10ecac68d0711e62c2488090212ac665f471e869f192e307c636901a9c7b22cc4168e5d20b6335c68390e1252e563cc1e88451da64c4c64b877b0f326424954876f25923a54444888f2ef659b49e0968f1c7957a65a08b5932da5114609997d2bd1463e477993d09b65b548c791750f1e1e343c190e1252e2114c5296c91db60ffc84a87d7209649a26d1c43b105a1dec34f826d3212368c9549297259249a442289871112223c8039094abd3577c82d8c591816500ca2495571fe2318472596ad2c4e4e1498958d38a96152485b9072a627339c6369312a1a7494cafe56e9b0a62e0c6058b5714de47fc47988f5222a3ca479180e51a0e316447c9433047665445418f1b2b263ec4bc7946920025f3c58490212dd244c4c098c1332fa577c86988f918b2614c5c18c0b16ae29bc8ff88f311ea44547948f2328660394ca88a831e36564c7d8978f28d24004be78b09204244c4c09997d2bbe304cb7488b3047610644168d0726d6634c47a88b315062d5c5c18c5911f229bcac6853128da062c57a979d21da47b466b94112f6213a463095e91fe2588ac69d93708765e7466b8e5d31a64084541943311ea44545ab8b8314de5ab45a08f2cb1a75ec46308ff124465124aab8c970ef61a7cc8495c725524a5c9648e951112223cc698eb4a1a723bc57990d3192e5b54be0979d19ae500c60f9449184e555cb8c8c611fe15b561e093ad2066486e1fc90eeb1a716e4bdc593798b2302c5c18a6f23fe50cc5418f1b2b263ec4bc788f316124084898981332fa304c47a88b320b6339c5ab91151e523c8ca349001083220b468397c11e1a2d04a08944509de13a4b5697b118c23fc4c9b84390866428c64b96870cd64b049678af522865f2cc695937a0b6339c4168d0718164aa49e28c1f2c12450c74a97410ce248dc9fa8c97218665dab74c8f311f25f3c584823b11ea601cbc9835f2dd231646059853170629bc8ff943301ca65445418f1b2b263ec4bc788f311f22d045a5981332fa304c11d980706b20d7cbc9832f16ae23d488a8f291e4651a48008419105a341ca2296ad2f62318482d88b31ee6397483b922d326e3fc411d980706be335c21d96c907fe38b46368e9f321231d464b955724363204769824f2daa37d2c9bd2df1e1a06c4a0884ef0f861f1ca3a90e11b4619ac8519936add323bcc9e92af0a3e0fe4b74951aa45b23d4459958d28da062c21d90ed03624b5424d94111bc63fb43e38fd7245a43828d8c8f5083220b495493c52eb2523c93f87ed23621fcc72788b127823a9c484585391f623ccc29994d1d1a23c2ca6c8f330a623e4ca688f3290e614aca6c82d20aa6534b6d92b11e0a189447a81a7105a56e49e688851ef6166c6e1823b1f9e3a3406498191d22636c87b819509a6477c15090b11d8645b4c6254878a5e14b42cd8885290d614e479985311f208ec47986252b7e23bcc9e83c10a3a20cc40e869d2d0e51941fc8dc32c85614ec2988f0b3130154cc49182ab7f302c53791ff1682642c912882d2b7e2c24a1d98e1241e2d2c60f92b11b424dac47c823b1a0e31644799433086e36acb9e8c97224236ac64b84372866302c53791ff1682642c912882d2b7e2c24a1d98e1241e2d2c6d0936b11f208ec6838c5911e65b1c28e8af523e240bcb8a94692002479441695bf31fa23e28f2d6cb23ca5b1c6d58437105a4ac447c823b054600ec0d998ad095201f404a96fb00aa) (ReplayFast.packedGroup 6 0x489cb308c1332fa309c99797312aae3184b598c7526ae4cf2c33d95f1d29646e8a496b706ba646acafc3bd079640cc84f573ba78a5ceaa2fd45f32be619cb0f598bb3164dec82188faa6f75ba410188f9047643dc47d96e9243623c49b8998b11f208ec4798fcf26f622148969567105a663c8a997c12031559e994942d00fe02048378f712d6e559c477936d1b655ade1ac96b6a6f723c4194823b11e641841588e3506da0d9c477993d2d0e069c0718f7126f659f4a1694711b7e51dc7cb90a9015e3a4474e983aacfb59f4af2598badd2486c478937111f23fdc11d8f5711e620b472e97830ef66424cc5998f11f65b2c74a95f12eb65742bc1c23b1fee23c49b8978311e623ec11d820321ee23c407193711fee44d4be0993922a65c8a89ac8f101c6069c8968f57105a39749e2998b331e5b2c89a92a71d2a49a4af88195031e3d94c8e975b28ea0d9c33594f51d2200e4c16578391e620b472e88ef2df636cc31884db220a4524c8e8ec71ee6449c8775371887610dc994598ba65250b403f80812b1a55b4954998aa55b0ef497592ad26e1486e479921b2f9e23eab7dc8ef2daa36ca90dd21b11f6410c90d88f311f63f3c47a88ab0b26221443c86f52462316460588f314de47fc4788b092876564c7d888f9047623d4b7482032df64084a198a832262600c90d88fb1f9e164c455888510f21bd48e08b83302665f460992410652038c4169463222a2d5c794920f28d2400487b8c97083231b471a971f19ae4fe4673905b32e2397460f9077184e5e0c6ca811f22fe51dcad8843b214638e4baf55b191ea1064a3d849f1fda1e7487696972b6258fc9e2927ea39b3fb4ada523191de43bc6d953f981c6080c11d82bb27f20c1c1888e2924620d648e68906b2936524477574ba5925d2ca64521badd223e447a921b11f623ccbe796e911f23fdc41688fb11ea08ec47988f10832446457a863109b6471c3bd869f08725304abb96d5275a41dccbc8e4f0f663d942dc91fb1d69471e47988f92dd203347fb91c72e3e5454c9c93ad24ba4b0288cc8f311ea5ba447c8ff7105a23ec20c91190ef61a7c21c99091cba571c45993072fd657441db86c52786128483b92c92ef6223c73f98a4a23323cc47a943318b2302c88a8a6f23fe2d5c79488f1161250ecac98fb1241e4dac8f89779300651a48008b612dd2033447d88f91fee335c101823b192e5bec87b8a8322325e14609997d2bbe500c8e38b832e3e47b4bd88c611fe2555c9d88ce720b65acca5d9357233e4dcc66d97ff16823bba90dcff711e623bc26d8db304765b54882914920f63b1c90d92aeb27308ec10190f70f1e4414c9c914906b24be2960c3c10c6220b496096d5275a1b1485195bd104a0ffc95693c3108a4b2444798a4a3833b3c78253b1b00e0aec9d8835d23820c1c71451c791f208ec47996e904065bec7fb882d0c4a10dc2c68f05331e190c8a988191022593cbe08fed238e5fbcbc993ab27915ba6b7488faa24f0fe4c1c4fa187f23e8282ad68707f24eb2bc1d38530ae4cbcbc158539d2a0ffc7c94f53ad760ae411d979d2f823a641fc92c326a63d4ab74c8f32dd22214416985320aa5ba44798fcf224e3164c298b83181629bc8ff88f32dd23c9c6e088f1161250ecac9920b1e460394ca88a832866408489891092f1e51a48009043192e3f3c0d3818b2b1a23e49be8ce72c1a10ec4429463105a341c9b591011682558c609997d2bbe38b44788b4101ca069c0c581952e3e4dacca88a832c1a020403f8b0911f208ec5c18c592f4e493c926938930764d4c1b694f91d3a5ddc87b8c6d21de241caed8af506423e5cc658c1f23ce057ca818e15282a5d045ac91f69c5b335ccb88e5d270a615c83b96c907fe38b49e28783252e221462c8c0b2a3e1bd460f90ef184e2bd4bc491e7285d4a5e5ac9445252e1a7435186af303d449e477993d250255348775055a0aa36ccb6d91270d46582c7e7968709a6477c894975f0f7223c447a87b7019250ac33886af2c8a563478a843b27894a5e6838c591816438494b8845183e423461396ad2f1250be63097411fe248dcaab97549b83148c7e78dc0a6fb548c11d8885105a0394b0681a7065e01fc040957f0316451c9298fcf20864df46e0835d06b2507c8a588ef26db4db433590eea29708ecaed80ed21ee452c9a94f27b0a623ccb7488851706341c62c8c0b14de47fc47a8b57222a52b4a8f8f29192e1bd437b8f231dae43bc4788b0911de2bd479380e526d647c4ac98fb132a25de4bc79861302651a4609997d20025ec4aef8c611fe2555c75e942f19ce416c9138dff285e614cb7488f9047623cc44288f52a3e1bd437b8ed711e20394ca88e39010201fc927901729c21a8c40696872d5e3a6c77692572a81405e47a84191156164c21d8c5918162e0c53791ff110a547c37a86f71dae43bc79395931f625e3c47788f126d62c2457a91f12ef2604ccbe8b5730c2304cbd88c611fe244547948f2328d24004aef94ad192e555c75e94631a0e438494b958f108a405ca3b9791326a54c4afb85eb30e9405e673843b08324dac5c18c9718b2302cad7929118da31d4a8697a1202e48ec91a8b411ddd37fe66b96b319fe4d2c9b98cdb2ffe2d04777542fb0a65ba447c823b11e6221447a951f0dea1bdc76b88f101ca654471c843b0832)))) (q (q (ReplayFast.packedGroup 6 0x4cbca01955729765a6479593e721ae33fc6cd8cdb2a1a31d46309789184e304caf695629ed75b8447997cf11f557b658d95ed163946c647995652dc203248b097cf11f55b8647998272dc21d9cb8788f711e203248b088f532a2644c21c877b0ed6230cc84882d04765e4c47d8765065e46c4040807f04ee09c492994291ed6659c776915f28ee3dcca9351b191ea23cca368f0d255246c42f693c8a2a30edc9e156e1a09a23c458480c926d6325c6058c1f170629bc8ff943b2b264424bc7969124163c8ca3499512866408447b982711e6644c416956504765e4c5a0902f2fb6505c47d916111ea2d5c88a8419288a5ab4b7086a30d3a204c40397471cba22ccbaf926f2142428c95383f922a24f14ac686af03161eb42dd95baa2c357f48b09012adc3302c6098cd7183e50547f195df280631b447d8cd71a0e302c9688c5918c23fc463a955720b63dcca5d96991e564f9c86b8cff1b36336cbff950d2e82363c8a152d18f0e19d4aba92d12e9a3744a6c83b71cde5b82ab2d76f11f551ae3c3946b2aca4b447a54f11ad9210d47885365a6ca63aa767c8f5082217bca76572b91f21e1cc5f585fab1a23e4202878728d6221cc2f972aa707548c47c84050f0e51ac71b88ef28565634a678f92af5f069c47c84050f0e51ac4438e371e8623bc83b97af28555efe47a859311525efc9c1545fa8ee3ba2c20cd01269549be25088f507fe49bc8768f0d3082062ab81caf524015cde47c84052e6d609ec1388f6b16323e47a58787080a4b2c74a8249308e5afa735c8f90b2e39acb405063a0f65afa7bbc4372f7141364788a6f23fe2c24a1d8b411695486e5a0902eb2270aacb5d976f11f548465378b4b24224cac82256e18cea224c26984d92dc23a52c13d82711e6644c90d949d11f5644e90d88f3304e60343128787322623bc1e0904d11de0f04c9e88331eee3a4287cc36f055657347a3980d0c4a1e1c20290f920c619a4b4098b12e05644ec899827243623cca2f8ecf11f654ac11d98ab11f638ecc0686250f0e1014c58998f329e5d3aa95c787080a5854cc3ce3b301a18943c384053162663ccc3974e9d9f23ec1248ecf0562080c7fb98472d1a4722767d80d11f63d14bad8e3b0dca3b3cb40952b30f6210c42288fb0c4a1e1c20284373162663cb15913b2f723a5423f84850cfe3d72c89d21b11e6609cc06862511f619d44498787080a20b471d991328ea624c3729842b04f486c47998271c6e23bac13d82711f6486c479918f110e51aca2f8787080a410c9f1830d0562035c10195f5257a5c8c8e48f612dd2092cb5b53e39f9e101471d93e31b7a23c421a985f2855609e47d921b231e23cca358fcf25a719d4416967f0f0e224c33a882d25a6609c7d1518fa43623cca2f88fb26765dbc7fb979d25be069c478918f22514cee33a88930f0e10144168e3b1cba1eb499d84d32f8e0ef41db96e125914216bce835f04764b7c0ad9084abab23cc71b88ee9b5323cc71b88eeac033adcca8545f91e6486ca2f88f5110e51acb0051c981ae0c346ea95f4a03f23c447a9825108e407a972c8f51166106406492e5080a4724786985f1b51557e06897aa9b5336a4bf9545f91ea517c90d878711e6101434f92d3087223ec36f976f29d23834a77955f04760d7c7a587230e42601cb36545f91ea486c479945f2baa23ecbb792e51fee383633a88930f0e10144168e0d0f5a4b842698f4b2d0e1c64aba83b71e8957561018675112623d421d88fb2ede08ec7fb900526023fb41299085086610d420c91fb2baa20b4340981ea8bf23cca2f97cf11f5517e47a88f128be23ec21d88f32436224c3c38e3b28ca428cb7d84d30b1e0324c2d545fa8be23eaa32d62d28c9606e3ed9742a8bf302c5ab8a6f23fe23cc47a91151e5223c4584943b2b263ec4907921b257223bc9b58af523e25de4c0194690f0e19d47068d07221e5dbca2f867511261e1c202980d30363d2c38c97391e89517e5c180c930266544609986128363f8c9ad97b128be08ecc03835f04a60954ba69301242e4784b389540a8bf339c82d8c6d1706325c99793f518ea318c5a08eeeb1a313c432498d09c1b0ef470693c2a0db241c836945eadd3035c8968203047643dcb7492b5120e41b413591a0add343dc13d828d2f3f623cbcf8906a437486cb74998b30ce23e483088faa56b080c11d90f7256a5a4a830c8f31d1a652406b97232d4e20b48969457040608ec7e7904321ee3d5c83095dd216e211c72e9693058e0b1488292b52a823fb47b1946d2e765664caf90b8ab33229c1ff840f2b6a3c46b058f1121455a4e06b912d040608ecb5b906d257a241ca2fc28d234306548d055dd85764fecb5b906ca0c3035c896820304764184158947f06ce241c0ca95dc9eaf035cb91912d04764ca403f808120de5adc755586791f623cc47c96e92436662cc33823b1eae3fdc416945f1cba65249b880cd225a5a4c994972300fe0204acc906f06ce23ec75598d32bc5619e416945f28ae3164c8d95d10a46578ac8dcff704763d5c85b88f33292035cb91912d2d4e2e0c4168e5d108e335ca2b8203192e43dcc8d82c7058a441495a954116823fb47b18c6d2e7610ccc338c0b14de47fc82295932416473c884920f2f1e51a48008a8320b6339ca198de907fe450ca5f93ad24322bd460f94032846) (q (ReplayFast.packedGroup 6 0x23c43ff90b71cba5cec4b88ee8ab035b84c1388f311f65dbc73f961930a610e4c8495809cff614c47d88f311ea53a420c9521116623d421c99090ef620b434f8e5d260e5fac74883b727861b1425084a720ee4a9cbbd8e411112223c73f90bd2821614eb70985311e623ecbb7952d11ed4b16c1288f6b0a7609cb70880b102a205c3ff88f311ee080cc298ff705624b14c1288f911e21e1c8e494570cee4b3c47d968d20f6472ca51919d2fd23d9c27391aeb0a723dcb709827102a23ccc298cd72dc223dc1018c1f304e2054a198a83192e035c5c188f3181629bc8ff971f1e36564c9058f2332363d5c11d88fb18da2d0447a8b571b9a43dc9689211222a5e3c9fc8c59302651a4673997d2002416cbe795df1612500ca2292272d5a50546308ff118ea555cb598cff233e4dcc66d97ff1f5e5d8ac8dc8f32ede23eac29c8f130a623ec96897cf18b2646a8d7c971235e1f3ac29c8f32ede23eab00d9491b6658044785577878218c4abb9852b2833164cbe5321a64223c2968c82d11264b4277dc8f529d25f5c76b84f1108e22cc2218efb2e8e43b4ca0938b1ff236b28e2d549238a4eb2763c8b30ce254c486184ef32ed62969bc9978adc323ccb7098a5329223c2c52d8a52dc223bc41983c111e618c4c9e88f71b5223e411d8ec72d765e74b4182b71d065f047db91fb1c8e3a64c71968731064eb472a902725ba3f148154ec791e65b84c5288f71b5223e463688fb18b22e0c6058a6f23fe2bcc792959324163c8c4778c1f1a0e335cca48db31d8e2c24072877b22c2654464b8ce71506416ca198f2f22125e3ca34969120024824c7f8d911b264dbcb109124b14b5b8447998a52dc223dcbb4823b2e325e74be08ec6b14b65244784ec7adf623cab8ccb83181629bc8ff96e115e63c94ac9920b1e4623cc6e6978f28d223dc6d48c5920025da411d8b5711ea23bc60f8d0719ae65246d984db16120394ca88a8328665bec797877b3026325c609997d184e577cb8c940318c23fc4aab9449300e5e4c76392af07f248c2bb4d6e111e623bc71b88f89dab0a340ca8ed4adc35b84c1388f3105a5da43bd87670ed61db4c72970f25d608ecc5298992d065e7447d91fb28da404c95488f1216e583c74a5899b14a5f6447998272ed220b43bd876d0ed64bac3b296e11cba560447896750a4623ec85b98991fbd56064168e5d0ece5c3c11d98e51196230c3b6877b2c8a50ac136958d25524b249348e95130e56044449475212a47ec76d846f2f721adc9718e411cf162964799769105a5b84c7298a500fa654496f88f121da59d4294918d11f5629647988f5304e5da43b3970f047620b43bd876d0ed64bacb7098e511ee6294b41979d23f63c34a3693b511e223ec9729936b14b23cc47a98272ed220b43bd876d0ed64bac46588c32dc2397498388fb11661064bf59977076e4f0c3629077094262942748e7729915da6b708c1f11ee341c5c18c0b14de47fc64b976904765c5cbec8a8328664becb4196bb2f3a421447d836d06ce0b2416792df26022d640d381a3029e0554146828711e22c1c82291cf29f22db4c4790b71d923bac5b092152f1e5984b488c13282e309cbc494a12bbe45f496f81a71706443cb698c632ed65d028becc5918c25b4c8be9384a5f75c5cbec94331506325cb70905b105a339c60f88f71a0e2e0cc1388f3181629bc8ff8cd71cba23ec99d8c5918da4bec4239457216e634c5839045239e4084ac9920b22123c8cbc794692d224004904935d32da63fc32484f12fae5d1c57a93f3302d4beebec94331506307c47b8b83181629bc8ff88f1161241349b58f1b20422d04ac998e1240a558c97d517d826245f2bb5cb412ed54fce31884db0a2615a49f9535d9b22364c9ae9125af0e615c89258d3a16e41dc42380c92c8a50ac21d958d31a65b24bd983ff07f23a54b4393c51dfa13b43c687831d1218fc7f7966aae2f5c5c47997cf11f5463647a84f1108e5f5c85b88b3231a4c5cc0b571791e623d4bb4823b2dc220b447b88f10192654447d88b308325c5cbce97c11e1a51b4a0899371ea613a42778e3b31c55c5e47880c932a223d46058d072dc2339c82d8b5711e644549b58b09183e2e0c82698131826309c47b8a6f23fe3ca4791943b2b262d84b6e987d28d2506ca0b971711f6325c66b8c6d20355c5e5ab88f52e2e3f8c62c98611c6e2bd2bb4c8f32ede23ea6eec8f50f0e10146ee973b09ca3fe4bb497472f8a655ab70d6e1304e23ccc89882d2aca08ecbc991b10ef61dac3b692eb11f63dacafe97d905860b04aa092df21da4b1c9644f6b91e623d47ec94e91fbf20b47ef85292ce946c65c18c0b14de47fc47988f72aca2d04c858f23244a08ecc03835906ba644c66b8c1f1a0e325c8d8904516966384bc794692d2231b47b580d52bda5f64869807f25be4c040d581a3050e094c126825129f2426c62c8c812a2e6194c009219265e05640a694032aae2d645b694bb16c25cfcb4c96612d5a3caca0a974127ce31849d355ed91e65b84be788faa74f435cbff93a69ed731b46058c1f170629bc8ff88f311ee55945a0922523624114c70978f2d22642c791946916962c1c64b823b300e0d641ae991319ae5b846838f6b2bfa5f64b9182c305824084aa092df260206ac1438253049a53e4bcf909b18b23204c3298012432) (ReplayFast.packedGroup 6 0x44045a0959330ae4e1490298e12ac65e3c609997d28d2506c9ad932f2aae5d540ca88f1034e0cbc8a3914aaeab5d54aeacc7518c25e2460f8c26a75f5534903d0791d21452e11d80b524a63e5cb5b914a9f4f609c73f8fa710d6481a7e6c8ef2bc220ec7e65207a9be23d27d3cfa7304e205447b8e7f304e23449038fa7275e54b4aea88f8a5d74bac74a5207a75e3e9c47a98271cfe23cc06b92072b1a23ec47b886b10d2217446888c92a5a533a8f4c6c50d8661fc33591e8a47f336c91f930930814ebe47998271cfe21a447a93af1f4e218c43594630ffe205c40a88d1119223ec73488f511f6106473f982711a23e9c40a87ff10c621ac434885d11e6035c979971b11ee08ec10190f71c6a0ef425198a911e6609c73f885d10d6218c7d380d725e620548dc58a9a7861e1c3c796972a763fb4c54937728f63f848768eed28ee382c47894b91f7a19dc084811f1d8138d6ca98e951c6a609478c88f09cd323bcc9e972b2b6e18c41e08e371cda23e483b823b06be39a431e91c50f1e3984c8b96c922660ffc84b4fa791e63e9cb0088fb1f4e23bc41983c111e618c447a98271cfe218c43584191c2e3f448b54e1791e639fcc138fa710d223d49d7972b11de38dc47c835f11a208ecc9e968711f6106441983c10c622324a31886310d639a431e91c50f1e39b483b8e612d92645c1ff81d522663a54c3f8e111c2e519c8dd91e12b6e47647618eb7309d398621d930111ed39b67368e612055471671b88f92d0e20cc1e086312a921b148e2957731c61b64c888e55205539a671b88f911ea10641e08631236661fca6c86c5226639a43c79077322e10ecab5572b91de3eb433592309f4f3e9c03e92df035e23c447997cf11f54b3e41692cea99f518c47c94cf2e5610143c398b728864e3c2f590fb10524bdac51c321314539a67348e5f20555c6e47a841911f210143c3963d259a5c6c7a69099237558f647c8787080a10ec4bf946d299e11b27d3c8f3304e39fc43488f5275e2324a31886b105a3e9c06496c711e258f432494572a9e5a1c47d961930dd3e9e4798e7f304e21a447a93af1f4e23ecb0a88132ebe5a1ab0ac8f3304e39fc42e886b10c64bccb0a88f508325cdc11d835f105a21a49d788c928c623dc8dc98110f1e25b43c18dbb00fe4e542518ded21da18f40c58fef2b1a5b24c8b93b9226661fc36c91a4a72b4e5474a52f391ea4bcc8769734a72b19c49ca94d8a373609c73f886b2c2a20b446488f328c623d442e843b23723c34833986eb0234bac74a92690ce24e84a7e98110f6d4b3e96786c50f5253b6c3f90b09f4f39fcc1388f311ea218c435885d2e6e20b411d88fb1f4e01f496f8f7d21da06bc97788f11fb23fe4ca983bd11ee5f04975903321453e9e47d882d304e39fc46488f328c623d4431886b10d24ebc20c8fa701925b1c478963d28ae53b4aa796872c313e9e47998271cfe21a447d88f5275e4b4c62c9433150620b466b88d1192e341c5c18c0b222a29bc8ff8b571e523c8c43596151f4e609c73f886b11f6585447a88f310d24ebc416886310ba5b74ac6946d031610ec876986f25de16ecaa1927b2c7623dc33590732afe49cab6ec8f3304e39fc43488f5275e5cdc11d96dd0f1e3beca84882d2d0e574cabf88f6aa1345dcc138e7f10d623ecb0a960911e623d477d8c6d10d24ebc9698c59083250cc54188d12e6e08ec4168cd7192e23246838b831816445453791ff16ae3ca4791885d1b7623dc03f99531bda43b4324863d11e22c24826950916823c6c197944530262d8491298e12192307c79996ad182665f49c292152d225ec4ba0935b2bbe4cbc63097ff246a500caab8cdb1e2e48ecc7493092ef95b76c138e7f10d65854479886911ea4ebc416885d2dba23ccc138e7f10d223ec47a93af1192518c431886b10ba10ec786934330de4bbcc3f932b10265d7cb4356dda5524f1474a93c90ce259fa7d3cce71f4e553482d926f217223c4584904d2c124dac78d981316c2307cac98c132dba61f490a969126b6607461395df2f12500c63092271fe2555cb598cff26964dcc66d97ff2e8247b457a90c521de5474b4390a32dbd45de1ff9176b2a749fc74a867132a53bee3c79737047620b4464946310d6217421d95d323715856a6f88f4a65720b4bb2948e9b775f0447b5853a59e3e8a8dcc97f08be118c78891b92c3319acb70d87f29b139fe73f96e1304e23cc40b8db29cff39fcbec96192dc23fdcb709827102e1ffc47a98530d3e035c73f92070ef623cc47c84051b764cac47896152dc25864c1288f6ac2b23eca7486df2c2a3becbeb88b32fe64bacba3960309963b3c74a532badc24cac73f56199cfe5f6447d88f330a65b8406b98271cfe481c47a958d0ffe205c40a88c3119658644788fd90ef639742789977076e110c96d93c30d8a389c983905f1cea4a9c74a97271112603ab0cd6e1265639faba5c80b2e9539fec29877b2dc2035cc1388f30872642473f82b1061a23ec3b38ff711f2101440b880b2c324b14b708e7f1c6a23da962c8f1258a23dc101950f2bea62c47b0907b308e528c13a8f6326cd5866c1396e130a61dec73f88fb0ece23cc7fb88f9080a58543cc82b1087223d4b0c88f10c923772b0cd6e11cfe38d447b4e7f91e6614c21c99090ef65b84c1388fb0f325dbc73f96192b02))) (q (ReplayFast.packedGroup 6 0x320c2cc871d257d53c674896870d0253c4c7797b91c823b6ccbc918b16822bd48f596cc9bcb1f6c41684d92eb61edc3358de51d214e062c685ed09d24e02cc4d98711f544f689e9988a04b5d6c47a858d20495786969982711ae5782bc2c8f114de47fc584943b204250cc541913116c25e145a09444abc323cc47d913725a6578447988fb2ede08ec89b92d3304e454c47b88f3226e59bc15d982711f65dbccb8823b1bde37acba584e92f0623d2af0d76f216e08ec26c86252f2657844168e5127c242c46f285972d025a1cb1451539bde37ac469914920f64b22b37d2d3086e20b49699827119a231489b88f111e623ecbb7823b09b237bc6f586250fb65d6c96487b111125e4c33596cb2be23a441fc966f29e25ee289bd2d3304e234c47b913725a623cc8a98dd11fee23e4c068787080a23ec1588625040643e495c843725a54ae695c8dd311de39ac83198370492091c122919d2fee4a2ac1bd8472d9d44de6e891531fee44dcc1b88f6a26f4b4c8a98dd11fee23e415888f1226e23dac1bc8f525a619044798dd122a623ec47c858d0562149c89b98372572407c4775837a5a6186cc1356cf9bd237c4b67515391ee374410198270ffe4b4c4798625086e663c8a98f8d30e2397474a4dd191ee3744c1b8f7b2b824b4cc1388d304763de4b4191fb2d7623ec1af88f30c4a663cae492d322a623ccc1b92d3304e234c6e8823b1ef63de4b65998f2b825a0c1b3836d23f65aec15c88fb119a231446b86252f824c04c388e950cfe3aa482a998920761914a52932325a940ee754867f2d9647ec46688c51fae184406481a725aa3e5c252903b1ea9572647882cd2c1e5b0c74a5989854606cc01d99892b914156312987111de64f482a8e5aadfb056c0af80c91f2d5706969861b304d3dee47b88f3304e4b4c6e89837086e23ec11d88cd118a264c46b8f7b11e6609c9699837086e08ecbc988cd118a264c312998f2792454cbe04f7b905a3974312998f20ee3a54b6493c51db60fe43c787832f823dec47895c12f653dee4168e5d1ef65b2caf896fd20e618ec7f79475212a19ac98e56fd83665bf403b999328954f26416987127923a5493f880724f61fac3f884d3309a5ee2c1bd2d3304e23ec479983725a6186cc135837918a233447c84050f0e18946e98f4b227641dc75498372d7e19fc337903b29061b448d14dd1a5a63744cad982711e6234c7a196bb06be08ec15582b9238647ec47b97c1132623d42c68611267e5b2caf888fb0c36235c31290e731b640149a98e992f8623ec30888cd118a23d42c6909d08323aa474899230cca4efa7a1d82725a6184430d8dd111e6234c47c8787227618942028dd31e8641ec445949ea0c723e47a58787080a4b2c74a906323954cfe4788847267d527e47c878711e64b4c31284051ba644eca4f88f50b1a609c46688c511a6663c83b97b90cde4efc40388fb25961b9cc0392d69e8723e43c3840511ea16347a193071d2a38bc7109191236609249014f4391f21e1c2028f432d7e269c47d4dd19ba220b4c1392d30c36184447988f50b1a234c312907b112623e411d91c323f639749e797c29ba323cc96998270c36374411d88f511f6370c7be57c3b0e25f0a7bec8cd118a10647be97c111ed3df6cc78dd1105a1894c3893c91d2a49fcc6d8f7d0fd61fc47f693e89ba3189447c84050f0e374489d95331ba63e1a969d2d3304e39fc435885d11e64d9c73f982725a63e9c431886b10d22174479963b2c7a0324b6388f12caa548c42391aeacab0324478945711f2595433493331f9e23eab1ec8f3304e39fc42e886b1f4e4b4cb1d88632c7a548c9b2952304765914a1597a7010201fcaa0958d1c7e493c9cc93350f9623dc9a99324a6cb23c4a2b884709ce1f249b288faac7b4b4c6f588f3304e39fc7d3886911f25954b1e86692e6e617ca15573791e2515c9998fcf11f54d9e4778631078213544198fd1216146ae75b91aaa35f139c8d79366a6cb3f3c3409332ac7737bc6f584d9105a58ec9b252d3b04e4b4c4799737102e36cab9bc8f711f64b4c7d3982711e639fcb9b88d120c23d5c47852d391ee23cc73f88fb25a623bcc9e913325a64c8475b88f31cfe609c47d972310c621a46d480e101ba23e41af8f3911de20cc1e08631327a3f3cb4392dd2f8210ecaa081d51cda3f52899c8f1108e62ec7e79686a5bb23bc419863125ba55da990c8f31cfe23ec969993d11de3f3cb4393211cfe609c96988ef11e63e9c71b88f9047623ecb91835f327a3f3cb438833078218c443188692c8a10ec040807f1cda493c83b96c9322e0ffc0ea91331d2a60ecc648e10ae473f3cb9552d391ee23cc73f982710d223ec7e792d3019223c4a2b904ca5a73e9cc138e7f11a223cc43192d32e46515c47d8fcf10d24132b91d72311e259140d3942b2f4e5ebc9c1808100fe065479c983b26a6493c92681d521ee495c99296b706da576c48394f51f2e0c5419082151d8645ec17787caa5a723dc73f88f311f6609c7e7886925a60324b6388f128ae4eba969c8f3304e39fc43488fb1f9e4b4ca2b954d321a481a826d54d1dae481ac86cfcf1026643476b52d398da23ccc138e7f10d223ec7d388d12d4e3f3c9698c592e6e335ca198a83192e341c5c18c0b14de47fc4788b09209a4dacb2281a728563c6c810808100fe) (q (ReplayFast.packedGroup 6 0x445453791ff16ae3ca47918b092876564c6e6978f28d2609c47e8593110a20b447d91572c6222acaa28c5924821bdcca890012e562a0c810936b286610648989813182647b4aef8e451e6a325c66b982711fa23c45c18c0b11ea445453791ff16ae3ca47918b092876564c6e6978f28d2164c47d963118b2400444295450dee5cac9b5994b32a22a0ca1990212262604c8f695df2806304c92095ab115655d4be0967f08764bbc6368dec9e6b4d3c9378ff12c123cd2722c8f51bd637bc2f68e4524fd652e07280c91b6547b68ff88f1161250ecac98dcd2f1e302c609941b16ae23d4cbe8fe318b247b4ca58af4ae9b609c47e99712e994f86442882d28ae4f84999521bb04e65c447e4ebb9d765de45c197db31fe2bcc9b5921aaac723c40d38c9717064dac8808b412ac64e14cbe978c9fdf23f445388850b2610648ac95ab05063fb424d947b0c9a18f41e38fef30423e629a6ccd718c63fc463a955724a26406a8699012ffd63466f898d0ae1f09e480295ab2e1d5d3647b982711fa5d3447d8fcf269a0bf417a937128ae413437a8f991dae582cbe956a791fa205434e960b22ad5666c1388fd110a3f3c95494571fda5664b535371b04e23f48a78fcf307250cc5418c97110a335c5c18c0b14de47fc4788b09285a4ca40d38f1b26d64dc471590212b1a4404ac98e0d1682339c8989177270a3164c7092052ac6416c4538c6d2f1e304ccbe946928364d6caef932f29a64904827954d22b2205cbe8960aae9b4d3417e82f5304e23f4ba698032a5a23dac01d82711fa23ec47a88852a8a1bdc37a911b11ee23d447d94331506609c47e88852a8a1bdcb9592412b5631b45c18c0b16ae29bc8ff91151e523c8c64b8cd711e22c24aba8f1b26d64084be09593226238ac6e698033026339ca2c946920b65e5288dd4572a9d60e644288ef2e5618c492283f9086660e29a6d82711f623f47e7934d22361a74b438ed720f1446ec1388fd11f63f3c9a6945727914a4ec1388fd1f9e59fcb95974d105a221496f97c121da08e411e8efd29ce654ca369176a7934134bd985231f315a9e47e882d110a654c1e58d97328150aec1388fd2e5622140d3942b25be563421d92a8a81b23f444295450dea553a9a6c8f7170629bc8ff88f1161250ecac9934d229e50cc541902122624424bc788fb281a2e0c6058a6f23fe23c4584943b2b26482c791934d034e23ec683982711fa518c64b888519ae164caa295471c061bdc62c88c92e565a9c9b5942b25be4404810958d168210ec9c29779223a6384ab1978f182665f4a34941b26b6577ca0193c92cfe31b46f69292a81b2d64a47514fad4e453c75b8db2a91f23c453791ff161250ec0d3882d304e23f44428b8315064084a198fcf22625cac5b0936b019250ac96f91012fb656345a0843b255259fcc38d87111fa3f3c44292a92cfe25b464b8cd7181629bc8ff88f1161250ecac9920b1e4651a4609941b26b6615c7068c593002577ca0193852e5650cc68384a32d92523c33586b518da503494980b522363e5ca3b986aa81b3164478936b1612341c47e88851816455ca0685b115ea2dbcbf297cb1c9648a2a47d38511e24dac58488fd19ae302c5378fad15ea307cc3995cf18c65ffc91b8ff11e0e4942c38d17732a548a66319228a55320b49549871291e3a54b4384d324f54f269e498711026523a9a6c8fb304e23f444288f52a8a1bd437b934d28ae553a9a6c8f7192e335cc1388fd11f623d4aa38c591706302c88a8a6f23fe2d5c7948f2311e22c24a1d95931b9a2214aa286f72e564dac064995120425de4c0194692002604ccbe95df2806304ca0d95ab1156164c68395752f8210ec636967f25de37b46738c1f20b6309c9a652ef87fe128497796112d9159fe41686af2cfd37b6b0488f1065e23f444295452b565f0403f843b0dee5cac06499510832551c62c882d192e335cca98c1f1bda309c8769789219231849c28ff118ea4d12abacc9719ae609c47e88f52a8e31645c18c0b222a29bc8ff8b571e523c8c4788b092876564c6e688852a8a1bdcb95936b019265448109779300651a4800981332fa577ca018c131156164caba83ff09424bbc8768f0d2f5a062aabac8f5304e551c62c8b5719ae302cb048c1f184e5e246308ff12aae4944bff974128b3408488a8b832d5a2d04bba58d18b266342b55d6ab2bb165061de93c52066428a949c82d11fa2214605934f1cba4cbc9499940a69f335c47e8ce720b64d3aba6c88511f25c3c20287872e9a1bb4269968728b255d2c13d82725a6235c96988f3304e578481288d32d7623e489b88fb1be6661a812d137204a5784969982711e60aac47d884709ce59ac7278993235a211cb6586450ac546b630891aca04b578489b88f325a6609c8128df311a65aeccc488f8a04b4b4caf088f311e20aacb6595f105720adc47d91370c4a5dbc11d88f731564094ae0913d11e6609c96991372bc20ac415588c5119a23c4b6595f111f65dbc11d98ab204a23dcae08de51112234c63687db2e863164b418c1f059a3f4c9b5975b1326339c683895f14de47fc584943b2b26482c64b8deb1bde403cb13862518162a0c81094332ef24424907997b11e23fd4b7e597b96b265ecbc294692d22304ca0c9417184e577ca788c970c4a0fe47bb8f2110865e243e88c612da6) (ReplayFast.packedGroup 6 0x316453791ff1682642c6058b831e46489410188f92dea50cc5418f1b31c25e3ca349001169623ccca5882d192e2214c13940f22ae229c826954d102a205c8ac8b092b564904810902f2fb6304c7b988f516ae5efc88a975f288a3e6494790a32d5a367cb6f8e4b2f8255dc57a8f249ee7080c4a3813b1ee63a1404080392aa6405407a8fbc9ee723f49208ce719ae3dcc6369562a1bb23ec47e88f3040623e47e794a10652652c416982721ba515ca0688f5016a04e46f690151f0a3a7490d9558a1bb23f44798885304e503c10194a122ae205c40a88f91f9e4374ca5882d20b223d4a6f93c72b561bd472e975f20ee428c748928f076e367cbe093c2a73b251c9ce93509f0b04ec09c89471f0a4d4282cc20321ba0ca44a3941f20b204e409d939d310a0484ab88f3d03c2556475590f70cee376c1b49685315e58e2947c8a90652106437a8f9921463a5c94796df330251dc96485ef326952864798db311fa2214c13940f102e455c47d5445961223c4a199444a34719c48d15437894651eac13d82711f549be82188fcb04f23ccc13924924dd3c1647e88d31e0a14b42979436b30b51dccc2588199063b4c9c2871f31024e9291ecc631fe2555c75e923ca4df49bc479555984725562792ca6f1e4a2d2c5b0966123fe4894c70978f1816304ca0d990b1e4651a49ad94a12bbe307c47e8a831dde50cc6318ff12aae3af491c96eb221e316463697dd313d48e66058a6f246e48e462c91792c114d3663a8cd7269a4944ba08d8d2a193da660f88f718165bac7b48c811906540c95d97fea47b5ffc7b4535799b64d5c67591fd1e5648f4a1856458d4642a2a3ecc7519ae4d34928947d2a19627e6308ff118ea555c75e8f692dd651f4bff52519fe24942b54d5571d7a3da6bd08f68a4df609c47e88fb208649ba8a7c43932121dec34f9576a8bb211c7f5945cad1f563cb47526fb04e23ec47e904d24dd4aae6098c2711fa570c9558c5932fa577cb04914f2f125aa463096ad1fe25d04aab97ff313d49be47b8b8314de47fc4788b092876564cca5995128664084541913122125e3c93781a703165634b22843b304e23f447d8fcf00fe0204bb78f2920b6325c636954d24624dac880998123ae3aec5a08d0719ce531c60f8e3ea98f302c8ff88f1161250ecac9920b1e4651a4609941b26b6341c9b588fd114e22148ab904f298e43042cf8c5916b2307cb43928132fa5b6c8708af52bbe55f4c1e987318c23b4c91b92351fe260c4a9e4e3f981629bc8ff943b2b26482c791943320422a0c89891092f1e51a4609941b26b6339c5a088fd2a9a45dc7e7882d184e38fc2cf85932c165a1c5ac83b7288a474c62c997d2bbe453cb1396ad1c9631847f88c752aae3af4b758f692a065e84bdd8f2c9c7f23f44648ce72a9a45dc7e79463110a302ca1e8c5932fa577c8a784d91c7e1f6c858966b0bfa17dc4048843278248848a893369e5b5d04bff514fac124e14bc4914eaa9b1bd4aa6526f91ee609c47e88fb11ea164c44288ab22b231b46058b8311e229bc8ff8b092876652cca8943320422a0c8989813182658c462c8b5724de3cb486d526f91e2652cc1388fd0dee1bd4918971f2ede3ca476a882d1706302c53791ff161250ecac9920b1e463734bc7946920026544a199021150644c4c09997d2bbe23d420c92412b56164c64b97bf24de5824bc48c611fe231d4aab8ebd2ff210ec8eb8ce72dd64fb46418e9f09461c6c24d849d21da51dc97357f9b04e23f4bdf88f50b2651b478696632ff1453e630932f18ea555ca9ecebd2dd53cb64789115170629bcb568b411e595fe6bfc98e2a0f3148c83c5657a746595a967c82d259e54f2794d82711fa3ca482188fa9e53609c47e88fb209a23dc5c18c0b14de47fc794914f150650cc4788f1b2b26482c7918b09204244c4884978f28d2652cb2280810876069c0c5982711fa383447d976f2e9a40dc82d997119ce3f3c4428cd732c641dcb95933b285631648009451040643cc194925501ee31b4b6c8f3d207a558cb4b821b2482464c8ac91bd272551466058a6f1e52453ca198b0920422a0c478982711fa383447d8fcf2e564dac75d8c13170647fc78d959324163c8c89891092f1e51a499d8c59200265f4cb8994b034e062cac69645087645dcb04905b19ce325c66b8d0728a24fbc630504d9f9e515c82686f5283a3e629e4cfcf28ae4f22706c8f71c1a6524c1388fd1e5223ec7e7976f2e9a2214a4780d7105a515cb5394611bd95a9ec1388fd110a3834ca4948f01ae23ec794914f28ae5a9c7e793e12ede4ca4b27946d1ec65664be0929308be56ac4bf8f110d0249da6f6c0811e7a550474e921b2ab1523e706982711fa23ec7e794572791486eacd8e90a7934f2434e9687283b3b5c83c5251aaae4942706c8f7192e335c47d974d1e52453c478994b2c8a069c0c5982711fa3f3c21d8e0d18b22e0c6058a6f23fe2a0ca198f1b2b26482c7918b09204244c4884978f28d24004b95936b1d7665f4aef940318265074683958d22ee221490d948f25522d64b3f8c6d1bd9518674d946123c24f7aa0ec88511e2069cca59645285a5074ac69839064a03dc07683011f56536ac1cc8ef30720f0426a8fcc9e53609c47e88fb11ea164c455888522b21bdc37a8f29223623d2794c8f711e2652c5c18c0b11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x576287ac8f521ea4e3427787c72f225d72bfecc0b2c125ff2722c8fd11e6609ca078e4511de5cac31883f92199391647d8e4511fa41344794ed79f9e22147488ed709a6207c8ef927b0a9a15448394e4591fa23cc442882d28c6609ca0788fb1c06232472294e1040a255c0ff935111ea5514ad586f50dee528421d962f110a10d485184d323d2118422e86c530fe46da8f4d4df110a47a41de9594a94323f447988fb110a52847228205304e07fc9a888f52a8a56aca0794df29c223c44168f0f2ae606bc03e878f27364ab4b6799529e1f528464b8cd718b22e0c6058a6f23fe23c4584943b2b26482c7918e45040a609c0ff93511f625e3ca34900111e62d045a5981332fa577ca018c1311fa3dd447d888511ea5514ad5940f29be44545ab936b0192341c78794452f825ab40ba95412f6236bc6308f971fe2047caab938530ae5404bfe92369c8b3dd44799827281e23ec7018b83181629bc8ff88f1161250ecac9920b1e464dac06494a1192e23f4442882d19ae341c62c88f92dea2a0c81094332ef24424bc79469200239144a38ebb16826564cbe95df2806502c21d901527364ecc6369385265e555c9a79501065e571463a80f918c22bd4ae7540ba942325c66b8c591706302c53791ff11e22c24a1d959324163c8c9b588f92dea4084bbc91092f1e51a480094331506391475d997d2bbe500c60980c9304e251ccac8b4111fa23cc47d8fcf1eea341ca058c59181629bc8ff88f1161250ecac9920b1e464dac810977922125e3ca34900132fa577c6098b4111fa23cc7e78a831eea609ca078e03192e221441694631a0e5514a6f95ab270a4aa4b4b967f18da3fb47f79953265e37c49a799851dd14aa647988fd110a335ca018fcf286629bc954863115ea479c6d9540b96b2502cb3f8c6d30e218c457a97e52f623184a3e5871968223f44798885105a609ca0793b330e1502e66b9403168223f44798fcf28662a0c442882d181629bc9e2940b0c622bd4bf297b118c23fc4aab90b91bde37c49c294bf25665402a05c82d11e6609ca0793b32551391662c8b83181629bc8ff88f1161250ecac9920b1e464daca5088f92dea4084bbc91092f1e51a480088fb019223f44798885105a609ca0788f516ae604caa288ab08321bd4722940b087610d485184d318da49ec85988fd11e63dd44429545192e335c6058c5932fa577ca0186f518263f3c6838d8f183e309cbc4951d18c22bd4c30934ca16742cc98397bca81731645c18c0b14de47fc4788b092876564c9058f2311f25bd4810977922125e3ca34900111e6604ccbe95df11fa22147ba9827281e20b447a88ab08323914aa295ab18262d5c7e78e03192e518c6838f0f2cc65a5cb3f8c6d02ea3fb47f7914332a64cbc6f8940b269e3ba476194771b493fbe3c1878f09463fba787ccd7280623cc47e88851f9e4f1495491430c622bd4c308db3af6231847f895572a0231b463a585d835e617285cd0b911f952864799827281e437447d4f759eea52846d988fa9d0f23d420c88f30c620f0447c9827281e3a740ea90a3264a645c75a907720ae1e3cb4b91890eaa3a1a82bc83311e618c41e08f9307f2638a6d9c8ef107623cc6d986310782609c0a28147227e04f447a940f1032204440b96fb20ae1e343c18f8d0876550474e923107f211dc787911326624ba483b4f7591f65284c138145028e04f44798f750562596cbe788f09eeb23eca50982711e604f4be794a1304e05140a3913f01ae23c4194882d11f604f447a841911e6503c7ba82c520de4414aa0803911663974aa9993522fe4c1c07a94b332813dd6a509827028a051c89f80d711e220b447d813d11ea3dd447c96f5083208ec87b88f3281e3dc418883071f7a3a3cbbb88b31cba3ad483b93932ce61e343c18f8d2d2e10ec0ba8fed28f6519c24d8e091c924b8cafb90bcace7609ca0788f3027a035c47a841911e205140a3913f2eee22cc4168e5d27260ef4b399827027a23d44598145028e44fc4788329105a23cca07954b0cee566ca3a99410f8663cab39d9412ebe13bc40c93bd2ce61b0a9c9ceb511ea4c1c74a95bb2c7d566e33b88f111ea1064269959b314e4e4c8df93d3111e0dac1b29305318a3b0c88395352376193440c96e09f7b23c47b8830706220ca420c823b21ee035c04080392aa603ec7de917f260a0d649e94f7591f623ccc1394a1027a051c47a94e91eea3fe48378e972a42553a7fcd4a1304e04f40a28147227e23ec7ba8ff911e623d4a7488f9105a1dec7ec96f31d2e00dc03c939f28495bce79c8e8f1d3a5bcc8ab954e9ff323cc47a94e9304e503c20c86492bf63fe434f94571fb25a6c83b4f7591f623ccc1394a1027a23d40a388f1065220b47ba82bb20de3b1c01c88b31d7d3dd647c94a111f6609c479813d11e205140a3913f01ae0ca4416877b11ea1a7c7ba945f2c0a431c0d7803b1e3e049c07d80f7298a3ce474797771d263a84bbd90511cba4baaa2fc8f1304e0ca4416813d11ea23cca07843932121e6420c88b31cba3afc75a945ea0a310ec2229050a2af19dc8614ebf91ea23ccc13940f0872642420c8ebeafd74c1cbf553fb861a0aa49fd54a1a94223ec4799827281e437647e88d11c05528647d88fd294223cc82688f0a94323cca50924911f5528647d94a126d623f486e905b19ce) (ReplayFast.packedGroup 6 0x4d2c9b98cdd247664148a18af50c625b0a7accf8d200a43447ac82a1246a5ffcbd08cff26964dcc66e923b1902320c9c282670eb6241c6d398a2a8c720b447880c9304e391447d9043260604f447a88ab30c60d141a383430832051447c88f3065e518cac590e92a8200e49cf95531f1a401413d90d122fe1b0c150930d01de03ec33b82d2a8c7609c722813d11ea503ca6f88f3110a3dd441688f111f6410c7e788f9068e4c0c0648c6d26d62e0c53791ff168248946e6978f18163164584943b29ba65f4609911516ae5114b5697b118c23fc4c858f2328d24004aef8c972aae3af487b946330c610646838cd7213623c4197813d11ea503ca6f882d019205141a3930330c60d1421d81752a8255fc9d290c91d3a4e5c0f097771d223a4c33b83b71d421b1cca990691efe519a84dcf8d200a09ec8688f591fda0a84146909b246a5ffca5d8cdb31d2553491f90f5247618f432690f0b2a720b444294df32a54d4e9a996f49c8b23f47ba88fb11e64f2472250ddaa9a48c2722ce4511f623f44798fcf11fa55349184e4591e24dac0648b83181629bc8ff8b092876564c9058f231c8a23f47ba8d0718b223e44799827281e416c416888511f643747018c971ed2251c09c813b32b22d049a998e12dea5e3c541902128d250cc75d9001182665f4aef985d19ce229c8ac95ab223a1e3cb248c6d30ae13643ed87b7183e1ad46138e3f186a5e243188af5313d615e683938530ae4cbcb5495d52a194476c1388f91c8a503c4798f7511f643747b4985d19ce31645c18c0b14de47fc4788b092876564c9058f2316826384bc79469200204e409d93532dea4084a19936b15063aeccbe95df1826325c47e8885105a416c683911d16b25114955962709b25ab4bd88c611fe25aa4bff8eef15ea0f0431890af2daa393429f52abb04e503c4798f7511f6437447c8f69027204ec9a996f5168244745ac944511fa3914c2e954d19ce31645c18c0b14de47fc4788b092876564c9058f2331c25e3ca349001204250cc9b58a831d763f3c4a38c97110a20b482d8d072556609c5a0944518b22e0c6058a6f23fe23c4584943b2b26482c79198e12f1e51a480088f9204250cc9b58a831d7665f4aef8c130276251c82d80c91eea341c479843b01024f14b2b8ce730265ab486a97b124794aae9cd98e318da134c60f92aab0bb4e8c9ce581391e22db4bd1814b02463e5a86ac8f318165ab477797fd15ea18c48bb511d98b22e0c6058a6f23fe23c4584943b2b26482c79198271ed22d04c70978f28d2400447c940f11e63dd447d90dd027204ec9a996f5204250cc9b58a831d7665f4aef8c1311fa3f3c064894732b2380c4648c97110a20b4722905b28c6341caa294df0dea4e14c2b911d0102595c6738c6d265e307c86a96a8a23b4e6c88e98e310265d7a7b4d827281e23cc7ba88fb21ba325c70188fd110a23c49b580c91706302c53791ff161250ecac9920b1e46341c62c88f516ae3ec488a95452f1e56ac37a86f728d240047b4895703fe2d04a6f8b4b3026304ccbe95df30ba1e3cbcd957302ea5504a228daf2d5a3e5cbd8811f0246049c6308ed330ae3fc4aab8ebd2eca50cc5418b0914de3bbcbff95d92476307c8f9585d91ea609ca0788fd11e623ec7b494df29c22214aa286f70dea380c46488f11c8a518c88e985d1eea23cc47e9463105a23ecc13940f1c0623247b494e111ea4374a6f8e45110a551437a86f7223a18bc8788b8311e229bc8ff8b092876564c7d8978f181631645a08b4b302665f4609911526d62d5c3188af523e25dd4b5697b118c23fc49058f2328d24004aef8c972aae3af46838eef18da5ffcb55576595ea43bccbc50f1a28643c4bb2511d905a447496783bd076e3a54748867109a653b4a6c4f59968223cc88a9827281e302c77797fd1eb22bd27b4cc591706302c53791ff11e22c24a1d959324163c8c7d8978f28d2400447988f5222a2d5cc13940f1eea23ec86e8c9720b64dac68388f92dea2a0c81094332262604c609997d2bbe2d04bba96ad2f6231847f895571d7a31b463a8f6918b2302c4798b83304e503c7ba88fb21ba23e4b7a943314de2c2481088f123fe50ec54191313026304c47a911526d62d5c5a097752d5a5ec4630970f18da31d447e88852a8a56acb3181752b263ec4bc7997d1fe2482c79194692002577c64b95571d7a537c37b86f5115603247228d072b160cbc86495413102615c74d8fe92a1a3a44a3b95d92c8a307cb814f6999ce3da2b87cb8311e229bc8ff8b092876564c7d8978f181631644799827281e3dd447d90dd11f25bd4a199021150644c4c09997d182623d488a936b16ae2d04bba96ad2f6231847f8920b1e4651a480095df192e555c75e88fd29be416c0648d0718da31d4b879827281e23cc7ba90dd11f25bd447e888511ea551437a95ab222a2d5c64b8e451706341c62c8c0b0876367c04093c522865baca868ce72bb2562c91d8e8f246a3a6c777905715e95c3eb878fed1ed2339c62c8c0b11e650cc5378b09204223c48ff943b150644c4c098c1311ea44549b58b5716825dd4b5697b118c231d4ac98fb12f1e65f47f8920b1e4651a480095df304e503c7ba90dd192e555c75e88fd29be2214aa286f70dea22ac4168d07065e43d4876939b2192638cc4098572a2a543460f8af52402)) (q (ReplayFast.packedGroup 6 0x439aa06d40d079a4392a37c8f1065e51bc6fb90c8aa6f23bc3189536aab30744aac4f3bab561bc479d4f1b9e364112c63c1f3318d4bb62b483bb25d93aee4788b091d7554de28f95369f4318c41e0877b1f415c8647a8b57222a5c8283fd07f11f9511e1ff9446b04f609c47b57ffa46a5ffc9ab546391de23c49b58b0928662a0c57a8b8314de2d048f35827b04e23cca318e3711dd609ec13943b2ade23cc09e88fb28c66034a83556fa8c623ec47e86e311e655bca1dd8272876518c479813d11fa23ec3718887281e229c8ac543ba8c623ec47988f52876609cca19546a877518c4799827281e50ec09e88fd110e23ec37188a722b150ee5c188f114de47fc584943b2b263ec4bc79827227e53746058c132836482c791946926b623d45ab96311a0e4dac75a88fb221e518c47d8eb5304e44fca1e88f3274623d2887cce728c6443c64b9827168223cc88a8b83080a503c605905b112620b49ec92792ede2bd4c31930330c23bbcbd88fe318c65fec9fa8c6d18e94e8e0a28405281e224c41692792ede618c9d1823b2b9a550498091fb06d61064ac54eb5a8c623ec47a88b311e610143c39827281e106421c8eb5259a4c9cc4e980aa27f23cca3188f52a8e23eaa1ec8f328c64cec47d5631ac62518cc13813d281e50f447d563191e20ca406498272c62051c0a2913f2dea23cc8a692d128c5618ec31946b11f54b4640a92d111f558c6a3188f511e6609ca07963111f5453647a88f106520324a3188f3304e503c8a68147028a44fc6f396f5861a57d26f3c8fb28c64cec479514d91fa221c8a688faa8c7518c6f388f3304e3a3447e813d2f9e23ea981d3032de9379ea3188f311e223ec47c8de724de609ca07817f02fa05dc09e8147028a4c0c47a9353086e40147f686430832621cc4a96cb1b4a22cc8834de7a8c623cc92488faa4df518c47988fb24de609c34f877b027a23d4a7488d72382379ca7488d7088a47046f09550a8c7518cc138e45328623eaa31c8f128c601f472288f9304e23cc0d7939b028a051c9a988fb0546609c981803b027a23d4479940f253223cc21c9177321220b434f877b1d2a369c7c08ec6a8c7518c47998271c8a23ec981914f192e449cadd8f8d2df5449ec13930311de20cc4798631027a23d420c8145281e5bec7c6843b2a823a744598e5d24623ad4893514f91de20cc47986310782609c09e88f50832503c8a78fb31fa222cc8dd546391e20324a318b8311e6609c722813d14de47fc5a092251b9a5e3c6058c59161250eca6e997d11f2304c47a911516ae5114b5697b118c23fc447d841932163c8ca3490011eea341c11d93032bbe4624a2455df992e43dcaef8ed5116656ec802827b21a231b41508c75215a562c67393f51902307caf555df98b231847f895df192e555c75e813d11ea503c66b8c6d18ea22cc75a905b29765a6479593e721ae33fc6cd8cdb2a1a5ffc6408c830eb65ff2ac5d303047623c406482ab065e562c78590e91fae00e48bf55bb91f6391447c9827027a23d4a318b8311e629bc8ff8b41244a3734bc78c0b18b223c4584943b29ba65f4609911516ae5114b5697b118c23fc4c858f2328d240040a28f751a0e55049d18c6d19ce31d482d93f51902307caf5518991f63914c13813d11ea22cc4798439321253a43bd9303083223c40a28147281e20b48c495bb304e051c0a2813d11ea106498188f3087264248c488f904760cbcac5939eab773ad4a908ec7260e56ec47a88b311e610e4c8484192fd556eeadd939b31c54e7e9cf90e8a31323e411d835f116602041369541249e07549d1932523125a74b36903ea89323cc21c990911f6609c722813d11ea53a47ba869f0ef64c0c47c823b11e24dac0649463170629bc8ff8b41244a3734bc78c0b18b22c24a1d94dd32fa304c88a8b57288a5ab4bd88c611fe21064c858f2328d24004aef81471a0e503c66b882d2446512419790c3260608ec47880c9027a23d40a2814702ea02041389541105a1e6421c869f0ef61064478832f24a64e5c0f095e7274a432433b95891d26457c750947724663e8cad7947b0c9a51d444788891cf5430e9cf90e924a63a749cb95e70cee56248618e9128ea629c73793d3272551264798439321223d420c911516ae609ca07944911663ad48a190d52f2d4e7e41688f30872642447a94e90d3e1decc13940f1d2e00e49cf8fe7278640cc9d086c51d223afc83b9307116222849db84e1111e1e9cc5a9726a8c723ecc138e45027a23d40a288f911e60d0c1a3834530c622ac8218fcf2606518c477993d2e563a1c87495411d2e3e348028e911f3255247f68e62a8c723c47ba88fb2086609c72288f311f20d1c98180c918da4dac5c1813d14de47fc5a092251b9a5e3c6058c59161250eca6e997d182623d488a8b57288a5ab4bd88c611fe2642c79194692002577c64b95571d7a43dcc318d07281e20b444294df28c6339c82d9227183e4d7c66b8ed51eb23dd447d9043192e2e0c47998271c8a04f453791ff168248946e6978f181631644788b0928765374cbe8c1311ea44545ab94452d5a5ec4630990b1e4651a4800814511f20d1c98180c918da518c6838c1f26be335c82d8ff12bbe555c75e8ce7244e503ca6f936b11560d141a19433150610ec0ba954103aa5ddcb1f96092e8248d4bff97a119fe) (q (ReplayFast.packedGroup 6 0xa2c0f89921222e2e0c53791ff150650cc78d8eeb323e5e3c57a8f1d32024daccb695911682654447e8c9711f6069c5ac93c91612518c880941b1da6486460f976d2da24cbcaab8ebd2f42543463a91d12f12316486c84050f0e4e6c96697a2b0cb654466b8c9711f64cec62c8b8314de47fc54194331e36647cbc78af51e3a6404477936b32da23f49e494632836609c47a88f7222e6004775959118da6194a019971034e44049c2932f2aae3be4a868c7523a2307cbb65951a45623ec47a9951206a48ac11d88f5027a654447d9827051655a4c8081a701923714c1192df2f4e01fc7479351249a3614141836706da23dca9f90f7043653d281ad827051623dc0f897d91f9e4372ca8d82724560a2c11d956911ea04f447d9901034e2d645c18a6f105a652c72e90130316654421d807f2b1a2a0ca1991772676316481a88f7222e31b47d690d3314a2c2481098a119ce307c5c18a6f23fe3c6c775991f2f1e564464b88fb16b248ac5a09946a06b2e0c53791ff320223d409e994b32a22a0ca198f1b323e5e3c77588fb267631640d3818b2b1a404c03f843b304e48ac145823b2ad2325c5ac88ef15ea4dac78e996d1682564447b911703e231b4a9d90f7206a609c9158dc511ea04f447d9901034e0cbc05a90d324a64f24867503599ce40d4673982718da445c60f8b8314de47fc54194331e36647cbc78af51e3a6404477936b32da60d4775959122ee20b472e905b19ae325c47d8b59304e4f24cb888852a722c24a319077278a5db4b64924b2ee216f47b75035983e651ac52c51331493eb6c138fad206a54e2ca3d05b19ae60d4cc898652ba2500cbb699472c2d433eb5b98c49edf2dbc86c55f3abe63f2acb7c8a70dc657cc9b45705ae0a65ba7edc77b32123f6a9f3ccd720b652ecb599699ad32532c9f38f2ab20323c4c808f6f11f623c4c8088f52456609c14590cf31ea517447e97d928025384a44545d9f9e5172c7ad22b304e0a2c4788513108e63d441784db25da5384c7b88fd027a08ec7dc82832c923fb485f930b24d23a5481887b2b1ef20bc28992ed09b63fac46488c131ee6494a668e5720be0ffcacec6311f9e428cace8e90afb323f409e823b2f3a09ea820d04111e1433e42390ceb20323d4c8088fb28e623bcbec88f1320210e447d879926164f8491588ef28e623d409e823b31161d9cbc995232f3a62acc6896a51dfa42dc74a5793b20223eca39922b047623c421c8799261623d409e9909105a4b2472e9793216e3a52c45c8f1311664029f0d901208623eac80d22b304e640447d88f703e210ec4788f31279223f2c80c8fb11e223d4c8088f72a7e4f2447e57e191fa229c71d97e0aa7f48acc13828b03e2361c09e823b06be4f24a9f590191f648acc13828b11e223dc83a990127c14c2e250930ab20323c49159827051623dc83a81f11b0e23ec47a813d2fc608ec7f695693202434c85b8f651fc2103c4168e5d1d2a3bf49e286510c7e1ae43c6878322193d9647890b7108e23d425184a120ee49a433f97051eca4b22c80c8f1209a23eaaebd50d1df155a60fe95689f97224c7e558dfb1be64fa6e4c8930c6237247e584332be548aebb788fa9df3335c82d8ef8af435e84915905b2bad3be6a5d989b2baf48bca6595d6a17f42fc4b88ef8ac2f335c82d9616a7871af49e14db9910e3f3c4688db90b3e47d2c68d0ed0c8a4b7ab09c8ef105e144cb0955f38c6257caae8d1d12ba23fc4c685771ada25e248fccff12aae5acca65971318ea500c91391f91e565dc467d990126c1458e4479162a56320b49584fd9a60e3a5427285e8b0a31064afd84a508721924bac985129d23f6484392c7118641acb0355d198da5c4ab28c4391e0e6424bc3579983620dac1509798abfb57f416196d8b1a3500cc685617a44e585ac68d22731a1540e2518e8aa74b23c49c28ed31bd64e94a8190ed0952126a958d2b10d3e5944ae85503aa065e1c79b98dc9f6b5e8491596991f6a4f9c82d94caa9c723ec477863129c65e4ca1483ff07f25394a138e551cb2456ac68d6992aae3cacb5994cb27cd4b1e77e92c69bd337a4c684d859b0a362485a51fd99fe47f2a65ccff2995506e60a941aaee3341cbb856999a0e5a62917cd07245d47e668391f8b0cb619490e5713ae264872800d00124394866c3292189e5f3cbc8845779aef24422bc4d78918c53d9e7b388faa1b3436447b50d3a1a623f2961d2c311f9458e4619162a88f511c479538191664e02b84d70911f95c461919710b0a3232cc284eb18f3a3ac2885cf1b1612442c89888f1205e5014a114dd584aa3752c28c84b30a1538ebc994e2a2c71df44159162a10f20bc7ec94e92af6421ac63c2bb318d637eac6877711e61014a7198df1ba63e42b73c0d72dcd4b1eabd92c7204665d2cb0d96111f93e6647e88ab2a6e3e64c93554591de136c47e88850c62164cc3c88fd110a551437a86f7284d4d460fb81fd2db14bb631892eca73710ecc1381a727224e6c96f940f26a2570ca7f56e391e24e74a094ed7a7225b629f0c8fd1f9e2214416945727c23b5cb7195971f323a44b4392770cf641dc8de91590e5e1ccc7f0565783e2361c14596571b06035404080292f92401410b99689daf19ac7e7982728ae4f843598ed69b0f01fc6c3592791fa164cc9350e78c9256ac7cc8283079a) (ReplayFast.packedGroup 6 0x23dc9c881f126ea3bb411d80c91b8a10e4a68832f2f32641c87483592bfa5c7c97a9421312e3c32afdc4190f3253a445995c708724394afd930b0d023bd4b2c5831a67623eab4cd22b32a255a447d969918b2609ca7488f7222e2e0ca198a8314de47fc78d959315ea3cbcbc7920b241a10e43cc98fb21ca2c2447788f126d663fcac880c918da52b466b841928e6518ca0d8c1f2eda5b44b8991d11fe231d49119831246a3f6c5a09720b06323c482d8cd70f3210e4c13983127ce52ec6738fff065e51bc9d256998f3253a445984390dbe53bc44991f522ba5d7c269870910021eb2c4dc79929d210e4a7791f5101a5d7aa5dd4bb31365a62ab4d22b304e55a4145907511ed55a6915982711ee07c4ca8956911f622cc1458f991fda0a0c11f99269f3355a447d99511f3255a447d995111fa3f3cc1388f703e248ac14588b32182649c11f9649281a2c2481088f1260243dcad1953b1182232420c95b518da445c8f181d92a8e31642c98a6f23fe2a0ca198f1b2b26482c64b8b8326d66484bbc8ebb2f1e4834ac88c1f33224004c3e88f101923b54c1396572d2a0cbc8eb97bf1d3602c40ba8e912c6e3e5cc62849d024e3ab483b997f278161f6673987d1bbe51ecbc3932f2aae3af4bd0950d18ea4744bb694632ab65a1c86e93ad2f7e3a54934903f0cfe4f6c8d1587d99ce6544ab488fd11f622ccc9390c1304e23dc63691172a8e31647e78c972a3a3a44a31975f09de5db440487c923a21c747f88c751906555ca868ebd2f413e6647795151f3151ee25183c728f5478e47d99512ad2551c62c88fd1f9e29bc8ff8a8328663c6cac9920b116648acc13828b192e44545c18cd720b64304c9395451192230411f88f7222e07c4ad18c6d2c923fb4a06992d11e22c2457a946326d663fc8f18f2f30fa4834a0d959130024004a0193cb245e48acca88c9711f655a4aa38c59116623f486098270516649c11f88f7222e31b40f896492b463fb47e7940d325a518caa288f126d62bd45418a6f170650cc58498ff222a47fc78d95931e5e478cc3e941b3002335c905920d2b224004a0180c908320cbca3793a5265e555c77c950d18ea474460f976ca45f339c913922f1e5650c4a6596b32aae4cbc64191430e3a59b29e5c41909464f2ca33947b183e18f4704976d25c647449488c751fe23c1caeb556991f648acc13828b32a208ecab48f1d03b20d7c47b81f12b464c046c38fed249e5f6420c88b3304e08ecad18fed2b6a3f3c2c9828b2ad207c46c3924f260210ec1af81d9110a43944789199304e475474d93e52a6e3a428ccd199304e0a2c11d93010876568c7f684a327963a2ca33947b0c9a0f1c7048e051d224b8cc8b84d30c6a25ccb8691b6a3334664776867f264a50e498395411d363a44a9b80c92f4e5f7cb7b57d9ab9a5f64bce97cf028a43a4a1c817502f64c9410d82191b6a3b747738eff1f823b928ccc4191166609c76e91992cda40fccb955cd86be08ecc1395cd320e0b746c24f1db04e48ac11d828b2ad229bc8ff8a8328663c6cac9920b11f6654420c8c971706335c82d8f1d0c6220bc26d88f7222e07c4ad193011b0e3fb421d8c1f325a650c5849021267639748bb8c592cd23aecbbc978f241a5644c1a99912ba2325c66b88fb26763164915982711ee31b4ca8823b051655a40f88d872b463fb4980843b1e3a64b4ca18b09204229bc54194331e3647fcac9882f1cba18c48bb96692ef2482c5c1978f241a3aecac88c1f33224004a0188f132960f0487b953b09b6106494498271b8a08ec929528999ce585caab932f1902320c3ac8751251249a496497870f6241ec116802b22e619dc2549916aba32bcca718ce72ba25db45a091e6a513136cc1384a327963a2c326863d0d721e3494454e3a9c6609a929c32f29a2494cc8390e92a823fec7d583592c825c7c16a8e2901fa5e2ac96c4db105e18c420c88b31f9e6494c9698792b6a1f6c83b951d21de51ec7008ecca9c7534492990e929c561e62c9888530f2533278ed05b19ae609c915823b051655a453791ff150650cc78d9593241623ec64b9951170623bc57a8dc51e3a3cbcbc7920d2676316447b911703e254ecad193011b0e43dc7f6843b2792650c478946326d6032475d95912836600460f976d1b9e57429e4d22b304e0a2c11d88f7260210ecad18fed18da445c47d933b18b220b472e9433150629bc8ff8f1b2b262bd4797920b17065e3c9068f1d11de416c66b99510832325c9e48fcf2a9a65c44788b0928c641dc9b580c928f6126c75d947721da5644a0d98011682307cbb691d123f222142c9993f0bae56348bb90b12a72134c93951f9ae4247e467394d11fd255026e7cce7065e5344929990721d23fec1ac96412e3e0b5471494211b9d650e42386492f9e650c86997eea1cb43941e6954eb2a3654447d990111ea48ac84a8fa1208651cc7ed952124614256ca888fb208623d4a399901245623bc7edc0c90872642409e877b034e609c145823b0316404cac6979d22ee3f6c4169269130e51d484a86bd23dd654691598270516654483a88f6b2a323ecca888fd30ca23d4c80945d21b94eb6c1383ff09424eb4ace86b90dea526286ecfcf11ee069cca5954d21ba43bccbc81271f2e3b0c7b68e9121425a3cb225865b04e23dc47a922b11de6194b2b8ce718da)))) (q (q (ReplayFast.packedGroup 6 0x23cca749569304e458cafd98fb11e2622447795372a3940dec13956911ee07ccbb788f311f623d409e903728b65c4407183293112069c18088ef061e20f431884db22ee00ec8448f1f007655a4c13988911de0ca40f988472c26144c7508edf0ada1504b2f87c90156596278fcf1f2b525814761953125fa532475094951e6e0a7cc4893bd327608ecb5b517791e6609cab488f72e22622447786312b4e10e48bb971111e655a4c1388f7311223bc47a88fb2ede04f481b945b03e6569c07184390f32631c1948301107a136cb2e964d04766472a64d4c91d2a204477b52fd91de0eec97e565d91de18c40d3956901c65974251931b07f2384428e8e8321de3e5c0408e9d015e5b62c63c8fb2616584ab88d76f304e23dcc02971111e223ccbb7945b11f623d409e90372b4e1e6421c930b2c2723ecb079612ae235dbcc1388f7300a55a447b982711f6035c0f9831306025c44a2d88f12ede23d409e90372c1e569c21c88f30f324c2cc848e94a8b723ecbb788f5027a40dcc13956911ee569c479945b318e0c8c477882f324a1f74c4688f3304e55a4c6388ef324a1f0426d8631110a3e3c1dd94cd07fe42447188e22b11b23c407181a7311a077c6cc51638c6a458aad3d76f11e623ecab498272b4e5cb40fd828b047610ec040807f050641bc7f696e70c62136c47b94e3304e5dbcab488f7047607ec87b828b2a765b9c47d972d1b86569c040807f20de0a0c21d88f3027a5adc95e94e4a9c723d4be788b3083223c4c44882f325a538ccc692af20f63e948a4944721d205d493481d1264a643c3e5821b31b16636cc69436a9cb55a4837991d1fda23eca7292450cee3dc498596129ee304f4ab4906f304e07ec47880e306523dc40d3942d20e251c46df821b1f2e02bcab052bd8476609cab481fb0626035c95e98229f5b18c48bb8facadcf5dbcc1395692e5a020403f906f051607ec11d828311f6370c47988ef0626035cb738dd711ee4af419490f720d936e64798db9267651cc47d4db991ee36e4c1398052edd36e647d933b11e651cc47d933b2ad210e43cc976f11e636e487e80e31d6e03ac07488f11e725f3cad088472d1642fccb755a191e636e499d84390eee5684af950fd91e636e499d84390eee5684c13956903f65dbc87e95f29b735dbc47d933b0dbe609cab4877703f623bc06b90fd08721e6447984051b7253bca3688fb08325fc4a819732a8db23d409e946d047623bcab49827010201fc837956d1baa5b9aa36d46d2a1e374aa77c43911f61e64ab488030ffe53ba87ed569304e076487e533baede609cab481fb1b0e23cc20288fb267618c479888fd114e1b8c7e7955d319e0f047c98705205a40ac7488eed1d2e44bc9309266b19f23cc99d8f3111fa5574c675261a4c25152c67c887319e101447d9347318641dcace4f31a6765dbcc13956903f6361c1458f31047656cc21d8081050641bc7f688f71c864b0cbb7933b2b66609cab481fb1e62361c040906f051608ec1418fed11e618c4202889321963f1c6e494e50dfe4d8a721c8f3304e55a426d863103f6101447d88a7110e65bc8488e431c9a39449529103078246ac18052c3a58607640bd995ca6775dbc47988fb11de23dc99d956901ae609c0fd8d8705160764cae912f00520204cb49181042e593aad9d56901ae609c189976f03f6361c14588f311f63cc411d8dc301020a0c83795b31bae23dc87b8f71257a41b647898232f9d5dbe47d976f11e56606ab4982727226602933d569304e0764897995ca55f23cc26d92af248a1ecc1ff9266acbb0eecb2e4f9f858a0b1c17f8f9eb04704f4c1196b720d959762518476aabf557cb2e56599e6e6242a5ec8b311e252f4a949658aad355a4479562da9d258b4abd88d71c3e4e048e090770dde53f2ab4d569301a235c95888fab01b23ecab4924911f655a4c138dc3301a0a2c11d930111ed6036ab488f9301a55a447d8e7111f23d14bad98271b861b9c4d3913b2d6a4eea89dc43711f2101489d96ff20ed39c6c138e7103e223da738c8fb2ad2370c73856ff91f2224cb7f4e7191f2101473899869ba7374cb994e259c4a4f52ab4d56911f651cc9159951304e601447b4e1191de3844cc683bb2bdd6546ab4995111f653a4b4c95152af618c420c88b330a220bc26d88f131f643bca8e90ab2a6e42a41da958f31ca51dc29f812722fd5a66477969932a223ec20c95690f3251cc91594ad21ca230cafd88f111ee032421c982704761d9c9c893751dda3614874979d20263c3497a50e5a866654447d956908721e64a7498fb21ca2c245418a6f17062bd447788f126d663fc8ff8f1b2b263cbcbc7922b28e65a6460f983524164834ac8982711ee445c63694ad0516518c0f8939116825db4c9095cd2da25c4c6738ff1083251cca7488b32b8e10e420286df32aa224c8fa989b22ba13bc2c7986d1d661d0cc6f91bb0faa54ba7f8cc5923a23fc463a96511d7a3ed4c848fdb2f0e5c84a8c569998da2e0ca198a8314de47fc78d959315ea3cbcbc7920b241a6544ab488fb2d32230cafd8b0911de23c49b598ff2b2252b466b84190f3251cc45984392456609c3b0876728c64574a0d88f7183e445cbb696d12e265344673983118b247447f88c752446585c783965119023a7c116802b22e620b43ad926909524f0ca3a54d1b04e) (q (ReplayFast.packedGroup 6 0x1e54845888b11223eecadb4f5f91f622b44d0889d23f623e47a5883311e2211c2898f5f2aaa491c9bc866f233a1e143bf8fbb208213b4b50561b91e223bc42385132f69528e03988ef11ee23ecb4488f110663b2ca518feb11fa5ca447a88f9317204f4158961b2cce1b94c34566780e65ca447c98b90562080cb33912d027a23ec8ec88f931720ac48968203027a23ec03991fb31563d1c1238245201642947f251d9a6d23fb48ec827d048e091414a9454b0d323bc419851330d260faa2ad4551c3a51fc48354a3ad1223c447788331d9623eca5188f7040623bc41988f51fd623f409e88fb00e65a24478828f047661247fb82851fda136ca488ef30eda1d9cc1996d6a94723e4a5186df0ee625dca8792ca9fcb04f447d968911e2144c03994551fca387492193691342491c7e582b128fe591a7f5c8fb11ee23bc039968911e265144538feb10663b2c7ce9729317d3fae47d88a700e623dcca288ef2d1223c44198ecb317e23ecb4488f111de3fac8278fcf2d0d413e47d947311ee01cc1479301047208f4b4488f111de651482788d3108e23d4c5d9455202a20cc453968911e2144caa688852672582c8ac58bf91f2221c84597449c3b064470e4df39156164c20c8df2a3b323e4c2391d9201565aecb59663317d4de647893792256410487690a6b1f723c42898649108e13c4459951531f642fc9218ed12e8e5354cb38daca94720cc765996bb2d623e2b23d647294560ce20798329be737cc6f78deb0c923f62b05c3b92c1565ae3b9996aa17f23c42898847217d3b2e76588eeaad355a447b90790652038cc94982703e623ecad388fd114e5dbc47994731b0e10647e791ff3302592c4778e97010254748e6964ea3ff29bc8ff8b41244a55a4bb788f711f6569c47994732a5a2a0ca198f1b31c264a47828b832f1e481447e8fcf304e31b41458c9703e641e42c99115222e229c6dc8c5919ae416c860992729be205caa295ab1e761bd4baf831326d6568cb248e2b1d223fb4873992d19ce51ec584910b15ea518c8a1966128365644c008c1f319a4cbc90a976d2806555cb9091d1244e5accbff5079ab4e23cc47d947332525dbc47b95a711e6609c14588f1108e192447d88fd1f9e13c4c13956903e6229cc9390790dea37f48735929ab4e23cc47d94732ede23dcc9488fb2b4e23f447995691f9e609c0f98d8711ea229c82680e330b2660419481a705660ad489788ef2a823a5c01c86310782593c79d8fed2ca6205440b87ff118223244698ef722ca41f4a0984cf281e3a448ac99610d0257e481685c31c4a3e4c739904aa09b23c4ad388fd11e6413447d5929aad223dc47d95a72ede23ccc9494732a5964a6ad388f311f651ccc948c1f16822d645378a8328663c6c97f92952b4e23f4479888511ea55a447d924927f65114bb3921511de54dc1e094790a32205c9bf5215a0b6335c64b88f72ede609c636911714de2a0ca198f1b23fe2d049129295240a48546dc8c5931c25e3ccc89001280655a40f98d872ab2339c91381a701c6569c47e88f3110a23ec9c8910131da3b4c99795572d6647f4795943121be33ec9b0950d18ea4744bb6946329363eb421d95791e7d55660d3956911ee0ca4071982703e65dbcaac939d310a507cb7193dd285a4a0c6df8e2b311236dc780830f1db14feead388f311f6413447e592991e223ec47995a7209a23f294ad5a711fa5dbc47988fb2ad2609c5c192951e7664a29eed569304e556415f9884ab4f569cc13956911e623dc9ee88f111f65f3c47888f327f623bc26d863111de0f044178f8ea7f7569cab4982701ae4fecc6a88f6a7f7609cbb793fb300a23da9fdd5692b4e23dc478813d2ede23cc9fd8e8d1fed4feeab495a7056223ecbb7835f2946609c0f993fb2c1e035c42396f9061657d419388f32fc610e43cc930b32123a52bf1d8272fc60a7495e55a7ab4e23dcc1398052edd569ead388fb11e63b5cab4903705761e6421c8e3311de18c426d882f331a23bc318843911f61e64a7488b32a6e545474894d52af61a048d3967b29fa59b47c594ea9c67569c76b956911ee23cc81b82bb1c6623c419498272b8e458cbb78dc52c5a038c47d841908721e6445982c7058a07cc145823b2722550487482851e1a0a74150938d28224b6424d97591bc6210c2529760ac5b23ccad390372ad20aec76b8e3311e2038c47d82c7058a58b4c1d4e33887223ec3cc88b309e238cc324930b302a54c41e5854329f53b5e76b88f32ad223d497688f1206e0bfc16382c511de20bc26d983b0a3a3e5276bc8f525da23c476b95a711e610e4c844ed7a06e55a417f82c7058a0aec47b95a711e623ecc138ed727225b2c837998f105a5484af88e991cba5dca976d5a711ea40dcab482ff087204f416382c5057623dcbb788f3304e4bb4c1388f72ede601447a8efd2ad240dc15d88fb216e211cad384390f324c2c9348e952cd613b4b4d88fb206e55a415d960f113a22b4ad3879911e61bccbea8415094e1294a2793f128e95a6eabd94572d354bb6477863109b620bc7c783c325da544c7cf900d1f8660b493252ed91de136c289882f25da211c47d87992616631c93489a104765c1277ed569206e23ecad38439027a0b1c1628efd304e23dcc02976e9dfb3bf4aa098d0a06f609cbb788f7300a569c81b88f711f6) (ReplayFast.packedGroup 5 0xdb4a2b8f49027a61143728fed0546255c89480d728fe5e7a894d8b11be338ec47888470a4e37c4201840f210244a4b40909f0c36182cb628fe0b08b23dc03997512cc65ca447c94572d1223c4b3a8527308a3f0cb9488f911ee01ccba88e3b2cea5a2447888472cc6515c2939945027a3d24b9e975b20a65d3ab9ed73d315623e4a4e900b1e964da4ba2907b1122222c7f6897b0f2a5c2413c94e12f0220a49c34f499c7623c429394c307963d246cb8e0f2d0e4a327e1c8f700e65d4498082912cc65ca447c96752d1223c47e18893303620b433a969f223e3d143519852aea323ecb9488f92ea259d2c22c8f5308a5f349a084112e915ca6ca2967500e623dcb9488d72d1223c429395e2a8af59d4b44864511e159d6b3a88fb2d125f3c47856759fd66514b3a88fb28ae557c47b819300e65a24478813d2fce572c8c392b7286a0624bd5968321da47ec1b781572f663b84bf657b39c7623c442397b330365ed4b0794e10d465a7c13c8f131d2959d6b3a88fb2d125f3c4785675a8ae224c47d994511ee3fac0c980732d1223c409e9187256e50d4bd58675105a59d498097b330361eb435184d31e8a447ab3ac82d2ce9515eb448feb11ee651447d94572d125f3c478545791e223e4039813d2e521a7c95b91872f65557e47d955f28ae3ac46f988f4a8af651447b8feb2d1223c447c94572cc9557eb3288fb00e623dcca28feb0326557cb4488f1027a5f9c95b818921da515c47c888732d60f2c4238e3b1b2e384c85192d49d63221c03999451fd6064c47b968911e204f48c39457256e06248768eb1108e139c71d908f22524104b1283cd118261547ee9332accb23d42c988fb2d125994478545780e604f495b91872e522344894594591f6651447a88fd0b265a24b3288f0b28b23ecca2968911f223c4a2b97e0b28b23f447b8feb032601cc14788fb328a4054a3988faa02b4c0411c823d29ce4054832907eaabf0d1caaf4df3ad1237cc4784feb9fd65a2485f88ee9fd723dcb4488ef11e2144c47d8feb108e54544198ecb290a23e471d88fb116623c476884192e8e3d14a46961ca90b5a2403994852d1263ec47d5485ae52521447e859311f622cc47884f10a2619246f49529297a5a8c6d64feb91f601cc47b8feb11fa5a24a51961b2e5223e4478908b0dca61a2845d68911e223bca51884721165384801508b80e623bc47b88fb2d1223c44198ecb1fd6528cb0d88fd2e5223e4289908b11de01cc47b8feb11fa5a2447a94a32c365ca447c98b911e220cc765813d11f6144c8fd889d115a3d7c7f687952272402c8ce88911e8e3eeca4486b12629422e9b497450f3a))) (q (ReplayFast.packedGroup 3 0x414c7a25751ae5223e444988f700e65d44b44967511e23f0c13c884728953f0eb3a968911e265147e19301056223dc03997512d62186c423972911f25274bd2833f28ae3d241b7813d315661144d396630a4e3fb41518e9511ee515cc8c4e959d2a3d9c3378e972102424c75c8edb2a494c06ca288f700e65d449808feb027a44a413c81ff308e4514045905cb08f59d447b968900e65d44894827904065ca447c9847328a515c7a498b12d126514b9488f92cea52747e197a506de515c09e98ab308a1b944788df10e4e4074c1f5129ae5223e4b3a949d1f86611cb448feb328a5e941b388f700e65d4498082950512) (q (ReplayFast.packedGroup 2 0x64c039813d031a530c4238e3b1e925edc74b8f4f1d3604f411d88f9048e3d3c927943f02aa3d1a74dce9b2052414cbf95029ad1259d4a2b99452e5208ec47c88fb1e9209248144e97840a23c44238e971d024f42bdbc8f92f6e5d5ab94c8fb2d1223c4be7972911f26114b3a968911e2211c29397512eb6) (ReplayFast.packedGroup 1 0x8f32ad25a2447888fb2f9e3facca29729048a091ca73823b11f223ec12494572d1223c4b3a852711ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000600000000000a000000004000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000600000000000a000000004000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000600000000000a000000004000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 122, 157, 159, 205, 206, 226, 229, 231, 235] 0x8a40000600000000000a000000004000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
