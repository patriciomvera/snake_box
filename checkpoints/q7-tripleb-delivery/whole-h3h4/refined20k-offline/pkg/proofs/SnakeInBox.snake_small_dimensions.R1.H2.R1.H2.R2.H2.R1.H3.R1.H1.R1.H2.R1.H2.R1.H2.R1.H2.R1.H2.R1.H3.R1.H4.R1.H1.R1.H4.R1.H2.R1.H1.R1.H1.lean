import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x87)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e72a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1121a1) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35462855)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c23817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1181f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee5da)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e1b9)) (.fork (leaf 0x10815d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 57 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c234466891)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def45e6)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11518f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b857)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 58 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1642b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15626c45883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5602c)) (.fork (leaf 0x10d1ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152874)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14e29451883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227448821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x79072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x1021f43683d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1171b9)) (.fork (leaf 0xc217c2d81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x10e195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c428831) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x117197) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed5d8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x107151) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bf)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x112a23) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 57 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x176ee62a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c234467851)) (.fork (leaf 0xf21d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c855) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x4e01c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d853) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1776e75cc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1141a1) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1161bf)) (.fork (leaf 0xd219c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43685d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1111d9)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1111b9)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d2394718a5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c698c3)) (.fork (leaf 0x106a0b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc33847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10ea1b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1766e52a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x2022043c871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 56 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1541a815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c63857)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x1962ac45883) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d19b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2444680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x15229c52889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde19c17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x10f195) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10615d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x176ee65ca)) (leaf 0x1e62dc59833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544a855)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe1742d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee59e8b4117410be62668bf9099d0bde5c6898118be25fa17ac913164a2a9a15bc2b7171d0bce4e9881d0d5a196a178c4f717fa13e2177c9d103290bb640b82d685d70d241a1819285bf2e340cc82d11236261a16ecb91099213440408503032d0b6e5c3814d0ac2073a16cc5610ac61f3216bcb89168a210216ac14d09e10b4e2148425032d074e0e98b8685a326444c581988593127c2c642c78dc62e0a162c4ad057b16e42c042bb94be29a45d042b5941e0ad215cc3cd079e064a15bc29f13d60ad6509819885671b9c5c142b1970e1f4425685630a590abe2dc85bb108d0ab65f8882a85572cec5958588855316f42c042a78b020a961e583c903250a8e5c4827517b209c2150c98517190a7e5c789e702de27aa14ec3bb076e064a14dc3bf077a064a14cc38d0726065a14bd05f20dd07ae0f58ea0852b07ac74f429383d63a72146c1eb1d350a260f58e98838b07146d54285838a36a2141c1c51b4d09760e28da484af07146d1415182a2367212ac1511b31093e0a88d96849705446ca424982a2364a0e3c1c71af109160e38d768487071c6ba4241838e35ca11ec1c71ae108ee1068d16846f083468a4233841a344a118c20d1a2108b60698cf083ff07fc670422983fe337a104c20919a5083e1048cd08397330c10781cb1969088e1078cb084432e04490421f965619bc4154219868e14b210bc9bb138611f422a4215970e1f5c61887d484170f140c941fd971a157c196837e83f71c1c3848ba083d73a540008e96839f073c5c3402f81ea00bc07d41c999d233ac046c671011a2e3a0e3cd6d034235ba0a8cd8f1b22053e0a7875502a22e220a7c14f170d07166cf81a91b41036635a8b8a81af035c6a1400b8016354c6a181c1001607c41068d5301b2341c68b8d29001635546988d3c8383346c5e48d1c81b3350c67c8bc119f5002e10a80d9041a34640f88d0b041633dc0ff8ce7038e07140e481eb03f60704005906d20d631da005c00b190907060e08c9283f707ec64e41eb83d632aa0e4c1c9197507160e28cca838f07f466c40d9841a07c406981ff041234b46978d1b1a3a345c6838d0919f233cc6708cd3042e072c0e38cb3196a32bc65180d91941085e66180db197908566988d40841f083c64f819b1941083e0e38ca2841b34340d38d0e83e3034c1058cf481a7083410781f10396071c6628cc7197e32cc65a8caf1946034c650420f84123352106c1ff19c5082e105820903fa335a105c1ff19c908266668003199d07fe66d819f19b907f60e281f1199107160e481c5197107260f581c9195107ae0fd81eb193507ee0fd81fd20d641a463a41fd8016320a0fdc1c1192107c60e281cb196d07160e481c5194d07260f581c9193107ae0f581f120d2419c63941f1801632020f5c1c1191d072e0e281c7194907160e481c5192d07260e481cb20ce419463841cb801631fa0e4c1c11919071e0e28c95038e0724831906118d907260058c7a838f070464441c5838a071c832906318dd071e0058c7c838b322c0e0cb7f190d002e5bd8c7880130024613800a837f0024612800a837b0024611800a835f0024610800a835b002460a800a800f00245fa800a800b00145d88006835300145d78006834f00145d68006800700145d58006800300045d48002834300045d38002833f00045d28002833700045d1800283332e045be8b9c832f2dfc5bd8b9a832b2df45c08b9883272dec5bf8b96831b002c5bc800883172d4c005418995be002a0c2ca7f001505fe53c800a82fb24d4003417b9262001a0bbc92f000d05be496800682d324a40034167924e001a0b2c8f90005058e476800a82c323ac005415f8ed2001a0aec767000d056e3b2800682b31d8c00341578ebe001a0aac75b000d054e3ac8006828f1ccc001413d8e56000a09dc727000504e63928002825b1a8400341278d3e001a091c69b000d047e34c8006823b1a5c003411b8d2a001a08cc693000d045e3478006822b192c00341138c92001a088c647000d043e3228006820f190c00340ff8c82001a078c63f000d03be303800281db181400140e98bfe000a06cc5fd0005034e2fd800281a3001c2fc8004819f001c2fb8004819b001c2fa80048193001c2f98004818f001c2f880048187001c2f78004817f000c2f48000817b000c2f380008177000c2f280008173000c2f18000816f000c2f08000816b000c2ef800081670cfc00240b1867a0012057c33b000902b619b800481370cd4002409585f20002049c2f5000102461788000811f05a4002408782ca0012040c163000901fe0af800480fb0574002407b82b6001203cc11f000101de08d800080eb04440004073821e0002038c0bf000901be05e800480db02ec002406b81720012034c0b50009019e059800480cb02c40024063815e0012027c0ad0009012e0408000809301fc000404780f60002020c079000900fe03b8004807301d4002403780e2001201ac06f000900ce0368004806301ac002402f80d20012016c067000900ae01c8000805300dc000402780660002012c02d0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c545ca45e996222e522eccb0d1729160e2c18b948ba3067c32d4243914a2e2a119c89f1715082644d8b8a801300242ec41c184862e0c0e08d611a62355c6ac8d630e02350c6a38d370412346c06c8d1c838317441198d431a6234dc0e0820887e73d8c1f98f648bcf2e2c44e8c4d114106ce0d98b848bcb0d5c1af81928bc7032c06281928bc32e0c457866f058d177e5b484548bbb0b8402b80f485eb0bd45c845db833624f431586088bab14ac5c945538aa63302119c2331a950cd619a902e8ba70cd481545d1846635320e4c1c919d9147628e8cfc8b9f05e40c0820a8b9b2e2405482e104d5172e5c7891314ae279a2e4c7cf170d16ee48989ee872b3c4c1ca8f148a1b067c1dd850c8b6b38ec42b8e3c8b5f2e4c29d8563093a14aa2d5cf63142a3d922d1ce3b10ba38f22d0c95b0c3a2e0a2cec02f032d166e3f881f90332165e00281968b0f39ec1068e788b0b39247258e3b1c7a38bc5f98e268aeb3c4c4c98f148ae728945d0457190822e222b4c8d11135159635f889a89f3053427c45598ac210ea27bc2d109ee06620ebc1d7170d14be0a581491712232c5c3452388b6300422a443b8a56300c29143a597220c442d484c8867f28445068ba0857b26cc4db82bd17290ba65c8830d0a06133211bcb890d120b5a116c56702e614ba106cb8b05d223545c341f1867e2e520e3c0ff0226254a0e2c43b142a2e3a09bc19b0c11025609b8b8480f301e404a819282a326f44dc819481af109c2118b9e81a73c4c1d28f14801715642b281c502a207fc6c681c7046e08b400580d303e208346b48d571ad6346c69880d71a3a356467586c91705035e6788d0901ae346c6ab80d519f1035e68b8d031a2a34ac69e80d71a9d08b61168d251a6234ea11bcd31046e34f46a8800b1ad515960c18db88ab337346de4245830636da0ffc2450ab208cc6a881ff046e34fa2accd670466352c6a18d651ab22f2c6ab423383fe34c469d4209839634820ffc1cb045a349a0e5c2330ab215940ff82090aa6072a2b2c1c919dd156628e8cfe8aa732f402f8cbe8a9f3a1c0038e888a9b3b340028ece8a973b6c2a58edb06ba3b722a5cb8d127e3b722a3cf9309163e4224ac49517223fec5678ff8892b3fe42088ffa866b0cd4813849520490cd65c88335204e12e48124335866a2e522a2d04f037e414211dd0570012416211bc22d1a5608ec28e81f11a0d08b611b8545039208b22a2c51d1a0507260e48b82830736b45c28daf03062e4a29fcebb065e3ae2135c26b171114f65c8849d05b914de5c385610a620b4c299c14303ba075a298cb8703c201440e942919c760a4471e451d99f202ac67d45179aae356438a870f033114567868f211e463c4c78a8f07180e3bf2286c0890105141e4a18a4d0c1a255227ec199034e065a253c4a70612134a27bc90d12b90d2e429885105a10c1e000834b060e0bf227ac6691055137e4e086650cb5135e7ee850d1fbd13565c387d102a604540cc44cb97222aac62d8aac898b27945c74153970e10340a987d089872e1c46c8753081913065c4843d014302840cb44bf9ec63d941c28a2d171d12f65ca8b0b18ca2c4a105c3c1041509d613a8b8884332e4c2af82188973165c255c495172112a62c38b948137105404d841a89332e34243849780b20dfa24acb290b362e52249c6fb0331124610082030325123e1618b84891b2e7c166827904e112165c9854302f2149223fc6e5170511ee5c2817308ef2e1409781dd037111d60a5826a80c3080c041405f80c2017c5c34473972214ec25384c888e3140c282819688df12ec25c819288db14d42a08b9e88d7269c4d6819888972e3c4898a4713762c942214449971e27ac62d89ec80f701ec04784f68887279c5c74441954e2e4221ec26b04e201ec21cc27d032d10b65148a2f0331104e3f58ba0882314f45c9440f82620be2206c7cd170d102e5c8850502621332204c4fb17ae13d2203ca6114da2e82030c0610c5e2e32202c3250862105a199c5bd0665100e38b871917410bbe4e982ee88032d1416d8b8887ff25040ca4335a04a409c19a8b2d171d0f4e2af83d287fb2e2c466881711410fd62af852887e7287c50d819887df2f540ea43eb90c62e8201ec03d17090e0e1c18b8c87cf37ac70043e59c760a0471e43e194de290a1e9c32d07150f2e5c984ad077f157c1c743bd93de2e3a1a0c49f06810eb65c984ad075715841c743a38ea6210218ccb3f06310e7e32e82f287272e1c0ec8bd703a50e465c985231832149a1c7c52317250e3680681af201d0e1e252858a870b3d8c2158f648703066448689ee86fb2cfc5a182fe81f32ef407c4379961e315458a437788b2302c22a43759e6e3d321b8cf9d035a3e7a1a1d03706850dbe4898b9086db0f0c22a436b895a16021b4cc0d0b110d9e4258b8886c312942c1434997161acc5b488a0837b06f48214343837a41021a0c5930b150cfe2c58beb0b010c4e189891717210cf6351865a86771664102858686732e1c2b381d2866f3f742838fde866b40942d59026866708142c6433192aa317c4a941bda07a06f481f4323904620840ca4315939a0c5218fc89f18aa229218ccb4317410c5e40e881b03290c564e5819483b307645c343039712212c629884285ff26344c78ba085db0bb45c4416f824e0b440cc816f12a5) (ReplayFast.packedGroup 6 0x2e52391c13103711c865ca8599042612a219dc33b17291c7e5ca85bd0b02087410d81928e3b0c2417e471b83ba078416944b5896e12d40c9471983622f6c0d9471783ba07840cb471188fa1182384c2c307f91c1e35b85d08deb0d8c1b281928de730ac5c146ef95062a140ca46e985fe216416846e795061b9648e863a8dc73db47b783851eae3cec7a246e1971e291c22146c397161df436182088dbf3f047e8428d9f623e2414646dd9ece3dda330cf411eb119767a08f528cb73c64797465984523c0a32bceed1e05153e7768f088a97153c2a546559c82395a329ce411cb919462468e2a8b373854715458f9c2a38c212bc2571c01060e0c18ddc8b0f37046ee454d8306375a29fcdc11bad0a2614486611ea90a26144865d1e850a26144865b1e610a2612585871e35092e114854d1e0908a629f822904960a24755453f8a7e3bba114c58f04521964737458f8aee195c72c457789fa195472144fd891a194c716448d891a194470b448d84ae15dc70142eb97d616445c4858f0919095e12482571bd909260c182491bb1060e11e81831b8500ee007800d03360164175803a8753122c53943a7875226644d083a709f915163f481f50b3512565c5877d11a21aec44d433d939a198c0cf88110d0a0cf21cfc19f0cf20e7a1c6c8e510e9083e56e89228397072c6a3820f0a8a357a11ec1cb047a12546a44335871a0cd2339c38d0ce5154e2a986728db33f6c7f546cf9fb23faa365cfdb1fd11b1e7ec8fe88d8b3ee47e646bd9f723f2a35ccf8105291a8e7b08f728d433d7c7b9469f9ec23dc234ecf5f1ee11a6e79b8f4e8d333c3c79246979e223c9234acf111e4d1a4e1418ef883d7398c0f546919cca07aa347ce391c991a3671b8e4c8d1738e4727467b9c1a3882005c00b1bf119de0058df6839719dc0e58d228cef347c69c423ba08e08ea142d04504750956823904a848b411482541c183823782111c1c11bbd002e0e0800b1bc507fe1118dc4838319dc122828504aa07040ff8d8a8cef088c6e546758446371a11dd049047506f681d81bc866b408c19a4673a0420cd22e9d01f0ba519c680e85d2871b3fdc1c645539fea0e322a3cff10aa514767f7851c852b3e3c14a42939f1a0a4a1b8cf8b06e2151c7cb437186e23e8a330cf3f0cbb3cb432dcf170b0f3c042a6c53f1dd50a0e75a828284bb3ac412e424f9d5a093a2a5cea9049514fe144854b0a9a3a9c29f8ebc8a9b1534768454b8a963b7a0f5ce7503d509067398240846339c4118454f9cda08a2144c6590512153c73585871cf9153e2a78e8a8cb3395432bce3f0cab38a4329ce130ca337fc2bbcde904af3754124c1831b7d08f66ae820e830715140c18257049235fc6ad823c8307060c6d845459a8a125668f8d34839332bc0e44297995a072211dc2970476151482a423b8476417214bc297092a151482944958476416a1c6c38d20161254800438d871a40522a9c553201212547ff4553871a404a28ec51d200e12547fe451d871a404214ac2950a8e3e6a14ac3711f510a4e14985471f310a4e1b88fa4851b0a342a38f94851b0dc47d0428385060a3429f8ec8851b153476c42838a963b9a12ec25d050614fc76242838a9a3b5a12ec54b1dc9093e127825d0a7e3b0212ec54d1da9093e2a58ee28497092c127853f1d7d093e2a68ed28497152c77041eb83d6092c2c38e848497153c7494241852a09042c38e828483153c7484231852608c42c38e808463153c7474229851a08a42c38e7e8453153c746422384460a0c0e08d85049d088e0c18db4841f083c12e824b04823602107c1831b650726118851d039208a410782230aa515ce8018563200910f65428741101e17f2209ca11141a104c15a42a7887a2e22051cb950b6e0a9a030c19f014601822b2cf631eca12fc2b944a3833e198432d412b971623442b241218342128c095812089bf067c26f4557833e1a8c26f4387972a164c1c34083833e029c041440f9722141420741ad835a288c5404509833e0cf2179c19f05e50b161628b94887710ec5c941af8aae06bc28483990aed193e20d8bfd083906de20f8bbf083106d65c281b5179a06da2c4c589172903e607c80fc85f30be45c8431f863e2e2a060c1a7018119363e88b868c971f5c5c346498b122e522c0c5811729162e2c58b948c8f21245c44645908a2e22321c8471711190600388f08c7f1f4c5c3463d8faa2e1a31dc00111fd18e60d78ae28c6f2aa45c845d792fe2e320dfc1bf0bad18d636f8b828c671b745c146318dc22e0a317c8a11715187e44e8b8a8c3727b45c7461993d22e3a17ec00105f918564f58b8e8c23000c326460f835a2a02305c989171918264c08b8c8c0f260c5c644c989922e42302c1a102410fde1fb8b8e87f70fec5c7449b835a126a1fcc3f9171d180e0cf80828c03066c01d41d583aa2e1a268c4d11721131e2638b90899b13345c844cf899e2e420b5c1a902d507460e88b86837706ec5c245ff836a2e120d8c1b1170906e60dc8b848a5714ac5c945258a4a2e4a294c5291725149e2938b928bfb068439a426f84de2e22138c271171109b61368b8884e709cc5c4452d8a5a2e4a2fdcaad172117e65578b908bef06fc5b8438987122e321bfc37f171917d65878b948be72c4c5ca45f196162e522f7c8a3171517b65528b908bd7))) (q (ReplayFast.packedGroup 6 0x4fe37c849280ff06cc03f85fe824b049409f86048e4f0ec41958726816702cc0cb4361972a164c1b0472180da01a41284649972a192425d872108dd19265ca85990c92162c108829a8e430a6c39047db8b2a1f6a439c1a9033120be5c180d904851ad612186b517051fd637781ec8fe72e3c59587f48f3b2e3c3f986188f132e2c3598b690bcd0a5e14b8fd70db221043c4478d8d4e090a2b9c297105e1e747918f351e3a1e320ffc5731ba62e1c5c28dbd03ca07fc6ed8dee8f3f0a5c3cf46b9852e1e2233ac82f0d710a363ce882f0519147614b851c86e320bc1b8454b8ae619d2114c5010a9507262b98501039208a4784424f8a02093a2bbc573039215dc72e425d8a020972349c5010d2521c62b981fe830707242b98182838315cc0e0424b8ae614040e4824a8cb307242b985010cb119462b981c90ca113f62b981c909f90a260e485010ae60a222a6c1c90ae61532436c1c90ae615dc72b42578ae6072412b42498ae60724124423d8ae6072411e41cb8ae607240e5448d8ae607242468e308cf7002c33d4553852e154a19ac297066919ce14b86728a8f0a5c2a346c58f3a1b1235ec79d0d790a4e4178292852b20bc7c1829490d71e747d948698f3a3ed22e0c6ab0d5e0652241ca5b0bed0c4e48a8313171d0b962e0855d09060b94004414b82961812431c1930416217e1958414806f06cc01b81b88ad315a45c5485d829a09ca42ccb8f032a213c482844290af0f94724485590d621a40cc46158c32315c30a484f937e27040ca484b8ac205240e743a79e260e9c78a48499c760a3c71e4847972a205c5a285f08ec71d8c2e28845902e2e22380cd590e02355a3e9cb8f1e7a0e143e94843971217140a6826c8c972e1c468864a90833f9c7e78fd2907f3f744018fde907b149460e852687e3299c521408d922a0fc4046844290772e4c2a181730a5120e677f8b8d1e423c8c41bc3951e0e3ba47784835837a19c41a18828906724e449e8194904b29545c1467788f20ebc20a42238916299c1bb400b8ae619dc1118dd11062209400542238446002a418c1e51b751e765c98fad09663eba2b9cd7b012a35f214bc573172507260e48b830c3a0a5a280c5010f3a2e3a417cf871f0a20b652e8b829053413411d482583fe070240fc32d0abe13c2403cb8f0cda28bc2624341972a16dc1a04803957a2aec0cc472383ba1c8a2f6c5ed17211ffe1928425036d1ff65c88747120e11023fdc32d08f2107a3c0c78117111fe65a28b4d0b151fde5a285c7083d1fd65c789150cde110a3f9cc3507791fb64ad895d0c3a10440d945098d061422208cacf08222e423f1c32905f91f86021860082ab05542e4470588e20bc2381c7050e062e823efc53b0a491e3e168878f03311e367998f4b1eb61e323eec2d10332243c4ae439b8736065a3edc5b90b191f6619b8fe48faf16940df47d59c76218471e47d39e8a1f467ab8f68839734c40e5418983122e823e7cfdd157a3f7a0f2cde503ca379a3e6cf63086a3d92209c4130c1e2e823e5cfc31fa51f1e12282848f8b37943f88de68f7f384470c47bd970e2e243a8863d02b60d9a3dbcb8717121d44323815b0c791ed609a82528f6716542c647af9c76219471e442d9ec610b47b241178236045c30a47ad826a133a3d5c64302aa15c2091c3bd0246110a2b7c9050c750d6e2b78b8686ab0d6c1aa81928f4b2e343038c5d05411e8e31186068f4337943f48de68f3f3f3c19b86c71faa3f943c4479d9d460c4c75245019d46245475244ff8a0213fa3c6c6a30dc61ae47be86bd05261e323cac84f0f291e6e2fe81948f33066415a87979236282a3cac855174113567ad8f6c81e3032406180f109a91e4e2af852c8f232e3416881991236182a3c7c90f12b11e363638fb50f121e2e7e38fd51fc907160e281968f13154c2a381bd0ce209141a1828489ff13fc5cf478790a606623c2ce191c5d0b8e1718b928f07255c62b89588f03214c34086428ef3198c2e84777888205642fc477597121d444288646821f2554087895c87032e3c15b82b50cda0e023b9c5990b051dc65c789131672110a2d6c6850ba112ae2d684aa8edf2e242e2814d0b99044e089810f0c611db64cf899d17411dae5c186f90cd20b1a3b4c5bd17111d9e1378bd504e104de0ca874b026d1d9610e821b0de90b2e16581d68bdb1d1c55e85ec8ec716dc2e385f08ec30cbc50484148ebf2e142ff8bcf03751d765c7830f084a0fea1d5c1730755175e2b1855f0bad1ba6168885f0dd11d6e3bf82088eb32e542de833a89732c945ca84b9040a12a23abc21304221bd23aac67d0df21bda3a7c60d026d123e247862e8e971df43bd81948e930b8c5c387458efe14923a1c17903251cfe48189190c75059e2eb860702ce135239ac19309221cd239ec1290e6f05243024735825205b430247338d7e2e0c45786f90cd2293416347118bc61c42398cb911672244c31b46e1971e244c370472f970619ac37c82c68e5b2e442fc85fb121e1d1c0cc41778bf605dc22041ed920e18ea0f3c1e703da0b4a395c17317091ca6259849d095a2e4459385d88a9302345c143ef970a078402281b484eb2e241398bc304e90e965c383ef03a50b8e2928be10a590b2e16582e3173d0c465c881350a920c441d28c17098d1c9e18282fc8e4b0cac17e43418682) (q (ReplayFast.packedGroup 6 0x17142ff499d8852027c3274997971622bc2f34995971620342f34989815225fa4c3c2311c8a396a4c2c039006203da4c1c4350c9d021e043819693030ecc492497f882a302420b49758fa62392492c2d30ffe106c04f819684832e3c337897484631b1411841eb8d8a1a2c71a81eb1c921a4c72f869904820dd4435869d1e1619d479086c71e6a249435c42298d8a08a24bec6c504811a46362869092f31b140f5424b8d8a092a32cc6c50cb125de23e83af0152193c01782d2898f2e442d48135098e305c2644975971e2cac22148c18d5223024b9c6a9149a290a439c873032d0c761d8831d05f925be06580570c0110f63a9843c92db2e2c3bd812a92d72e4c24e853b0a51019e20f80670829259e2db85c70be5118623383af08c114565ca8b2b136617d21c8c5670721133e786851482672e440998505099d20a67a28f5d0d4619d43638553037a20a41a186710a8e3f947ea88a711de3db437185ab1ea11efe72485850b6a1efa4b2cb95102e2d945a185e892c714442898196896712cc5c946278c4e24ba3decb890f7a30ec3db49619712232c47081950ea60d9a0a9cb870c5a23440a9495f9e26268478a495187ca3912408cfbd1f8513ee5c988110e910e6e28984fa81a73c4c78a80d3073518de5c9863717be0f2a15bc2b7171d2256002819889f7144444a407d80fa13ea15bc8a1056d25365c588170ee524465c78a0f122120462a18b8484ff053444f427984fe09e45cf427b971209ec0a28272901f203c408819492933c4c2358f14927f2e342b5805d06fd24de054847d082906b638681ac926b2e0c38986130c651b1673482c31ccd070636281c11266376a0e0c1c11be524ce6f28de71ba62f946e849319e560f1c794492f8d5e1d3a496c74517151e4e10084b102951bce4ac86f312b91dce5c588cb0efe082216ac5b905a91aee5ca829b0ee518de25687928bf72e4431b8c590bf51ade35b86bb032924ae5c6805d09020dfa494c1e303be2e7a2e8c6650ba1249e23e802e924b3d247f28f5b1faa248e7b688ef114d1a3e6de8587170a37bc6f881e51ba214fa1a2c3450d1d248648281510c75247e7b48f6b0b563d4432e491192221e72347c46708bd096612c8bbb04b507be4dd868e83d307a40f782d287f738ec1458e3c87f32e3c1fc8bbb07f51a3e592859c8d171a3c3458e3b1c7a38cc7138bf31c4921a65c88b270881219e52389bb14850476318811d0c691af62558b2510cd0c9e008801704160c9c23c84148b3b2e542ec8c530bd50b2e5c3842708461c6c1654501841611f404d859c852b0a54280424f852a1af2118c231049d1b160e08df48a0321a4362437190d23f22141c3711ece3dea12ec25d0a020a0c77d491784ba3bda435c25d1de90dc61b8886a85273dfc149456d870a2e3c21687ef0fd615921adc56d171a2b6c1ad42c385862e123fac0bd0fe923de52a88f68f1b2e2c468878c8e471c8c5c248b197262b6c24e852c9097061c4254093812602441ec841e8ec3171c3b043ab87562e4a3a4c74917251b9e4e586e68ccf202c33387068e7b05b439e44a189420cac38e44f98b7213e23f1c3570fc51c9e1a684af0e4d221e4e88886900b3f747ef84d711611cde25887368c2b18545c7465f900a197c33c85d0860f12841e0832b060d161e2a58586922b0ebc23c832d083924261d884209207027407d4901875e1fea47fcb2b0bd123f65a285e891f712bc258819291f320342ec48f78cde23ca47ac61312b523ce4898b3913e123c6128813517091f8e25787e291df3df414948ed8c5a1032475c75311d31d042fe40d981b22e0a07ec0fb176a03f233ac6750d790926124825707ce07946e848e79ed223964358f7906e1238e55a8fde8ecf1d9c5c448e1902a204c0ca41059ab204146ab48df9f7a3f0c7eb86d90aa606f441483430ce22106420854691bb15d45c646dd9e26301c78a428d8dba0a3246bcb930a86235a46dcb8b0466187c1068c5104e10ffe4a183fe91af14a441d877f170d23565c68a6f119318b430348c397162314455862e918329bc5248a428bdf2e2c1048c3f0bdd22fe3878b828c8b190c6238644917b2014343877886bb0d7449f8b8c816302c40cb4839971238942da8e2f1c891e2e2a388690f15145628a88388a6714cc5c3443984f610e245dc3b9116f16642c64867972a16e4102858885af2e24343881d05ad168e71d8e3d0b46219c5d046c197162da40ca83230d82082229ecb910b520c3c29e45859c9616147128e2e916b12bc392437b860a0dea459c7d50f5e0662458c50f173d11d65c485c508e9215671d88551c7922b6052860291533db47f28f7d1faa0a4c453c8691f8d22962b381ce914722c456485f6914319ac0cc489f8ac213c239bc1870e6d227640b8b45162d226e19781b6913302a420d4117971e045c2514897915e19bc31a48959006000c0cb487f90fe2e2a448c0030862065a447ca290331223630284dd099d22265c7890b164a0ef2443ca83110d09ce5c48273177a09ba0eacb8703aa2ed40eb4887928207b2442c3a1173d220e10688cb171202a413546c38d861bba440c2e1039d21fe46586c290f302a407b4131826214142694877971a15d478e487592ba043c0bd819883f3295452e8b8f075e117a0facde51bce07d40fc81968bff121c249c0a90829) (ReplayFast.packedGroup 6 0x2b8e2ba8a8e959b16d47134809959a08a23afc75f03760254220421d88fa226203ccb950786202438f821d00f125464a88b8895c30dc47ea452381b211f42914acd95421952408cd311b7a2b341f3800510212b167ea8293114d03fe07f863490ef36f45c28b871ba6079456246dd943a1b7443b4adf9e0e2b1a56ec32107ca3912557c47d155d2b6e4bc8693151d10ce2178433173d2b661d780d70c9d2a365c68efd0aea2a324edcb950b6e276a282c4db09b214140594ad58bc60db2569cf6d1e8a23bc7ab829511ce0a5a4b1ce5f12f921ce7ee89631fbd217e40088af0c5d10d621a8872854b232c47085ee816316dc0c982a510bd019e033804101612b466f78a18959f1f144594acd9a622e0c6de8b8507ce09243d08516934f082c4d34acb8252052a2a2c5451bcd2b1e78e8a1c894719e42514ac58a7e0f9a55ec2110426064a55acf451ead2abe05284148f0729543c14aad902a28aa555c12713e109b65f3826c955311f42f18522954f178c4564a879e421a7450b86751e921b1c7ad8a86954b0f9c70d4aa38e2e06d2550c3e70b35028616980a0953f0c8472283e7109207d22e9cf631eca1f3443943438ba60d0a439ca2f10e52a6e2cd89d292232c944884995915e265254bca21000a22ca548cde51bce07d40d387e8951f3d4471987bf1cbe25f44358e2f1c8a1a5c7858e5b1e4208c450b8ef10d362a3678385728643386c1904a8791521ae2540c0430365278e1188e1b1cb60c8671288391c5e278a050c41f08360c840504a7f9cb608c253ec0850c0502ce20f80670165020e0538083013602140cb48358a8e20d253dc10d173d177605485dc90532e0c457882894f315242214a77818a029407a478385a21e0a539c61312ad298e4898b25024527a67ee89e91fbd296e10688cb11062e245f380a904d929661e488b492633d1c7ab891f12623da2481c9031721294e32b865a94a3284c30a450990ae2e4218bc3170a111db6789876d1e2917f640d87530bf927664ec8b9085530f0c154470197161c044cb4a4b92261312343c8150d0d03fe07f82c688b311641bb8240948b249c520c09b054d1a1e34385d092170b0c1214449856a19ac224445994ba292422c46e592161b923b8c66f0ee11f863f086010c3a28fe52a891312a91f1e19a85d30f8d28f63e6819714773d8c2188f64947308443024a359b7a0922519c407148528c60d3871691233d8c7b287cd112210b2515c6650a1124464898442856f244415b4a27886a065a3f4c7e90fe20662511c1290f25288671d828b1c791816094860493b70f0c0f847838f06184c27b49c9856a27c242bc13510ad05560ad8154936f082c22a474f94aa2162026c47f0c3a06ca01ec03d0099196632c865a8c53070c0dc460b971a0a84617860a831318a43a74185830a0622498c3851e751f1e0de83430f8d19c6338834290af12ac59284c8905319bc50581b29023215c4e4479f93b620a214bc9db06e20a5c3cf88108493215c4db824883d724c44ed81ea91bf276c46f4a1f93b60a5a2b9c93113b615ca362c9db0f3d1ae64ed86b88cb724c432d41c990ae26dc36281c88aef26dc42b85768d3724c434d437592620dd20c1c9b70305092e4db8857049519664db88570cb119464db88570ca113f64db885709f90a264988857136e1b14144454d936e1532436c9b710ae21b212bc9b710ae095a0e5c9b703950f9e42b83e6891b215c4db848c8cf7215c33d400b90ae002c7068e22837b276c0de434393b60d0a50ec9311e65286e42b8e089433215c7024a1792623cd2507c2bf03be06e22edc60d0bb5282e52a861d0c691dc652a87709413170445e404d809a18022c5cb950b162fbc2c14a0388ae2f1c22f478790a21e1a01dc1930bc6010c01d49f381b218ba4f7c04312dd240e09a8595099104061668101120527b62f1845486db11f41b6483593b619cc41a49eb87ca38924f4c963034e200a4f3c52f110527965ca81f104220a924f1ce471c22166a13fc5c504fd21a63a0886893c30a1c5cf49df8b6216fc49446538ca608c247ccb95164e23e201fc06f007e02c213acb89029a09d24d1c913134521162db85c5108a2e524eecefd0dba3bfa4edd0330b8e40d2235ce350b0907a6168846b171a157c1ac832d08f20e220f3c1e703d2035a159c2c718560aca147c0d909020dda145c28f0516065a42bcdfb040e37f2171cb930a860b8a40ccb891c4e38cc42b4207971620641038b8890132e541e185bd172a20242c049d989a22f4c26649d58b7a202a4a3c8a71fa925164a2894703291d0e0c0874293a7195411449d18cba0a3212dc439032e022c12d49cf883a2f0c20f49c9936e2e140fa81050491271e25285950f59270e20885269373293452e845e847b26dc11e8b82936f346c06c8d1c935b386c7178950935721ac78549a9971e295433784c48f5b2e4429d87ac867716f41d9833a934f064c0538414901712941e187b29013306c25447019012202c0ca4619971e13146318618847b08f40e587011a8526965c7845908aa295c1e383bc93472e3c52383bc929f150c293494b9296253c31a49a1830205e415c499f97220c341748bd309a1260e04f898290e710c4514887285e702ac05482f317111ac631586b085bb2e440cb830f05b9124e2e284928d631ac43a745ff865a)))) (q (q (ReplayFast.packedGroup 6 0xccc1e185bd0972244c5c98b851706295410288991446110c2a48b2d116a2b52415c32f13f6107a336c47d105516263368a50823f2e243408a13023e190a28ccb870c5a24e459843bd824621d41de4449900224e441985c10d0e1744055847d0c9d04965c18a5512262e4c5c28a5906ba147c1b287570b1216dc4ed83c3117616341de84430b2215245c581250abe2e3452a89130dce27e42244125878616dc3ab85190a3e15742a88b8508fa260c5968129147213bc0db843108660afc01b8125032d2cb61b18aa70de916262558b25050a162427682b894b32e4c2af8b8d17060ccc4898b850b6e29644ed8b25165a2b545928a55122605e4108852511760dbc4d883bd088618343de86650ddd2cb652a8939127a2cb456a4b3190661d2c2614b2d834208440ca88bb13c90f8635f83e090a33da41494333972615841994813918a0a4a3fbc7d50f5e168c56187828fcb1f5428b47e1922e3c2a3cdcf6b05251dd631282a08d8710d420d46bd97121d4442887748c832e341688791091718943d244518e961e6a217cc3b06cd0cce5c98b831716204c10286b3170e291c4898563170a30742af85510aba16e451186bd171a22ec4d186e1024624ec1998c1d040a16e445d86bd0dc219942a4855f171a24ec52389130246268c3598b85119610bc465893b0d66291c5878a1116d22d9c5b08581089e268429284110a860dbc4ae88750da21b6c17f86e90fca1902217c3c313b62da440b88670eb6123c24589830d861fda199c33312761acc5c38a4712262c3c5088b6916ce2d842c0844f0572268422885250822150c1b7895d0fc221d436886db05fe017c3f288c702aa1902199c3c313b60ccc5b48867091602a4415842f05d5204e4098b930abe2e32409c93b17162e1c5c488cb17061acc5c98a47170a307440983b913b616dc5b4881710ce22ec587875b09161d5c10885250e4a1e242f7871106de1b6c1ef83d511360bcc3fa874a915b1d443234813983a24ec5c38b8911961acc52389131026307449d86b3161e2da44ed48138786276c5928b69102e244443389b113461d6c24785490cca122c4c187f715061bbc3a586b08fef30744ed83c3170a2c5c3de852506c60d942298757115a064c0948125147200dc277819708621fda3dec4110a8614ec2fc844102b221d2224cb890d0e157c5c388cb0ac61d2c2ed875310260b643de862508921e42003c007174104267128b891c2237446de8d31047a14fc5c18109170d100e6ac84031aad2ca620885430a0d2c8e3358a1313e1288e0bc8a2291331664251c3b3066511fe5c4812d0236128c4b041099022166c08441c79706184c0e3847e905716f444c4047808e11ba2c1c8010f0e20aa1eac3d507be106a142c4ab164a160a122c24505092c765c5880d115e1e22121cb8b1002232c12149e58cca110a051c5b713ca028a3bac36718761dd22edc6870b82176c0ca4839907229fa58cca550d0e255430681948fcf1f943f38ba0942f2e0c52a860d112d04264e987d51092285c6ac8d570a2e04240028a20962b22bc3c64ad3839614fa567cf0b158b3c8450d4a9f877228762338a0286872b7454f8e4507ce001456743359f8a3f4c7f38547066a09141a1828489db13b451c451d9e163c8434d869d0a39257e35c8f69158a3f9236fcac7143a257c32b885513a514767838a1b158e3d6c5694343868614747f08fe3066e3ef436f4b139dd22ba2588ce111c32163c56e4b0b9eba3db2574c54f158e28742ba8eff0cad186e70884fd13a627ac43642a7986e186a010c021013a0a9a343c6ab0d0d278671d8e3d0522278250bcdbd170a274c43687af0a8b15146f249219fba0e6c7ef483587ce1fa66f287e91bcd1a961b888df1faa0cdc7f286d910690c5e05e80b5062d1a464a080bf124107e652681f8831324f4352818884bb1a4412e497992f20972349c6910d2509564bc8692837b06f412a4245837a091234dca170d352b2e50b8f4a9437285c7a441c18382286a4bece6112f928666f88a18809b01345c149a586ee2692158c4110561148e35983c30a45298e3598522854b0a945c54a2796162e2a42fc85f1715283e1008aca922324445c749b194c62e3a372c9b10dc90a3e359828e9417283c5c249d594162e0a19dc33b17291ac64a186b0938f08144ea46278efa189a1b7c543082214ec1b7833083df07bc5ca453d8042007429e47f581721fd24d6cae917151dc63b88b8e85670acc5c1484b938e2e420d6ca4f03590c76180831c8943212c5c343b187621282498ca270641231649887d28cab26b419042298caa08a23c0c98b13222e2415a81990f0219b4462861516620bfa587ca4707e12c3625585950b962e421a8c5950b050c6e18d82fc82e30d440b84a7d811201824f7c0c5012f025c53e486d90da08a20b8c17113dd2c2e465880104112c0e7228652944f289c4d645779a86204470d42318aee08c244bc8971705047e08f86148f6b16543da4af987ce163a32ac65107ca19521a2c3b906891f1e2a3851d0f8d1f463e8829283ff07fc50c468f8d1e286250ecf1f14392ba635388cd10bd2b3646585ee944f2b347224405880a289a110c32f0441019e033841e95cf0ebc233845c91ab0b4446a4ae58ee2304c47b4a7b9ab204246ab491f8cb6247a333c6830ccd042e6ab810b14f5) (q (ReplayFast.packedGroup 6 0x2e5409a84c9099a136c26c81311e763f3c42b8965066e3efc6de88711ba2376c698823d0a7e28647f690170ac63d442ba8107172630745c28b910a7604d426484cd09b613640988fed0e922e4c60e83671dd21dec3be877f0abe2e342ba8b85172214ec5c18135099a215c7df8efd171238946de88710382387c71987bf00161a2c34986991e760dd47e78b85026a0cdc40b88cb1ea239444b1886b1e16054c52a8b890cde296442c829f1c361aac32f883482a7384470c8e2f068629fc7788f070a0a15ca083c107170a14ec60e834f060e14943a185cf155d041e7748b831712205c5c388cb1ca217bc5b48b5f1eea3bf46de88711ba2376c698823d0a7e28645c48e250382387c71987bf00161a2c4b1825d0d320dd45c68b8710d63c2c790857314363c1c7ad8ef10d4229fc33a8655020e27e2098c3af07c606da078c1bd02622e4c4fd8c1d0abe158c0a983af070a36f44388dd11bb634c411e853f14322e2471281c11c3e38cc3df800b0d162e145c38b8d1c223864717834312fa097477e85750d323fb47a88e510d8229fc7ba89171e163c8434d869d01e20d3c2428727155103c61c2857517122e5440b8b251706405c7a88b871dd23bc47838ac715963d6c7b688ef052a0a5c47288c50cb6195c0788aac82a72e0c5c989fb172a3cec6de88711ba2376c698823d0a7e28645c48e250382387c71987bf00161a2c5c28b87183a157c5c681bd1c223864717834312fa097477e85750d3204c45928965102e3fb446590170ac63d4472886c10bde29fc7ba8b5f122e08ec774834f0a86121429285cf116a2aa2078c62d098628ac0c48519032a1bbc3fa85f5065e171c4898a55164a205c5c3862d02a6130c51581890a3203c40db819508561fd448c88a113e108ee1ba8efd1e163c8450d8f5b0d422e1c5c488cb171a3bc4783851d158e08ec7a286e31a863d5c4778109052a112414b41bd82622e145c48b87172627ec60e855f171a2e5440b8fcf1b7a21c46e88ddb1a6208f429f8a1917063fb44658efd202e22bc0de8ee90aea1dc44918fdd09a63ef45c48e251b7a21c40e08e1f1c661efc005868b0d262e0c3c6857714b106f61a785430f4d04c65c38f51172627ec2af8fed170637446de8d31047a14fc60e8367171a15d477e88711bb628645c48e250382387c71987bf00161a2c77486930d322e140de8e111c3238bc1a1897d10d61fdc1d78f0b1e421a6c4898a550efa2e5440b8fcf164a405c7288a7f1de23c1c23f8b871ea22e4c4fd855f1fda2e0c6e88dbd1a6208f429f8c1d06ce2e342ba8efd10e2376c50c8b891c4a070470f8e330f7e002c3458ee90d261a645c281bd1c223864717834312fa21ac3fb83851e163c8453f8ef11e0e2b1c5658f5b1eda1a6c34e83af0efe2e5440b88cb202e14ec09a85a909a61d2445d81310a06136c26c88990cae196c4628293052a0a5c28288e488ff3ef4379841106de184c48f893b12723dd4598866b13e2046c096847f0d56258248fce5112262e0c52a8ee917122e5440b8b25202e2e1c48f895d1eea263c5b487890d6617a446188b9167e28ca379cee9170a2e246e88dbd1a6208f429f8b8710e2376c50c8e251c22386471783431ca229fc7788f07075e070470f8e330f7e25f44358f0b12262e0c52a877f172a2c944b288171fda405c45d891f1eea2da43c486b30bd2230c45c8b3f14660bfc56186f2966320fc2b9491f9ea215d46de88711ba2376c698823d0a7e28645c48e250382387c71987bf00161a2c34986991e421a6c1c2869d158e2b2c7ad8f6d049e3f3c4778573052e3f747ef88e509b613642898511118a226452945059eea2da428286b3091e00da44cce111ba236f4698823d0a7e2e0c5c38b85155a2e247128899036e1fd448c82d31522000c48f4aad9a86042248fc3e711662a6a3fbcb8d0aea3bf47858f210d36244c52a8ee90ef61df45c48b95164a259440b90171c4a3cec3ce89111362286c3328f5b10661d2c37786a10fea24642ec87e916d22d7c1f38e511eea166c53f8ef11e0e14745638f631e8a1b8c5128f5711de1fdc14a829713a611264728657123d06f65c48e251b7a21c40e08e1f1c661efc005868b172630741b38ee90d26157c5c685750ef62e547e78b831dfa405c5c2877115ca0ebc22489231fba134c7de8aad07ce20440de8d42955b386c52ccb890b6a38947288b1d1eea2a3a269c53b026a16a426949238ee20ebc57284db09b206da3d3c5250b9e298c18f459d8dde1672360cb95102e232c5b481ef10fe2a1454186c08a0b113c22685048d6f274c33ec8b300062882083cb87119608ec083424194aa0902333c65b052e231447246218856193a0dec7a11712199c6f387c503790d9e1a784fa84772e1c31681530ada19320decb89102e232c3d3874b0fea24640cc87870cfa0d9a09bc1bd0475041e49186c481e32e1c46580f10c42130c326810712b6241435b813694a32da41f04a39971622bc359824294271b1c7a288a98d723d7445449fb970a04945c884a50a76240a3bac2d10ee9257e1278f570d8e257a4fccd43102120061f684c88d7b2e2446588010d7922ee1ae85248cdb0f0c3364125972615845c98c1d02492266556874a90eb081445d410b821635620b3cb8d170e2344538862d02cd12e6315892e86671d0c2924125824a) (ReplayFast.packedGroup 6 0x12c42f143d19dfa245c1e84431970a05cc4c187bd08622a8a11dcb93095e0eaa08ecb8314aa2e444898b69172619ac08e8b83019e033428b901710e207046ed8ad11c3e386c71a858514aa34c45c889131f7a2da47ba8fed17263154005868b01b21aac35386af1ca21bbc6a18963091a097426289b3078e085c427892f1ea2298c1ac81a1087e3ba45c68efd0dea2b744358575014a29fc78586971de23c8434d847f0c3608ec32744c5970603643358a550bea2c8c09189f1075e28bc093847d0b8e226c3198455083618741ae8363014a18ec321896e823b27b408e872f058e26fc1e389c10c1a1c3c0938195098a068423e8a1707d228cc1bb88b50bc528ce23e86f5088a029407e4a17878e24bc50183630bc5190e0d085c082372e0c52a89f91722244c4f58c5515ee2c0450b8b230cd627b44f8888b145e04b408d866d0c85285e57f8b8313f227ac5c28b87172605cc5c8891317260eb42b084ad06ba0d641a785d5171a104422085f902b21e0a47ac99111e927e65c28b87172605cc29d899293db2e0c3358aab058d21b6713886c93d72e145c38b9302e62c945c8853b132525be0c986f512dd268e5c8849d08e21eb242dc85b0dd1264e5c9849d0ac214aa4b0cee905f919ce33986710489253e044860283eb07d45c248f1858623c22e6cb8902821732388c3af0e210e960f08055074925164c78ad705410a3e1ac828e925f26ec23e845a8d4b38445c48e2707ca2a6a329cfcf0d4908c611e854b1bb62b4429f83e71622384427e823113d6194a495c27b032d248e24381fc923f2e5459288ea91ff0ffc4b948fd93c20e5c14848eb8dde1762471ca5d140522a6052826a91430c8c2ec4899840a38923b3ca67128a290a35dcabd0d7500261738008813302643b3489588720e7413c488582e61c5c0ed42919c7638f41488a21050e0e74442485d935e2cbc50889a286a32af41a8459d972a2c942ce4857968a1004424c2e1171120d65ca881711f9201e4a288c08fef178c22e47a7972a203447f438182e625aa040c08104a10b6e17082da854f0e0415a82a68caf063c32b478584221cf23c0c37f071624ec4c9895c8eeb238c7ee474982e6253a379c21104261792362cb890b72053413546c1971216e442e422d8a8608b2333c48113d9195e0c381928cab0174240892b13260e2a077c0ef0276213a318c8af0d66187a315ce4512f90a2e4308895051518867ef883f1516214c27a45db839608f46a189ad1a6515de4358ace87a33c2c1e84573818e1d1c2c145639706184c37d863087a33d441e8451997061abc50b45098ac62e4a078c0f10ac22e4a282cc6113511366790869a899b274c2da861a88ff3ba457482fd159623147ad88e50d461b8c7e1867511de229c50f44498c3619442da89d287c7244c48143d1971a3ba42ba8ef11e421a6c54643959dfa2e347128b891dd22b8a1adc4110a86244c4aa43438eea2e3217ecb8d1dfa15d452942d98f5e21242a240f185fa03c416c83d10b6e07c460e8b9285fb03c416c8b8717122e2c4658b09138226fc580874b0bde2e0a16cc0f1172a0b644dd83c7170a2e4c60e834f090a1c9455442d985b22e342af8b9285b30b642af8b9285b30b6460e8b9285b33bf41ca80f117162e541ad8e511fda3bf42ba8ee9172a27045c389bf0e9626cc7a889bb1eea2e2440b90171b7a21c46e88ddb1c4a07040058b8505b21894316862b1a86213c37782fd03961d4c2288e110a7e1cec70e8a1902ce10b4719868b14fe1efc12a8ef112c61a64783886b158e133c565869b1eb61a7c7b68aad06850b665c38b951712232c5c989c1137e1d2c16c8753109e24bc5c1439597220cdc7df8fed1ca215d477480f1172a26cc7a889bb1eea2e2480b8b871b7a21c46e88ddb1c4a07040058fcf072a18b46a181cb0a7e286470f8e330d161efc12a89630d3221ac7858f210d3615cc7838ef114fe204432a4395970e03c45ca8b891716232c5c9835b138226fc3a582d90ea6213c4978b8286b70f1c4e0835d10661c940d085e3042d0d0e4778657052a199a17ec9c1109e1bbc475429794aa1834198423b87be201a0b3ce111c4a2e2450c87850685047e5c68eff072a2b7a078c0f117122e4c4fd855f183a2e1c5c2823b17062e4c4fd80f117122e545a28c1d170a11245c8853b10ae2e2c40b8b5f12ca3efc2af90171fda0a5c7ba835b14aa04d426684db098e394408f835d117605e42e7847d05fa178c2ef411f970e2e24465811f1e7636f44388dd11bb634c411e853f143238940e08e1f1c661efc005868b171a15d477e85ab170a11fc7088e191c5e0d0c4be825d0d320dd453f89171e163c8450d869f0cea1b1445388ef1eda3d747a28ac71e0e3bc47798ee9155a0d9c0b3423b847614ec5c883e31705122e15a87ef067d08ee5ca8b451716205c11d85e888ff2e3435e878109160e02224cb930abe03c44fd8b8717060f8e5c48b8d17162e545928b4507c61a1c5428a830e96176a1f1c8170be90a5e5c980f117122e144fd8b9517162da440b8b45108e17a42598b251722215c29d8b9284772c9428441bd9e8e1b1c4544153888627c41d78620820f1994592891314aa110c1d78106826317044cb410792262c9426f86650156244431089f081e32e2c5c38b930abe2e345c48c1d170a03c45c8853b13f6))) (q (q (ReplayFast.packedGroup 6 0x2e2c406813086132e44184840889a711a4231892884a309f4128430f893a065c238830f09a51efe2dc8874838b3d943e681c48e8f05cc5c2472386b22e3202ac05503a50be65c8849d09fe0be2128c08b04a11b966158958812f178c04b46c989021fda352c1d70062073a0e8cbdb03a1117606c86b308b90fde045842907ed19ae3358b948ce72e545b489c50cd720d4635884683fb178c2864113964a044a0c3cb93030e12ec21d417b971a11e40fe416982d205ec30446439eba1a8c33a86c70aa604dc33885470c773f947ea88a711de17ee1c28f6c8b4705cc29345a1882214922c2cb8b0d4e265a2aac77f171513c65c6893b11a901f603e84f089ef11243f289d286532e342af832906fd08c61188a7e899f3dac4724459806a00b407b412b971611640954279872e09e2262cb8702e615843ff8531091b2e1c38b81970286075223fc14d05c209da239c2cf173d0bd60b982f488b31dfc29440b383ba078438b83250165115e0b9875b170d11062088528887f2e2c3a5812a874b2e1c0b98567074910ce2b0883a88132e4409a847280df24ec433404f80d6013c20d406380de018c20d44019c32206471a87be87db007c00c809f05a6106a163cb830cde292416343d78586081c30f435b80be18b40fe432181b2115217ac53b0e450b8e2e2842084ff082c249425b813e193c03780f6816702cc2044231847a152c6ed8ad11c3612344988230837b0cac257827e8347104417a41598656124a08ec74b1599046e7f285470ce5044e5ca8b691376176204cc5e314f9001e5128433145a001a042cb9302e6155429a852680c320cc372402793f22e4448989eb170a2e1c5c9817318aa2da45c18d3114aa046c01380d90d561a9c3578e510dde02146de887103822e145c381e51ba6376c5688e1f1a6208f443b8e1b1c6a1614005868b004e39444b1825d13f22e445c18b9302e627ac08d811d14aa244c7de8b691fda31541ae8359069e2e3477e88f50aea1a6441f8b8706ba0d6403086f506c60d941a786a701b2405c0b98f751f9e158404c89b3078e285c1e8843f1466029453f864f00de0c842e282e10a66140204ccb870d561abc37790170bea02942e38099168a215c5c48bb5029a124413540999f9e0f4423e8a7f02a619bc5884085842e17d4042885700ba15845c6852708220dbc22085f90d9a184c0ac89c8810b085c6de887103822e145c381e51ba6376c5688e1f047a21dc70d8e350b0a002c345896304ba350c80b8a551722244c5c981731eea3d4423e837708b23cec2218b110d921b3453f8d59122e186c77984cf1e1a1a541ba80850ace01743a4852703fa104419840859f7a3fb45c9847f05c630743a440618d561abc37781a10b82213c31d85f50b8e0cbc0a484b1113d009e6de8b871ba62e140f28b9302e627ac4fc8d31047a21dc08d811d16d23dd462a80610226009c77e8b8d0aea36f443881c1170a2e1c0f28dd31bb62b4470f8d31047a21dc70d8e350b0a002c3458b93069e3ba434986991722244c5c18a5506ba23d441f836306ca405c7de81731fda3f3c2b0835b0bea171c21884110baa12c437a80851dd22e342ba8efd17062e447de80990b8e1d1c588897d098a0f445a28b89029a124417088a8813317ec0af821f162225f4262886b07a23bc42d58b45099e3c1c34d8ac71596394434f86a50cea0bf40de408585a206642d08005036a078438b8a21010a02645a281a306ca082c1b184911659068e1ca8e50804f018408d89eb18aa2e1c5c284f716d231544f589f9023636f45c38dd3170a07945c981731a6208f443b811d00c2044c5c685751dfa405c43881c11bb62b4470f8e1b1c6a16145c18a551722244c7de800b0d162bcc0138b8314aa2e4c0b9861306de15842934027907e009c2b08b86804f1d242938ee908221a4c22085f9052e3f3c34c809502b208ec3ee8199127200140be879d11ee27c458885490cca25f40ca813b0b462d145c4814d063e0834299840103ae07840d1843904b6094424883d707da009c22b45a396d23dd47f683d114fe394227bc5f509660eaa04ccb89092210e404c44c594fe3942218c4410bf2056427b435b972615847e7891314aa0d741a788f5107e3ba42ba81731fda12cc5418a850baa104414b84f70dde03440cf86f5141e2e247128e51163222cc56d4113970629545c88913170a2e1c5c981730ace0d643a4838f0a4e12cc20885f5088217e40ac835b022610c21adcb8717260d642b38b831226200c0cc817d0b8e1e741ad8b451712053419684f28863184c4a9435b920211e41d783df08bd01866de8b871ba62e140f28b9302e627ac4fc8d31047a21dc08d811d202e2da45b28b5f15fa0f1c2628b9306b23bf45c685751b7a21c40e08b85170e07946e98ddb15a2387c698823d10ee386c71a858500161a2c1a78ee90d261a645c88913170629541ae836306ca26cc23e8f51078e3ef40b98f751fda1584030861d0c1a213c0d08a170326029432783df1e7610c47b289a9162225f44358e5114fe3bc428e406197260d645c68575069e3ba477e836306ca0d745c18a5512263fb444b863506b625544ad8e11162215244eb85d5158626344be8f3b096221ac1ba85e303263c2c0308f211712389472885a30b3629fc4e98ef108fd131623e8b85170e2e4c22a83ab0476) (ReplayFast.packedGroup 6 0x26445c28b93157a14241b187f6935314244c88b850fee2e4c007800d0de9267e1688a730fb922065c3814d1101266643586991e160dd45434991895a2e4a4a8c95114fd038647a89910c2603824c9ce11040a38647288b891c4a38bc53f8a971c8906ce115822f03651c66117822b0e3125be6ed8ad092b3258c7284409840a39444f140b7816e02ec05f88210811254e49d8a50928b06044b5493f9446064a498c99f087124be06f80e7016124a67198e48886f2acc55b8ba08183040c21b80c089cf29ec54b441b8fca2a6a1a0cb8d1dfa15d456f4071972a0ecc1a0406580ca01c420d44e589ca139c0e7448391722d7c24148ed91da2e4a493c13f056507e61ac81f891db159c1a3844c85330a641c548b788ea218a362c84512cd0dae2db88b686d30dac5ca41d9972a16dc1b44141828207740ec46c1937a28aa154c2a91729021e5c4814d0d4a1b043628065010d0ace45782b28f572ac4396475d9726157c1ac838e86372e2446686890f550c06180831a8e532e545b489c50e5119a64768b86856719a415945ad939a16b202acb8703c201520fcc47903f1094e5c783af0eb9011e12980470b19248e1a384fa8ca723bc47282950ca524060ca883308a51d7e309861d033228c43af48f98fee2e1229bc967124912861ac86371709038662c895681b7128429b80db01c2193a36fcf07158e1b7c78a45db8bb621da47bc49d0ba90fd625983f491e3171443142db970e063c02b82da859316dc164436b8b6e0daa08cc647023215c246dcb930bca0e3a0eccb8703ae2ee40ec48d587e6000c0e248c988fa2b9a20cc325084a1062043c0870286065a2d1c5f90822168c5c248a188221424295489f86c60f04190488d911a17523edc7db1729225e37788f890cb2e544df891e90bb2e544d9891e90b70d9401e480f814a249a3edc6ef164e10ba3ebcc5912b51efe06c847d06ed1e8e29d89928ef32e544dd891e8eb32e34243832d127d1c165c689910f451ae624e87048c772e4c1ac86368adf20cc2b7426d9e8a3d7435186750d8e18ec35c426b84da09aa36fcac70dbe2664789474991ca1c8e1c28f688e3f053c0a685708dcb018c0cb45f794aa2ccc56488b90bed1b865c98561095a14aa059c0b303690f8e18983e28d872e4c258838e8d6329bc0374691972a12b44ed4687869e1132207cb910a76103a322c663056518c6372895c8c33036423e845a88bb11f422e417b8e4605ea124c2491709170e2f3861f0c5e2e1c106805d039e05d45c2407f84162aa2021cb85008601fa2d9c3e50f5e2e22230c47d08c110c60e088711b79041e4e08106821f043c21840838406020a153c2a7171d162610287da8b0312b43df42578cae25ba118c2570461047608e8b8a8ae726ec50b435186a22e521a1c0c70685152606885728147028c5ca452192760d7422a43f787ee2e3a0d1c53b034506360c6885a8a3725145c6443388662e4a16dc2db170d12e645788f08953248c5c643818ac20e0223bc6311715114e3be84b8889f2c545c5444d8e922e4a116c3470459111e2c48b8e848309045c7421b8b322c320a5c4b70436052a1b4cb9506d21602217cb950be6319c2ec44178c8a2e221bcc3791729102e5c4842f0c8d0fe642e8b8e8517219414543e1936a1a1a0e2c1c51ec50c2e4648b8c85eb0d3c54f424d803a00640fa42478046007c0fa410d8b8a105a026c04d1725025e04d871680f32e3c185842507f101365c5836506c6025c226844f08a601e41b283630922013203ccb950e3e01e42de87650a42146c23784a9014e180c086824d048e00da086c0a70c0615245ca85bd095212ac5c88b870eb2091c5c786e108ee26bc041406985c2215a026c04d14462e12026c36506b2025c2268447089e114c1ae86f5014e180c5c3854907c203f403482e116d22e345c18a4d0d662e140b9804d014e1432026cb8f089626ec5878b910a7604d4505840b05860bd402681b90a0204340f185c30b661f5c5cf440b970a0acc4ea810d036a06cc38b82c10136170c2d9892887c3029c5b48b8d14de1afc433850d171d0e265b48627071108ce197891d0925025e5c9834f06b22e341b28363089a113c229835d0c322e4c1b283630922113c2e2877917260d645c68b8b112e26ec1ae8b69161e24dc192832f148e0f84229823317161de444b82c3113e26ec5c98359171a0d745b48a4707c202a422785c5161e24dc192832f06ca0d8c2298b8514462e0c37a8097165a067c2a4844b1722127429d81350d22102c45081328d232e142258b910a76291c5b481970a0200dc10685550eb61ac4410832310b22bb434842338bce208c41082330efa1d2c5c28691101e288c5768b2d0a922162119c0a90466236c1068857087118665ca871f00f216f43b285210a3611bc5c884a9014e180c25585490eb209341238b8f0dc22e0c01b8a47122626bc47a86c30c312286255808c913f2e4c229880f1709225e5c78b9308a62e14407c36506c6124451186f5014e14323bccb8b0d662e0a375c80f0ef2198c37582b287130bbc4b94033871200cc1bf48578152249a423cb8506ba24ec5c987f70abe2e323fbcb93071e2f7c29647198e322e121dfcb930bb212cc1df47e5946a2e123a6c8a11729021e0eb86a5010d11461ae85a088131d3439d845086132e442d483088263)) (q (ReplayFast.packedGroup 6 0x2e0c07489c1137e1d2c22a89b306b6031407280e3019623ec0bd8b8507561fdc076850909862402074cb83009e405c4dd8f75136627044df83c71a862e2c728874b01d22bd42ef8b6516be3fb406280cb08be03f4465882f115e2e1447d83ab0fee157c5c68efd031202a40ab41899a6208f42a581c10d1e387c708840100161a2c4b1825d1b7a374429f8811162229fc48b83e70a12232c3a58b831ea21edc08480f11de60fa479d88cb0e9624042ba87530a3a15b431e4157944623c207ec9b3171202a45c583c701d2177c06580c5170627044df85ff11e22e340d0890081db2e2405485c502b2124445b40e993662e0c4df89c1023a2e2c3a585ef042e2e2406580c50152171452d852f11e1021e22c89850361013e0748b87010e013c5c980ed078e26cc4df89c116022c242508b8d17062e2c1b2836308fa24040d085e303262af440780a5023a1da452040ed81d22e1c02789b308fa2c2458089c1137e085c06280cb170624bc08e8b890b7a02a445b40e9960a2c046328b8b0d8a03b410880e881db2e4c2b980e913762e140b980ed088a0eb2076c75706d903a65c98b8509422e3407481a1109e2e0c4fc860d06de1b82074c9bb010e2e4c2b9804f13662e145848b01138226fc1e380e908fa0d9422286f501fa02942808b830b9a047400f40e995aa08ec5c240978156232c1d1404f812e013c5c94097971a12845c9404f841a2c24580804f0bde2e0a04ac5090ac21032027cb8b041a2e145828b09160227044df874b170e05cc027857f13f2025c04a813b109e03b4074862f06de0b0c314852a812f15fc0b981a30eae1492027cb8b138226fc3a58b87170a2c1402781a30dc1013e4e08b8b137e1d2c5c3820d170a2c2458089b3078e025409d884f033603b4074862f0586013c4fc836e809f05cc23e81b9038614ac293857b097611bc59680a5009e025a09cc0ab082d021e50f8b8b170a2bec5828b091602062404386a71705021e5c984ad02722e4c2568157041a23344688b8702e60eac3b2808682af055c5c986e1034604ec1044157970e1dec2b44139971223343348b89119a2e4c256835d069e055c5c9834f06ba12b42b086e10dba068c2088b9102721cec08c87831705055e5c3877b0c5a1d6c3a984c30c9604642d788a102ae1e0c5c141899726287c5c58b85109e06243be80e9170e1b844fc836e831306245c1466987561fdc5c385090ef61d4c3344a1f970a18ec5c64a1794ca0b5225ac4b50e4913f60a48120899b13f426643bb877629f234bc5430d2d21b65788aeb0bdd1336266886c8b2f041453d85970a2d282e4168a3708b51f5e16887d7133d27e652a8b8280f32e3c1d780788dd72e0c375819493d72e2c3a5844e83a32e1c2b5814d11020b8402e81d093c72ce4525444d9726158422649d7972a26cc5a283788d7f12cc25681ee8d631afc5b486b08fe3036418f47239ea21f4a164c3c305911b7629d81730ba9132e79e8b8f0cc21c8a0aecde51bce09344f48b850fe207945c3411f823e1b74563415782ae057426543bd8eee0ef24e4c5c70b6e17d249fc1bd127d23de2b088f693531dfc2ea40fd813e018c07e49938b322646256858c91032e1c02e856b110126065c789b30fe523665c488d90ea608da497c207040a2af45c48001023923d65ca89cd0cd5207640e8a2a9153295447a46e1972605cc370409986c6026437a45a79f7a3f0c50f41bf8b4e0b0423481be872305cc1c8433987ea044a009c01500262a9a011c05d0671007e0b98023003e006c2b0848c8c0b12ec30248a586c60ec240fc8fb103d1cc65c887410e61021e5c38b890ac2021a430c47d01f50a064308281171122667b18a251ec90dae1d9836a90ef2e544d987a6839f07440e7486997260d1c31b43e38a760f8a186c30d032d1e165c7878513f50e661cc82788fcb18b446c835e86af18b41ab47858626110a3b5c4b307551cce2e38b4511511bce23e83c108a9189e4a186268d2b236434a46e997160c8c21f46978e86149a20ec41d036e02ac2e385708d2b18b453787548a3f10044b144f982e62292278c5510aba2e7a1f1c4a507c512de3f2859a828305045c342d5915622e45d040ad90d22e42043cb8709f20b540568086881327141e385fe87d712dc3c243e78d2a1a5c4ee8f0a879b16dc4c041cd9c92226471940f584c609a407a4017802e26445c28b93136a1fda0b3c23d0a7d005e00b81671a86072c347840910ee07346de8dd10a7e20420b3c017132236f44388b85040e2e4c0b98bdf0a3e39445c38dd1125a29fc6ed8b83089e08140b3853f1a6208f21e5c6f30c6d0d7e344835794e21bda00bc0171a6208f2157c2af03e1039e457866f1672152200bcdbd0d1e102443b89c91ba214fc00b8d431021005e347840910ee36f44e48dd10a7e0f9c4d480170d1e2e2c20488771b7a27246e8853f07ce1f1412689931352039c1ab83ca81cf1e8439984f0802f2e4c3e2824d1326005c5c589b507d6005400886e9079a280c416836d01b2039c0718b83065222bc3168a710ed60f2c1af87e88dd324bc1b643eb936a005c56a435f92360bda1abcb9306ae0d7c55e418d931e26340c683eb0dd1005e0078017157927264c88b85172615844e447d5949a24ec3ea87af133d27265c987f7136b0d8c1b28abc926f0f0c49b49a99352) (ReplayFast.packedGroup 6 0x3d742fd866b0d46194c713824b099507265c8802910b506762a1846706f5062649e8323164a06244d98b25127a244c52a8323123e04c42f44189820e23aa098c4df0cca27f44f840399fda2e4c6de88711a86072c2cd824d00322e1400e81b10e2e37445698aa508d62e1c01c804103ee03e42c7868b14f600a401b885b0822150c2a08b911dd21a4c0988555170634c45c58e5101b2070c118896307ce3bc4306862900623dd419187010bce384430d82e5115622e4589854f0c7a03dc0c48a3f164a244c52a86db0fda21944c6898f0b020bec2f441899f7a2e3c79e8581202e190c4028423093504c65c9802901f202a45c285c5018a032c43188fb141d03de1f28b8b064621c46a181cb0b3609345698aa508d639444b1858f0d161a4c53d823107ce3bc43068629003600640698003078e26cc18a89cd171e3cf405b811d0dc23d141f98e27202e3d742fd869f0496132c3294047840a011c12c826104be03da018c9c510d500a607c8b93170a05e401480c511ba29ec5c98b85003200740d88717170e03e45c181790bc6000401880391ba200a40c88b8b01b2253471380c51a6236f46a1824d1ca208c43bb8ef3118a04c470883e5039221c40e5859b15a62a9423589630c1a006c0698ac70c7a163c345825d07ce18a437a819d1fda12bc3fb855f1dfa19647a38f5d0d46021c5c784cb053a0a6c2fd81c31372405c18a8189119d237605488f0810f2e2c0e189010646137c0438208919f3dd432948c597162084104820d015203da3bbce511ba22e1c30d8229144e389a043c0ab041a021a0d8cb85037606c45ef8b9281f32e143bb80f9037606c45ef8b9281f300c401c80f88eef00b401a80f88c2f2e4423886168337066c3bb4837897a013c58b48099712389c1f288088e771cec7e1464b958a20dc32548bd9c5e225e1f2898685bb3844362413382660b72138c20d119609c2322c2d3075e10822adc89717290e865c6855f0741134e457864483a7118c23484d3173e156c0e948b781fa384420048a39726159c3fb48a18b2a0b243ab82c900022e1455e88958a76060441e4879924e2e0a286c0a50a1921ae526818890bf233c42f47118a76240a047c4670e21020604780808dcf161c55081050a89155648386e6832306442aa8b8690cb2954488485b970a14ec01b43ef970a05cc2a183ee90873f7455c8fde904b3d4446240d381a623723accb8d06b21d62314c4d9076a18a240ec6a70e562e1c46884571709205611e8dbc8eb70cb42e284871311190e2a78ae90c963d14321419b9ba2066a321cfcf0c861d6a408cac50c960ed64ee8f06805f02a401740a7814e0ed44a7480f971e27044f2479f86b212742af87f717091dde6de854a8e8f1dec21e465797261bd41d6427d84fa11c44984617972212744ec41b58e2e065c01a81b48b4719942ce43c197260d645c58b850c2e0b845c481ff00ba05ec1e283c10cae159c2d1461797262e2c5c283c50782195c2b3835900ba1da40bd81ff0b47127c3b586c3078e0f0c1d78b8f172a2e4459289130782178c1aa8487102e044c5c989a5104a1d1c12b85a31362270c0be83310eee185c0cc4769971202a43b78be710851d7e40b8788847b08f45688a191266059a3adcf3b171e3f3c3cf41cf839e2e1a24dc46309351d3e4e981f515411b1657c89870b9a0f94362473b91ca23547b4470785c221e20c3cb930ac2061a0f3cb8703ce0752245ca110fce122a24bc3b30b6e2af44c9429b85361b821d0c32d090e125a13cc279074210e213cc279112917962cd8818892f2e342f2849703251b862dc820513251b760b38aa08d5b244c523895c8b4f23bc2d341d7970e075c0e9814300a20b4a2d3c8a711ca169a2e8c6ad0ba11b167128aa086670ccc5c945719712232c2b843338a860cca35fc83303d91aa62b088848d372e2471383e50d2f38bc315469588fa0562347c1290295018603081948d0f1d3c5c741cb83962b4450c893315a5066e0cd8ddb143236f456945058a0a2e3a33dc54b1b7914164898b390a0a1dc21adc67b06b50e8e2c7859b0d1603f41d146698b1e166c34588190745196e3af8b8486730ce45ca40db82f2036a0c1c19b0305192e7918a1a8c7b3c8c56546299e461a6a30ccf211595092e125865a87cf245c1f3460d922e3c32302c86b07cd176e723897c8b9b391c53f44318862387a005c431001507060e08e1c8b37070470f458f8382002a124c2490b1d161e124859a8a97092470d423d847a161a296c23d0a95072e0e58586896b1044284852c883b273c20e4015802a12d22c4c697172515ee5b486be8adf02fc2b745738d66186229fc9e3171d147e36e8b928a3b1aa434a44f989f22e1a011c023170d140647b8b9289fb05e4302439187222e4a261c9451725044e0898b9485670acc5c144bb966a228a250c0bd10c9127e3438b9288bf127c2c4434381860d0a0b6c16d09f90eee06283ba80270f1400944539382207200fc01f170d02de54280b687e31a0c40a87068703032c42d41ff87022e4a0e1c93d08a5062649d83f081db10c40ff80ed1ca225e44b181c30bb60622222c9cd11790d6e345835a8747258c4bc435b8a3e25e20e1ce1f103106e65c48e2707ca1a320cdc1cb0a95062670f8e1b08d503f65c48e250b6a24a2076c00b1c3e1a2a074c3c71376))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac4068b91164e2e3c3778837170619bc457877114aa244c2fb853f0d0e0f1c4c1818b0e621d04056817d043e0ab4561812d02be0e6c0cc8abf0c2624d45608633071a058c18c886e8287019c085880d170622bc317820d17062e3c3378b91164e11f440688af0ee2146452a853f020e213c07f86ef0e621d040be85830ed1006e296823d0b36350c53d80690a9603f441c801a828311f442783d5042e068405286f481db11f41b6889f06ca125a022c023075e11f44ce8d310a5a36f411e859b17262e140b981e500ce042c5c88b271f7a15844068f75170622bc72885e70c5e05d46e980ed041a193c0b38531008a13140548aa5091a21cc80b896701fa20e4259896307ce3f3c7f685d50a860f441ac83010285049e1d7847d0ac2053417280a903ce193a085c51f170902861d78479074a050405040b396ca217a033c6911725008e0118b69172a2e4c25685b7078607c2011c1f71722049c4068b83163a11dc4578349041a008c5c6806717262e140b985610aea03b477e86991f7a07946de8fcf0d6639443b483fd1a86405c2998531147a2e3423e8efd1a6214b411e859b1ba6059c552846b12c63d44059880d17061acc0f78519020e1bba059cb8f1e7a17ec1ba85c50d3a20e408d8f5b075e34c411e8167154a20345c785fb0b8a20e471285bf0b623cf451e847d164e14dc4ce84b310e617547f685350a861504774810b1de2194436f856a80cf24ec1e180b280472e0c0938b85101a22bc1a4820d163a1acc0e88b8907fa2e145c981730046077c243805d0ac20154196853306b20f041c5825b00ce065c27285b10b7e0e5c2368528824f1a445c940b397262e140b985610a6612b42db8b83149a1acc457853108fa0f345c78771058e19bc28c89d51672244c0a8853f028e049c3de8983016507de5c28b930a7605cc28040458766267402240cd97061a9c06681f68c373d4437183b51eb512fe7a886a10d3a3d6c1c28f3b02490ed630c83b50c790e4e25f88990725170e6ac87151aad162e20184488537295414d80fe8adb1dd44218ba08037258c00d450d818a14322b5cf511e8a1b8c4af44299ab2355c53d87150ba50e4e3f3856c86ab2484214847d013e193a0ebc9611025074e77e8b8d0aea196208dcefd171a1f842c5401b8cea3bf44d58f3d1f9e2e347a8858b1de23d6c7838f6d0ca623bc3e988a7158e3f5400d80d30db227a408d40f381e624920bac71b0c5e187c106817503ad050e02e83af08f215ac31785c30c3e08340a1814902ea29dc02a83550726249436481df0b7e16c40e9411f9de63c1c08f46038aea19622fdc3af08fa2492140ce3d050238ea069c0c3018e252200dc0190036034a2c5c5751589156637789d68a3f2e4c2b0849d0a3d15566de81668a9f1bbc1de44cb904a239224dc87d10f6290a237c96113a107362cd81cd12b111667ee8fdf0eea20fc55c870288a30dd4092869f0cea284a221c7cf08590dee2a6818885f715840b981da8553200c396429b915224142e04293901e20ca136cb2b136627c2130c0171de1097e1a780f6849711e41ac837684132a4c54c863083ef033c43c41899c4e06245c441dd8bca19a44b1899883930d6445140318d662da401841b181b2187a0cec7e10c950496778812483132a9445e414b8dea0c82092c60d102103e65c988fb086503de1d78a1c81d3178c4644087971e3cf41364047972612b42ac40458b6e131201ccb93094a1f7a01ac8bf056500b60ee81e113be2492014c603032500865c480190041009652682ef12a500765c980f9003a00940628029010e007401a802d01d200a407c8b8b003a2e0c06c8035005a009401c801d006a00b438340399ba200e41dc89950b32011a01cc039005203e45c2801d008a34c45c18dbd01ee03e45c2801d17062e2c0e180c501b21d0c000832308ae0834054845881ef216c07b8b8b17223fb47de8f3d1ca229ec6a1824d046221c40e5859b0a9611ac4b18ee91de2183440890170b1e1a2c349860506ea070c06c801b0032034c00083b70e02384430d83e516263d147ae85fb0d46093c092874b02961c8c26588f51c4e092a0a5cfbd01b20a4c45388df11ca3dd40188158824b2e2c0e180d90646082410680a908b103de3c985e281d31c1c5c34087972a11bc1dc85990b15010649c855480732e1400e8b8301f2031430e80d9006a00b452a836f006e06443a18001118a021a014cb85003a03e45c580c51706187406c8025171e29541b780370e8605cc0008b87038600a41918457041a02a422c4029818a00a200ec0f9003a03140658029972a2e4c2378205055100765c981c901f203140658b93170a00e449c8b8301b2006400e81b10e2e2e1c49e87011446064c47d88471eea36f44388d430396166c1268dd115a62a942358e5112c629ec69882310b1e1a2c12e83e70c363bcc306862907ca38445c5835d1fda010400d80d301ee00e449c80f901b22e2c5c98019170a00740d88717170e06745c281b10032007438b8b87172600e407c8b8301b200a45c58b8306ba24f4191812501d22e2a092c581031100a659280c5019623ec5c5835d009e00a43fb803708a2052c092854305720c4c14b89b908860cc419186db0bcd06765c1835d127a062419180e881ef2e3c79e8581053a204480b8159033a3ba45898f4501ee) (q (ReplayFast.packedGroup 6 0x92c25884af0bc5016e77e8fcf03d501165c485c5029a016c2ba804517222c9c0668b930ac20cb43ae835909e612cc4e182a8808b3bf4022901700d21e343e087c3010a05341b2836311f61cd2042c76b13860aa439684f3086e3f3c19781e9027e077417b860b02ee3cf407786ea80b72e4c5c6817b00b6207a022c1730d1e195a01acb8300361a9c01684d300ce203445786f10c5d00b60168b89029a17145c98b8502e6079401183af070a006c2b08067101a3dd45c188af1a6239440668035164e011428f849f1dd202145c985610046019c0228b85093e3ba428f802d1712006c0f28385170620347ba88af1a6239441ac80ad00463dd45c280670a3e0e145c983591ca234c42b0849f1dd20d8c1b2801b019a2e240f28b83101a22bc24b901700d21e343e18359171a0d743168107029a17141d7856108fa267417082330ffe0d0c442819900a206a407940ad93d601a42c09016810b0214293876b04761b0c4e183ad0a82405c05680db13d601a416587fa81b7241c3fe893903d218c2056c5c5171a05ec196847900b6269a034cfbd1ea22e342ba8dbd047a14b433485e512c6181477e89ab09b21a7433a8fed1ba6009c0b38f3d03122b147788f5b06823db43e985a6808b2e140168b89003605342e28b9302e60ebc5c186a70ac2019c40688af0bce0b8429981cf0d4a03ca01ac51f172100b600d8b83135a2e4c5c28173075e1584033847d005a008c1d7847d133a2e1400d8b9306c600d45c98b83115e008c033880d170a006c28f8b91135a1a9c0569017075e158424f80cd119a1d641aa85751dd23ef47f6831f0b6a3dd46988e5114ba158c022862d0f761f0c4f58b9306c60d941ac835d0eb211f42b08b85093e147c5c883af101a02fc5418907020e04a43c38193077604b2022cb8508d20d6477e852d0b1e36f411e859b0d1609540b981e51ba6049c0b38e25154a3f3c547403588b6039407180df0bc6193c0a484250d5100b62ef823b0d86178a00dc10b1722019c5c188af003605445c980230eb21584033801b170a127c2ba8ee91fda34c46de823d02163ef423e8f750a5a2e0c7288f51070a0ebc4ce803501b20a3c3df85731dfa01145c2847d075e2e4c2b9846908c600b43ac8561093e03645058b910f7e0d7407083650d5e1aac377889f133a36f40b981e5164e3ef47ba80ed202e01a43a38901120e04a40c98a33014a193c21283dd165a036c208822b0281036e5c889070c621ff44aa898b0456196a034c5b517260ebc2b984690d5e1aac377828f1126222c296858f047a166c3458ee904aa3fb43ac847d0ac220346e9812703aa059c0a78aa511d23f3c1ca85c1107e214c096404597121dbc2e280a900d21d941ea8873202e3cf47e781dc806b057c01183af08fa26741c28b930eb21584033801b170a127c2ba8ee91fda34c42968dbd047a166c0b9810b17222c9c7de8d431eea163c5c188af1ca23d442da80451e7a058c2598aff15fa2a14541876b0baa07247e7901706ba0d8c20885410a6a3bf401a85e301b62404331865f0a9224844cf81eb1856152c2e1878e806b0d741d78b930ac22e1424f8ee91fda05cc0f28dbd0eb211f47ba8b8308b6037452e846312020384016803482c7008c5c9856100ce006c5c2849f16ca05cc0858b91164e1d645c188af02c6067c05e866309a6152406e80cb11f617540e4838f0822150429a835d06c61bd406d814904861f043dd87c302ca067c40682d10cbe19e439a8af50ae1059631882a10c0e243c110817f041e29d41d44163875e2e4c2b0806700362e1424f817302162e443ac847d101a2e0c4578163018a032c47d85d5071e10442a0853506ba0d8c37a81a10292036c12188cb12021eec483863106961cd4096416397262e0c457802300ce20340858b91170a006c05690170eb2158424f83af008a3cf42da85751dd23fb40b981e51b7a3ef423e8d431eea34c472885df0496116c1ae8efd14ba11a423180e1005a3f3c01a874704861df446581950f821eec3e181070f0e04b42e28069075e11f44ce83850a5a08f42cd858f1ea217ec43981a903d6145c2a5415f971217140a682e1015209aa0a8cb8f0ee2009c28c89c1137e213c3a5843d028721243b4414188f606d2094cb91170a05cc5938561096205242ea82f1082217b431885f912aa04a44c585110cb608ac39b40dd970622bc331819f075e2e4c5c2817308fa177c22d86f514ba11a423181290c6a00b439b861d045606ea06dc149075e05cc23e856103aa036c0ef82e701ba2b62096c64706062bd405587610d7d041e4c58919054100d623485b51a6214b42c7823d0b361a2c12a8b930eb215d42b08dd303aa049c0b381491c4a2a945198a8f006a20fa056c173075a0d941b18496808b2c9c23e880d170622bc0138519020e1d1c3778195109e15bc4e48ae51135006e085847d00ce2e0c056847d075e011406c812d1706008c033810b008a036435586af17221bbc5c983af0ae629742338b8508fa3fb47288d310a5a163c6de823d0b361a2c774825509761d642ba8b27101a259c3ff899d070a05cc7de8d430ac23dd47a885b501da405c2ad85f3167e2d0c7e781411e7a092c3df8efd06ba1a641ba869d00361234439811d119607ac0b285ef0a961f0428d8402825b2e243b785dd02b21242056c1430d5e) (ReplayFast.packedGroup 6 0x2e3c5c68dbd02ce3cf42968e110382205420081bf1dd21a4c77e85750d320dd41c28e5112c600d434f8b851fda3dd470c82d9005a3d1458588ef052a05bc55689610cc23f3c1d242df9712288c16bc5c5075e11f404cc0a901320ddc50185e3065622d41ec890882df2e3402088cb03860b5c23e8b4506460ebc31686a714e21a243f2875511b20f2406d813f03d2240418a80cb018a0b7c48d860907e21e5c47d835d096a1b4436a816e87932e341bb845b06ba20b407082de874b239c10b8ae11f7a0cdc11042179f8607ac1a882cb042d0e6e23684f10a550b5e5c480b70ea20b5c0ca426b83ee09aa079c0c11b7a03ca1b0cefd0c062e321a8cfcf0d9d0c467088d31102a38646e88b8705b2059c6de42f990122582128cfcf060105a628b8586813b0b94045402b9f7e2e447e783370735003e04e800f172a2e3c1d98b9317222e54252836104262e1429d83090e860d440158524801f003c5c88b85171e16a4188400f97262e145c783c9001d030644b82d8813b2e4c04e8b8f069e1182053c1690f2d02765c88b93013a2e542528b8f170a0c241d9835103020d9401c409d874a2e145c98b8f014e0f42045c129172214ec29e8a23061204d42d483bb0e86064c1c089a3087202740458251057e030417c43d18612288c0c98b910dea05da1e6cfcf07310f265c88a2306120eec0c986f502ed0e8e34f83a2874b2e4c5c2800f9e7a34c42968e11038220542008e5112c62e1c5c18b8b171a15d477e8ee9037e1a4c34c83751c3237446de816705b22e445c783091fda0e94006c00d001e1bd40bb43a59e7a00b47a28ee91de23bf44d580351f7e2e3c1d28fcf17220cdc7df8b8f171a00c47ba8385092e0a821d2cf51097e186c1c2849707490eb634f88e70cea077a1d4ce1113a6139c26643a59eae0e8e127885104910e6e1638b8e87330e1415042d99c4a38bc5c4898705b21b121cbc98700590e565ca8b450a290e362188818871700b455a4371907209e21afc4d51e7600d2124cfcf04910d56448824511ce0d2e0dc8fc30a8e3f4c7f3424997223efc19b824881db2e3453880ec86933bf477489ab005a0d22147c69f158e19d43638f4503762c2c14743499de212fc30d824a86872b8411043359eae2c2c18bc851049e092217ecb8d0aea3bf4438823d07461a641ba859b01fa258c01a869f0cea3ba47128b890cf620e40168f45161623bc4a382210d9e05740dd8449048a0bf40dc86610a8e239c181c7cb1fcd0a3e09b88ef051d09e67748f51171a00b477882f10c52186c0ec8278841f06ec107419d8d3e239c33a8fc30d9e3f4c7f3819c86031b3c19a42f7800e226a141cefd13562e342ba84d917220cdc7df8fcf016a0a0a0dac1b504790a0e3f08ef1097e3c1c33a8ac70d8e186c14142f18aea1862173c57509b10b2e7e78fe51fce3f747ef87cf1fa6144c39d42c7870a0aa634f8b0b04f3093c13c42758d8e09d2135c1bb04d5083e107813685431a7c585824a8537076432e824f0f3609220dac83112dd06760da819d04890886367822083bf3f0c0fb81df0fb2085e0dd8216851f251c1304283836a23bc1418244833b151c0ce42838f16067213ecefd171a15d434c42798d8e23bc13ac1bb128e09ae09b82619fca083a12dc4d5049719d447782498d8e251c110c1bb1fca085e122820f8a8e06e20fdcf69050507de1b886ca83d70dc47eb41e7914e1b2a0efc8a71fad07767ae8f6e83b33d6c35041cf9eb63dba0e4c58f0d1906fe2c7868a8377405c2a941b9a02e19c20dad0190aa5067680c867083170a6c5c1418384fa2e4202dc05b171505fe35d8b94817b02f435f417d941a122a059c0b31715041e0838b8c82f705cc3d14177912a2e4a0bac7111721059629d8b9282c721945c7415f873209e20a8c75f171500561e48014829302f42b74147937a17420a0c26b1711029e10180a6825b20f45c940f381e60922094c541037d049e10884fc817302e4250410b833a046a079c23d0a95036e46686a701b503be0c18ad0805b3ba401640ed8e0a1e42072cb95168a21da043d019172a2e3c7e7808703b209841a040e3949a267a06ecb95101a1f6a06dc6230df60d7a05dcb891c4a16d434b40b5971a15d477e89ab09b23f3c5c883371f7e40647788341076a021c2d5845100e23cea056c4110a5502161b186f280d326ec460405180a21aa2033c53b1709002e00581b880b71d2c2b440458eea210c0fd8458806b3ba45c68efd0aea15da016cef10681008e3ba8843080d002624480088037019c0118b8f16562e0c5c28a550036203c489851f1721006e5c2806700462e3c5958b830cde006c353880d115e2e4c28c89d50d0e02fc4f580270c3e18bc1fe8147027608340d182ad0e3209d2011cb83005a02f405a819f017634c46de823d17262e140b981e5070a006c353856100ce20340118f750a5a22bc7288f51019a134c37d86fd0dfe00d45b28b5f093e3fb428f8ee917223ef4593883f008a019c5c28023006a147c5c88b271726158424f8b5f16ca006c5c186a7005a134c37f86fb019a198c40688af1a6239442da8453119a0c5c34185491e7a0c7c5808af515fa04fc80b805b0f7621343ca8ac30f55016e5c2851f1722252441f8fbd1dd23fb42968dbd047a166c0b981e5070a3dd42c78f511ba6059c552805b0eba))) (q (q (ReplayFast.packedGroup 6 0x845c88b871716231c469820d1a6214b470881c1102a10040df8e190d36097413e8e271c5e2e245c98b83171a003c05483d7138e050429782a309562c6c590876d00d63f3c00785ab17220cdc5c18b8d17162e245c982e5138e3efc5c38c4d11a20834698852d1c22070440a8401037e386434d825d04fa389c71783e51fda3bf472889870fc20b9c0868c3f170a04d404581831e7600b45628f4500623dd4154410d97122e2c5c982e501522e1c4688c4d041a06c4430885701a62e12035c20d171202a40a08b9317222e344e3847d1f7e23441f28165172212741618b85026a1eb400e850308e2138c21c810d00d612e20b2cefd171a39444c387e105ce3d440a28337189a23441068fed0c3e1e2406c8f7510ae25dc2e98f3b0d3a046c33a84d511de079c0dd81370372151c7f28fcf128d034e5c8849d026a1eb44d182bf0e4100865c5802116d239447ba8b9317062e340078b8b17222e244e38efd1c2234c440a8e190a5a0704200869b07ca389c7178b8711a2350c2e184b716061f8406987c51ba215344048ef31e0e2b1c17881bf04ba09f41738fbf1fda36f40e98f4702ca16ac34f8b0b0cea23bc124416597222e244e38fbf1ea2186c0ec8813049e0922010cb87171a00843d88ad717122e2c5c186251722231c4698b93001e0f5c4e38a5b0a5e0a8c58d8b2117421c4c4cd86130c21045616b8f3a82233d4430d81d9049500865c68b89170e2e2c5c186250006031c5c888c7189a234c1068b93001e11f405483d7138e050425e814f0c7e2e1408887ef022a059424e852f054612ac58d8b210f5a268c5d084dd0042293c2ea8203030223c4502841285832e242e280a908fa09ec086897f080a1e7215fc2bf05810f5e2e385bd09790f565c480a908fa056404c8a4085472344106842f0bb20f1c23e80a914b6056404d81450bc6215c372886081332e240548475013108ce23e832f046609fc2e7838083072e145c48a23172214e405483070bc6215c0c1820309220f5c3a18a8083072e4429c8b89093a060c15142c18582040c27f43d194aa184c070836f06ba04b21e4c39311cd04ee4898a55164a104429d82970dde068c09d8833109e0ef218bcf57062d0ea62e18a7b08690e8e4dd880683bf3d4425f865d0cea133c0ef43898b86139a1a8cfbf07450c365c88539020a29ec1868616863b350c6988b83099e239c32e89610852133214dcfcf1f7e19840ee829b1ea216ac1d14085810a01fa188cfbd03d73f0c0f583510376091442081b884c309140f5826084d7187419840c989ee03241d441339f9e092a047cb91093a16a40b3854d1b76041453d853b0265003e5c98691001e2e4a012ca6f12760e22007c025001e023a060c599095a128a047cb89171e1c9c1a78b851446023a04cc5e310ad00965c5809916d22e1c465881717061acc0078b850a86115c1a7812c801f2e2c04c8b6917063cf45c78efd171a384469888151c3214b40e08401037e37445c38ee90aea00c434986991ea20dd41c2869d170a36f40b38e5112c600d40608b87171a003c5c58b8301321acc526893b170a2da45c78031075e03844658817129a123c23e80250152288c24983bb11e2193c1978381110e0b4c08e81a9025e0e7c3ee81e9063900965c6800f01322e0c5c586b3102e2da44618b8702a222e449d8a4d0386232c2f7877b05de290c0118025006225345c783851ea23cf4698852d1c22070440a84011ca2258c01a84d5170a06fc77486931dfa15d434c83750d3a3fb41888aad005a25847a2865d10263d5c0fd829503ee09ac256836b0eae00e47de8fc303d63f943e38fe11f9e3f4a135c26b1f9e2b82060cb891c4e02a471780c1005a3d141c28f5109aa3d5c4288295075e2e242e2841914461b847f68e1108fa0fb40ac81f51012258432e81fb07761d0c0c9838110e609ac7e78ae086af070c5b48025104225b218ecc590fd90c06208812c85bf19fc37c83568513205c33589cb11ea047206fcb8907ca389c7088d31170620244e987a10b0e1b9c067851681332e3c12f8b8f050e2e3c04c80df095a0dac108875702dd0a1e5c482d714462e120b7c5b7075e11f456a8a03012622d206fcb85171e09446e88d3117062e345c7800f1b7a059c04c83af08fa26745c28129170e0e147a88f3d0a5a38440e08815080206fc77486931dfa15d434c83750d3a3fb47ba8e191c4a38bc7288963006a13544778295018200b47a28f5711ce0354146865d12c22ab40b780cb018a037c47d864f0846109c21281f51542274c71d8e3d05021ebc510828703d2000c27888b30fee243c1ae83630c621d0c056416f971a38947f6837708b60d7441680e102de07dc0dd82450372151c7f28fcf15c1094651182d682df38440ae883f154216cc4e940d59f8a07ac1284099971e097c5c783af070a3dd45c5800f1e7a3bf45c68d310a5a38440e08815080206fc6e88b8717063ba42ba86930d323fb41ba8b85025202642c084ad0b6e2e24712816f1ca20dac6a18aad12c608443ab801708fa36f44b08ef3162600d41b68ad514061c943fb8f450d3e2294195831d08c60f642a8855d161619847de842113c223bc4738675013e03547e181f51f9e355c0f58289051a0c0204ccb8f170a0b7c5c783af170a11f41e485c5144602621e4cdd11a622e0c5c3800f1716) (ReplayFast.packedGroup 6 0x81c5c28135108a1274183806b02ee288c17483330746040c0698013003a08e4137402197122e0c5c6800f17162e1c01084b300c22bbc06f8a85150616e443a8a551226203c48040df972601845c489c7172101865c2802117062e340078b8b170e01845928a85150617040e18a5512262404427866509be27c40558a0101ab11f40a940619dfa384469888151c3214b40e084010d36389c7178b8907ca2e0c5c6800f17162e4c72889870fc206fc12e827d05ce3fb406f80d517062e2c5c9802109660d3c5c8853b00c212141b385250bde06045b481b081ab00b401882f11eea0b940458f3b1e8a0352081cb89041617141838193092227bc49540df81be2e4c5c8853b1f7e018477e8e111a62205470c852d0382100434d8e271c5e2e241f28b83171a2e2c72889870fc206fc12e827d05ce00842598b87066e3f3c08640df97262e0c5c5834f00c22e2401084b3090a037a030c103004201845418a85001e2c945c38b8b17062e345c98a55122624040188287101d040e5c4802100c22e0c5428b8b15062e1c5c6800f08fa02a4080cb25038629544898901109e19940a940d388fa2e4c1a785430a4a1fdc0c084ef04fd018677e8e111a62205470c852d0382100434d8e271c5e2e241f28b83171a003c5c58b931ca2261c3f081bf04ba09f41738fed00c200b417882e501163cec7a280d300623dd406a40d397122e4c5c6800f17160b940458f3b1dfa384469888151c3214b40e084010d36389c71783e51ca2261c3f0802d05e23ba47788b8711a206fc12e827d05ce186c2e28a5b028a205470c8e2f1ca2261c0168f451ea23d5c5c883371a863fb414d835112c228f406989d281ab16ac58588ef0d3e3efc127824881a729ec25b406197262e2c1a78b910a7604d45c388d1041a00842598b8908fa02a41728a2305d217141838a5b0bc6051401788610982065c0698103092204042cf85a509e2130a010cb851706003c5c5802101aa074c0f38b251726013c5c48b8d170e160411f81c314aa244c020880f00c21d2c05b85ef056e2d945af862501c2184c0a0835d06621fac158423f971216e45c984ad05ca08141a7854306ce1fdc09685ef0aa226845b48a031322119405482ea83cf2e245c68b87170a077623e83c302b22e4c2c084ad015216f420a832f0cda2c940278a2301be178c2908a55122605244d888a9101e1e744808a29016e06620e9cb9301aa2e244e38b908237117c1e78b93144614ec4d086f5025903565c48b931706003c5c5811b164a044c06a89b30bea244c5c28a23030727fc16b879c81ab2e1c0078b8b171a2e4c08d81131eea34c42968e110382205420081bf1c321a6c12e827d1c4e38bc5c483e51fda3bf46e88f5101aa003c5c5811b02262e240358b8481ab3ba4143857513562e146de8f3b09b22b140b381d91ca2261c0168ef11e8a186c7ab88ef052a3f3c0c180d515c208847ee8fdf0f9e05742898809112211ba0c1ce1111ce133c7b18f650f9a1974517854505f101ae5c98a2300d5046e5c28b83171a003c5c58b8917260b94698852d1c22070440a8401037e386434d825d04fa389c71783e50116394479d898706ea046c0c181dd17122e4c5c18b8b144600840e941dd805a00c47a285ab16163dd4477869f1f7e19d47f6824883a72e4c1a78b91093a0d9c0bb85ef16d206c6183807e8307384469888151c3214b40e084010d36389c7178b8907ca2e0c5c58b931ca2261c0df825d04fa0b940458f3b06ea2e4429d849d066e3efc0108b871f9e04345c48b8317162e4c5c88a23093a008406f410d9fda0d247ba8b69009a24b42f740df972601ac1b38b690bdd00865c1800f17162e1c010810d01bd050659281c314aa244c3ce880f067e018456180b70662184c15b410d97262e24102804f164a2344106847d01520f0c2de82710b0226444f383d5047e2cb40868b690bbe2b54065801506560c4c1718a150f3904360278b25106e27fc489879c81bf00840078b8b02262c945c38b8917262e0c2e28a5b0a5e0b5c06f89b30bea27fc489879c81bf2e245c58b87001e00842e28a5b0a5e39445c9811305ae3cec0a288d11a863d4406f8e111a62205470c8e271c5e2e241f289870a5a0704200869b023606fc12e827d06ea07640078b8b02263dd47f68dd1170e2e0c06385c30f8a22442a684d5101223bc779829506823d147ab88e701aa0a3432e83611b79037e7e78b851c2234c440a8e191c4e38bc5c483e5130e14b40e084010d362e4c16b8f3b023606fc12e827d06ea3d440ec8f751fda003c6e88b8700d636f40b380df12c219740a08f5703ba23bc14a84cf01aa2b841468443044101ae23e8b93069e150c09685cf02b22aa2010cb8b1a62003c010806b16d22e4419b8efd1c22205470c852d0382100434d8e271c5e2e241f28e51130e1f840df825d04fa2e341738f751f7e2e1c4688d431fda2e4c6e889c702ca171452d852f028a0b5c79d810d0b563f3c1508f45005a047c186841a821b2e4c5c489c7066e39446a18fcf0219059677e87e1171a046c1788f3b04be00b20a0ce111a62205470c8e271c5e2e241f289871ba22e1c0b380df1de60d047a28f471e76097c4b0410d9eea3fb45c98efd1c223d441a4825f1e76046c0ec824b09aa073c3e68a3b0ba63d5c0fa8a7b1e8a1534404811e80d7)) (q (ReplayFast.packedGroup 6 0xc842b9889f0a420d943ab84ad0b6e125c405858d1722086c48981dd13621b344ad804d0fad000618f890b0006244c25681dd00ca205c0c0817900d605bc407847d06da2b5406280010162025c480406581060d741b2806b024e01cc0a7808a800711f41e1804f14aa2e1c5c8884b0b2a129409a89c70a760f8c26480af011a1ed425c8081042215f43ab806515aa22c40cb830901221edc00181230f3a223c20f40df970e2e143bf8b931722165401c87570591022e3f6818d0c8d020e4898a5517260e3c2d08a0313f60cc41f486db0b9501ae1e183630eae2cb424b8a78809b06344564045970a2e3403085751dfa34c42968e110382205420081bf1dd21a4c34c8b83001e29545c38b8b0386004c40b88cb1fda38646e88e5112c626ac26c804d164a36f40b3810700d618b435384530d621bbc7ba80450efe1dec3a5884f106602e44b2837901c21cfc7e7887d167e1cbc41f81990fd21d4436283491f7a16bc2e487e714ca26341854045971a2e2c0098b8717060184035800f0d6218b402681071ba234c46de81670aea3bf42968e110382205420081bf1dd21a4c34c8e5112c626ac26c8817119638643c685ef1f9e22ac5b2808b008a2e1c6e88d311b7a059c7288b931c22205470c800d01be1b1416c824d048e288c05485c508fa082c47880c50105037e5c1800f17162e3403085751dfa34c42968e110382205420081bf1dd21a4c34c8e5112c626ac26c8f51170e004c465806b0c5a205c2f78b65009a041c3c688ab01161a74353890b08a61ac47ba8fed005a3bc430d88ef052a03cc4738f571e8a3cec5c988a5026a22ac5c381c30dde041c4898b2514aa037c1ae81030386205c4658af5109e068405b87530bfa0b5c08c8a9d0f05040e1bc837d12b61fb436d8743014a035206fcb930a762da47ba8b5f16ca11f47a88b87119604b40bc85cf0bbe178c00083b112023cec3a98f45042a3d5c1e440459f7a3d4434e8f751fda2e4c5c6810308fa244c52a8b93108601142b682ff14ca06b4307883f124222a4309898306ba0dbc06f410384960d2426a82d9006a288c08a406b809a2e1c5c58b8d1706070c0098817001e11f4081877b00d62da43bc80b90cca0bcc080406b9716004c007804d170e2e345c180610386040c3bd884f1f9e2c944b28ee91dfa34c42968e11038220542008e5112c626ac70c8dd11b7a059c010802d1de2186c2ba81bf0d261a6426c84bf020e3fb47ba806b11de2b8414a86cf044206ec19b82451f7a0d2a083cb5f0bed040e0308ee91dfa34c42968e11038220542008e5112c626ac5c38e191ba22e0c5c68dbd02ce00840168ef10c3615d40df86930d32136425f8b8b0026205c4658fed0bde2da45b28b5f1eea23bc14a806b01e70c4419b8fcf068501ae7ba80611a622e1c70888151c3237446de8167004200b47a88b93001e01ac79d838511ce3d5c7a3896104a22ab2035cf511ba22e1c7a28f57063a239c1c98de6809b2e3403085751dfa34c42968e110382205420081bf1dd21a4c34c8e5112c626ac26c8b8717162e0c0098fed1726003c70c8dd117223efc026862d08a61ac47ba8dbd02ce03cc3bf877b0e9616bc4198107066e00347e783490d8a0b645488a2308fa01aa079cdd11a622e1c5c1804d1b7a059c030800f17162e343588f750c5a3efc5c885751dfa14b470881c1102a10040df8ee90d261a647288963135613647a88013102e232c7f68b931c321e342f78fcf115622e45b283370692022c16c869d013a0d7c125404d9a862e2c7df8b8d00c215d477e8d310a5a38440e08815080206fc77486930d3239444b189ab09b23d445c380131fda38646e88dbd02ce00840168ef1097e186c12780f302063dd4026810903ae0922081cfbf049e23bc12440f397262e4429d8b8701e61dfc09640f3970e3efc1278b83102e232c7f685ef16d23dd4477824881bf173c09640d3964a1562045cb870aca0e4c56b864c80c32e145c18b8b08fa2e4c1a78013102e2e1c4658543025a06440c081790b9e17bc2ef8b69018a178c50188fb06e61c92010cd430d8a03cc6ac8d57020a22fc2a2401397122e0c5c6800f17162e1c01088231042004c0278b07120201840a485b9065e24da009c01317062e345c58021170e022c410882300822402045cb850042081c5c5801317062e340078b931042208c5c38b8914462c940e1891312021bbc42780bd065e08cc160406b864a09fa009cefd1c2234c440a8e190a5a0704200869b17062e340078b8b1726389c5c483e5004201ac3f081bf04ba09f41738821104631547f68b8717223efc009802d03860bc44278fcf066e022c2d5801d1eea0aa47a28f3b013a2e12045cb9117062e340078b8b0042004c19b882310423f3c6988e111726389c5c483e500d63ba4778802d1f7e3bf440a8e190a5a0704200869b0fc206fc12e827d05ce31541038fed1ea212fc30d8279108a093c7ba827b0d8e0e8c0dd8d43026e06e42a38fe5128e204c4b08b8517120b941f28e271c22022c7288f3b13a63d1425b8f5714f628f4428406b902a386471789871ca10186480891d0291004e5c18b8d001e2e2c0108821104631545c48013136600745c28b93069e2e440bb8a23036100763598a490ecd004e5c480a917062e340078b8b08fa2e445c98539069e0084410882318aa) (ReplayFast.packedGroup 6 0x86c0008089171d08865c1810317162e140c181fd171a2e1c0b98561015a2e3c5c28089170d07fe05485c508fd02b648981ff015a086a0c1c18317062e245c2876f00020944282418397060d645c4847d170a2e2c0818b950abe060c2af83590189060e5c78b25122626cc511818306f212cc3fb41d78cc2075a10dcb9507c2034a10bca2307761bd2107c3bb029a0b8447d825700ae069417d41fd972a0d642af80cb0fee2e3c25981fc83ff2e540fecb2513ad07b637a849d02ee14ec09a85a90fee064c14e871d09b6129a056c4b3015a0a5a013cb951366009c3d341e7970a2e1c0f28d311b7a08f46e98167154a0b7472841dd971202a41ac847d065a157c2e2803304f61912065c48106b2157c0624089875e11f42b080c5011212c439e40c586ee1fdc06280cb11f5075e084810711de0a541d241d38b0e1ada0e8cc6b0bd1072e1db87e2835b041c084867511de251c36782cb041d067e5c78b250b75066e0868661042d0666477829515c208820cac1b90a8e25d4181418d88f226da047cd311ba2023a0bac14f09de1072047c08f022105be7a2824f023609d20b4c35903fd045608a8198824734c45c18f631eca1f342e98a2f0a8a048a0b1cf070291056e1ed83d909a100ae7e78fbf005616ac1544155971e213c3b841538ada0d220a4cac5051d009e5c188af004d051e5c18a4d115e2e3c33789af01fe2e141f182a682832e0c5c7824107c62e12076c0cd01d9045633782b50229049e6a18110808301040e18747062a28244804103878616dc5c984ad02822e0c08181270b6e2e4c1e1899301bd05063d98b90827734c47a3896113a636f42c3413997121a04429841681bf2e3c33780de824f0f0c1b48b928247170c118411b9ea20e143e84119832217ba08ac90d04d9044669888151706066c5528d591aae04143878544821f0cdc7de405b9716238402d410d8cc21d22084c3851615041e1c2869e82072e4c5c2863b000205cc1f58657033e12b41d58365057201bc2b080ad0a3e0d745c68b8302062e4c256836a82072e3c4898a55052e0a144ed8b8f1226013c2a740f391c6267a06fcb8f009e058a044c6f501122cb2010c42d0d3a3efc5c8833712920082028c01900a102ae0558146819319f41b0406f80de2e4428f8b8481633efc1d68b9081232e2446581c3012100a67748ef10c1a12fc7a883490222092c0e88b1309aa389401440af930e0e2a004c5610b7e0022039cf3d1e8a2e5403982a116d23dd204ec35d1276115204bc3b907d2280a039cf3d1e8a1a7c5c7807300623dd41634091971206544708753081502365c783af0b520fdc1298196811729ac4e288fe810738446a181cb1c3238947178b891a6214b40e08401170618ac2ed83890b0d00167088d43039638647178d310106261c2e68005144229ec2c34083839638646988b831c5e261c2e6828102d102060e081be80e73d447a2861b062d01be5c98b9100022e1424e855f06b21fda035c49d0abe0d643fb4065878e26cc2ff406192f625c4521404d94be29a435982bb05aa231c18f404590362362007c385001e2e3a014ce110f9a28ec007874e80432b1412d40139c2234c40b38aa101922e0a007c28107f62242000c0010d222e4a006c3671725001e5c4820d11a211f405485e3148900060078b8d170e2e0c5c58b930026232c03081c3000226cc1f08031000e12b40068b2500821bbc3a58901113a068405b875316ca0854014858107720bb4055802106c61d5c0fe86f48053041c59289b314aa0adc3f58140801b2e145c68b8707c22e4c5c888a10e96232c4808753042a06842568a550386205c1f18175001a046c176840b0156058415c83e10e9626cc465886d054a02345b28b5f02fa1e741848abd0bc600a2003cb83170e2e345c580130002003c1f08b451366070c40b88cb1726034c5c8849d000e18b435380db0d1229c416f87990ea22e14426853b02aa056c28489a90429001e0078b8b00262e1c5c68b83038600041f080d3000d00865c28b930fee280c1f489fa800f2e145c680610aea3bf4698852d1c22070440a8401037e3ba434986991ca2258c4d584d917062e1c5c58001001e2e4419b8b931f7e00c47ba8fed1c3237446de8167004200b40b28007013a2ab44b08f470799001e5c883371f7e00c47ba85ab1e763d147e782a080070fa4263400197062e340078b8b008a0f0c5c9804f00c229540098b8700021dfc3bd80df164a244c08384ad0b6e000c2db84ad020e244c5928b850ef62e3423e83c3009e29540e188170d66036435588930642227c2e085210dde0d943ab8497114207b444488370b1a04ec1de889b168616444d48ac30aa21574003400380062da45b28aff10fa27b4026835d06ca0d8c3ab849710161634407879d077a16443a58ac3015a07b42a8855d05ed01365c28b93009e295401c88f90b42280c4fd810f07d20a4a001c10712262c945c2877f009e29540e1881711962e4c2f388c3091e000c1ae836506c601ac24b812700e6203c3f686ef06fa20da001cb93095a244c5928b850786013c52a892d0b42020c1b7806f12761b6c53686ad02c603540c6837d0b0204e2000cb85170e232c40b85ef15fe2bdc5af8b6516d221b45c683c31726013c52a800115fe2bdc5af8b6516d211f41e18b93009e295440b88cb01b2)))) (q (q (ReplayFast.packedGroup 6 0x1dec3a9813d042a026410f40899b7a374469881671ea214b440a859b037e3cec5c78b8d0aea3bf45c58103172a3ba4728808904aa350c34c8375022211ac4b180350692076412584d51ec63d943e68123145e151453d8230813305840be406d80a22e4424e8b850a76229409a85a90a1a07b43a1888c801701445c883371f9e040c5ca8b8b1fda030c0358b8d0aea3bf40378fbf1eea3ba46988b8301322e3c79d80e500a201bc5c18099171e19bc0818b951656295479d8b91093a0cdc7e78b8b1fda01ac5c680c30aea3bf47df8f751dd234c42d589b313020a7c22387e9170a14ec28f8dd1102a0e3400586930d320dd4728806d12c6350c01a82a11e8a00b40c4854d020a29ec30b40e59ea2006c6e88815071a002c72880890d26258c6a18699006a0dd40ec8349049613547b18f650f9a28ec0fa81890752153204ccb8904a22e12036c80d067a29c4316844f13d626a448e89390bad00ae5c5806b171a2e0c06181c302062e54028806f170a00ac0368b891196026c0358b8d0aea3bf47748d310a5a048440a859b037e040c5c5805100de030c5c2802b00da22dc349869908fa2e4419b8fcf1f7e3dd41d78fed133a39444b180d713560dc2036c47d171a2e0c0e18b95101a22bc05485c500da232c4f9809b119604645c8853b093a0ebc4bf85d50c9e116c26d815a80db2e0c5ca806d0b8a2e4424e840f0bf602a423e83af0c9e108c21388a505ca12744068585132e02642b9820d059a11a408c839a80db2e0c5c7866f172a2cac2e280a908fa2e340e1880d115e16144cb80d90d56227c34380bf0ef617bc106888304e20264036409b971e19bc595880d132e17bc355877b0d0d01b607d8145055a01b409e81970e9a0f1c04d402b80a22e445c2853b093a0cdc7e78d310a5a048440a859b037e030c0358b8d0aea3bf40818b95171601bc4068b831f7e3dd477480ed170a34c42968121102a166c0df8dd1018601ac5c685751dfa040c5ca8b8b00a201bc4068b911dd22e0c6de81671ca2161412a8d430d32044423589631356136401583e51446261c7178e2701ca05ac5c740ed97121af445b80e511961a4c5c78f3d02321a6420783750b5e22ec46a8fed01da350c04780bb135605247838ef1107239420b5c3bb03d900ae7748efd13562e4419b8fcf171a15d47df8f751de23c1c0b5802d172a20344cb80d9172214ec24e8f7500563d1479e813508fa0ebc0ab845a82d72e3c79d85ab1fda05220abc3e9100100ae7748efd13563bc401683b517220cdc7f6802a824301445c8851f1709030e5c38b8500a2147c5c8406b80a22e440358b84811314645c1866f1656295440686a7089e17843bd86ed0aae2162032c55f093a1fda028c0891e76040c5ca8b8b0306019406a80c3171a15d47748d310a5a36f411e859b037e384420086931dfa1a641ba8b85000239444b18b8f1fda38647ba851f1f7a3f3c7a8803503b219d40908fdd1fbe1f3c2888abb0a2619f444884d511de251c36781bb048a06e42a38fe71fa63f0c4738f571e8a014401641218692092c26a8a3b001e01464c38e2f1c4a053417081ff00a210e2014cf5103b219d436781bb00521f3c1aa40d5971e2c945c18a551226203c00d866f0a322e1c3a3868681872e0c0448b8f14aa244c5c280bd865a157c1ac87f7095e12c42f18667031a173c02c8499138609ac3004089875e040c5ca8b8b00ca205c0c18d310a5a36f411e859b037e2e147748b8308fa26741108b8d1dfa15d40448b2700362e1c46581c30e8e035c23586930d32055c52a89130cde213c47980d51f9e10ac05480a5017626ac26c81211706295433788f3122622bc49080c313da18842e089c9105602f2090ce5110723fb423e83af1eea0d247de849d0a7622940f68743024205d42ea41579e7a2e2c23e8183075e2674044801b01ae040c1108b8d1fda15d477e83851ea234c42968dbd047a166c0df8b851eea3ba40ab8b8502062e2c11081830112006c7f68dbd1a62374423e83af133a2e0c7ee8fdf066e1f3c4908abb1f9e3ef428b80cd1a86394479e83851eea094417e4157807a22dc34980bb0d3200d41ba84d50d3a3f3c0cc8975005a20e472840d79b7a34c46e88167170e08f45c28111154a350c0668544807b1434094847d075e26742e28a2301520b940ac821702ae1ffc10e85e30e8600f40cb8439028a04bc13b82cd01ae07cc285816a81132e141108089000105b6286817302da22941878381032506de7ee84d710e614c40f082cf03aa035c27184e1036d08860658b8480ab2e1c7ee8fdf09ae21cc2878055073a11ca02dc4950172016a0fbcb1f1592120a0a7c1f71fda147c0dd8fbd1f860982032c1831716040c5ca8b8317120884457880d164e006c5c38065171a070c1198b8f02aa19bc3bd8a850e8223a4156814f0b8a09ca119c183170a2e241dd83af015211f42e28a2302b223c413d874307022492032c22102062e545c48b8300ca060c3ad8b8880cb2e3c0328770844308840c18b8502062e541058b8284431dbc000420b971217fc3ad8a23065a0f1c2e7820b171e0e0459289130581078e7088b85170e07946de8d311ba6059c5508b8313a6004c71d8e3d1a86233406d871f051607840ea41af91fa0a440f18535035d060e0c18b851716040c5ca8b8303fa2e3411081c30082) (q (ReplayFast.packedGroup 6 0x1bc5c58005040a2e0c5ca820716d2271401e86b3149a281452140519726002c10982110cae05cc5c24005801600145c98757170a01165c984ad0c760eac000403f9726032c5c24025821223bc7e78661021a2b841c280711f7a0672002cfcf17062e2c037805100da2e3401281c304363cf40058207172a36f47288001170a2e4c1448b8f00a6389401f8005005a3d146a18d310a5a38440e0823d0802258c01a8ee91dfa020412a85750d320dd428f8fbd1fda2d940fb8f750732008c7ee8fdf10861dd44b08abb0a22100c0e9403f91962e345a286a70d121f943168a71008a08dc18d813f062a1f24053402597262e2c03680010ac22e140b981e5171a15d477e8d310a5a38440408ee91ca2095434c81c11ba606d420089631356136470c80511eea01bc0058b83015a2e3c79e8035020e36f40b382dd005a3d1408488ef052a3fb428f8fbd00a63894012800b171601b40008b85170601bc0288173171a15840568b8f00a6389479e8e111a6214b46e981b51c3239440f28dbd02ce0b740168f45038210044b180350aea3bf40408ee904aa1a644d584d9172a2d141038689007e078c4b040259a86004c01240538402085c029406d80a22e2c0378b9303fa2e12028c05102860002029cb9302e60eac11d820f025901465c2806f00a22e4c0658b8480a32e3c4898b8314aa02f45c9404d972a29544d98b251226217401e86ab026100fe7ba8fed1f9e008a01ecb9503a217c2012c9610335002e0058b9280473cf41c281d68017040c5c5802300de01440058b83172a2da4359880d132d008e0288b831716002c08180230d662e545b4880d132d008e0288103172a2e2c0058b691706013440b88cb007e2e340e185ef0ef60bbc029803f171a15d477e8ee91a6214b4708808103822e0c028800b1716040c5ca804d1b7a08f420086930d322e140008e5112c626ac26c86731ea20e1434e88170d662da446181f7127629340e188cb0bde1dec1778a4300463fb423e80251f9e00f428f8e251f7a0014778802d0c36093c36381bb026e06e42a38fe5128e046c7a28f3d01721674055810080a72e3c2d1844a807f2e2c0818b95009a205c0058b69170a2e0c35980511196115c1ac80530a1a0d645c2855f065a022c7748d310a5a384404081c1170601440058b8b02062e540268dbd047a100434980250ce61d6c04186051c4a0cb42af8fcf075e0e145c2812906b211f440b8b690d66232c22b8f511a8607dc52685751276070c7f6896b1f7a39440a888c30bde00143bd8ef105de1834314806114861a74443896900460474036839f1e7a2b1426a824f0d8e06ec09b81b90a8e3f944a3811b1e8a2c4c556805d00121eec1e981af083a274c2c38d591aae1b5c01f81a90fad022e24c88fb0fed014e5c7844b122607bc19c866516521bba026c08b170a2e0c0818b95171601440058053009a082a045c76f000101365ca8a4d171e26ec0cf844b0cca2c943598b6901162da45c786b30896199441083ff10ce29344dd819f122607dc1fc89f5110e0c8c3a5850715860132045c7790bd2250c03dc9f710cd014e0ee8b831716002c0818b95170a00c41054025970a01440058b8b02062e545c1808b017e2e545b48627102e02645c786730d661c241ac802506b21434254855f065a014c02c80eb11f62454169812f00f6096205fcb8d06ad022e0288b8b00162e0c3138b8502062e545b48357171a022c5c18b8b0016040c5ca8051170a2e241dd812906ae2e341ac86b316d2121c468862708121d6c172855f144629ac4b98941064610fc40e848f0f1217142d686850da61bdc02f838306fe0ca40af85e303260964139860109d206ac095408b971e112c33286e9017e022c10540b183d21fb2012cb69102e207449d80250a3a02dc18080e281332e544dd86c10b3901ae34e833480d32e1c17085c5098901465c38b8b00a2006c081800b17062e540188b8d0e5622045c48673172205a45c24051970a2e0c5c38b8b0016040c5ca8051102e1cac037856116d202640358b8d0aea3bf47748d310a5a2e1c6e981b50b3606fc70884010d261a645c2800b00a239444b189ab09b201bc5c581030ce6002400f847d127607947a88b83172a1cac70c85611f9e2da41c283af025200f44ce869d036e38940b68fbd1fda0224778802d0c36093c36381bb026e06e42a38fe5128e046c4098f4512c23cf40348d431b7a004a04ccb8f089615ec48986650baa2ca43bc40899ca234c416e855480d72e1c5c5800b02062e54028872b110238945c2801f00ba2da4243806f0ce60cb40f28f511dd234c42968dd3036a166c0df8e1108021a4c70c85611f9e0d6400483c10eb219541e98e511276258c3028dbd02ce2a8403682dd171e3cf47788385025226741ba8125036e06bc0b6869d09aa274c7f6806a80db15ec22086ac80d72ba47de816e80a31dbc5c3402b971a15d477e8d310a5a2054334869906ea37441c68963006a3ba44d58e2717123d440378b830cde29547df8b9101fe36f40b381111c5e2544778802d0c363d144778f5703be02c44b08f631eca1f342e98a2f0a8a29ec114400b82062e545c5802b1fda2d7c5b2806b171a2e0c061805100de3efc5c88f751f9e0cdc005806d170a147c0448b8f0cde2e545958a551196070c40688af07c20e544d988590c2a) (ReplayFast.packedGroup 6 0x6fc7748e5104aa1a6445b8963135613647f68fcf1eea014c7a88009171a15d477e8d310a5a00145c5801b102a166c0df8ee91ca2095434c88b712c626ac26c83850d3a2e545c18b87163a0ebc0058b8901b222bc121877f00963fb45c98fcf1eea015437a807500a214ec4ce80d710723bc4016861b006e25d4115882880ab2e2c002801b170e2e0c4578b8904861dfc5ca800b040e179c5af80b300122e342ba8efd1a6214b440a859b037e3ba472882550d3222dc4b189ab09b23fb45c98fcf163a3dd409689b9082214ec4cf8fbd034e0acc06b870d0e1620e40a9405397223efc19b83491072267406b4021971e3cec06a8a550cde2cac0c5884f0042045c42c4051972a00145938b831716006c5c38b1d075e22bc00582070bce2d7c5c480b300122e342ba8efd1a6214b440a859b037e3ba472882550d3222dc4b189ab09b23fb47e78f751f7a267406b883906923f7c42189210566214c27a870b030a0822026ca55022901265c38dd300d900fe7128b891a622e0c421815d0b1500f629d849d099100de477829503d6043c0cc40339276038a00cc8ef052a3ef400c81eb019e25d442a839680132e140048071001500260048b9306b20192004c00900662e540028b8b0a322e0c0058207172214140268b9316d2032a019cb930f3e00245c8891300662e4c5c18a55017900ce0028b831716006c5c38b1d0c762e52014c42d04b500260048b9280333ef45c8883f026500265c2863b0011003e7a8838509a900261ac80050016081c0048b8b001e1ca42af88f8801f001400d8b87172a00145c18b1c80132e3c0658b84800b2e4c3488b931716002c03780190002001400789bb17062e345c2817316d207dc359893b040e15840a1857b1186175420886ad06fa014401e4005972600145c58009119600645c68b83038601bc0078b6903ee1acc49d8001149a002c10388c30bde1dec3e187a905de290c5308051007a0c641be8ac30c7218c45448a950bb1002600c8143000100160028b8f070a3d4479e80191ba600040a18e111a6214b40da8e1917162e140f28b8d075e11f44ce80691c4a02240168f451eae1cac72885610066258432e81fb1dd23bf40e0840112c626ac778861b0aea0204349869906ea1a7408d8295025200240db80288067006400081e5001e2da45c186b300de2e3449d8a4d01c238440058d311b7a059c0098aa11a86274c3848e3b0faa2a5c1138411006d00a600c800100a2053a00cc00f00de002c1038b9300322e2c5c283590c6e2e4c1ac81130966157c3fb401997062e2c0078b690d6600640058207007e00140378b93090e2e3c196855f0eb62e24465877310fe17bc014877b05de0d6401e84990066171c4bf804911f601f42fd403f801e2e2c5c1806f00322e3c002800b16d21acc10385e71156070c49d81f717262934196855f0eb62e2446587730bde00a43bd82ef007a126c03085c7167e0df420388870cee2b0c08e89570db60bca00ccb93170e0174243806f0032244c0078b83149a002c1038567170a05cc5c5835900520ce4208832d0f01006600c8b9280530844109857f11b50066698852d1c2207045c38dd3036a100472889631c3236f40b38b8503ca0b747748ef11e7a04945c1800f00161cac0028b8f01021a4c302837500de00647128aa10eb22e1c39581291ca200645c48fed06b22e1c2b38ee911460e444e1857f1f7a1f544e98ae91e8a0d641d78b870ace017424383851ea200241e9899d00aa3f3c0354019970e017417084f904ca0282007cb9300de2e0c0078b8d0032295448980bd170900660078b8d171e00fa007c00b001e1d5c0228b84801f3fb47e785751a6214b470880811dd2394412a80831dfa1a6400080050d223d440e0806f00162e0c5c2851f02e63ef46de823d1c3210044b189ab09b200a4045800f00de002c0028e51010600047e78b851c2234c46de823d1c3214b40e0840112c615d40408ee904aa3bf434c89ab09b2022c4898b8314aa00a428f8fbd02e63fb423e85610d223d4406283af070a014c4ce835d0d3a3894717805b09aa05944c38e3b050216cc11282270161003e79d803503b2003c0b98561040608040a682e1037a24fc37a825700ae0264096400f9c4a38bc1e8801909aa073c00780ae80333dd4037824b1fba3f7c3e789e90a26224400c805a813306940ed405b9eea19d45c18a55171600040028143119639447a8806f1c22002c10388ef0496251c7ee8fdf10861dd43e789210d9e144c2cb87af0376261c122802d0372151c7f38fd31f86239c7ab813b1a861a9c229862d0e5e016c3aa8b65142d022e28f8fbd1fda050c23e8f751ea22e3c79e83af070a014c4ce80350d3a1354712867511de092c717894712421b3c3d781bb130e0914016819480533ba477e852d1c22070411e840112c626ac70c851f1f7a07947f681431eea3d446e9801f02ce0b747788165005a12fc1a4861b0cea3f747ef88ef0a222aec4a3867d0d9e06ec12281b90a8e3f9c7e98fc312ea132c01489611eae274c7a28aa11e76014c712408380de2e0c04181f9122602f45c24083971e00fa036c1e50db90016005806f171600140368b890ce62e140388051000101c61e58b9280db2e0c0028b8b001608145ca8031171a01b45c9855f06ba08045c282030fee12bc1d0406d8016))) (q (q (ReplayFast.packedGroup 6 0x2d14007813917161af42da8d310a5a38940e48009171a15d477e8ee91706394412a869900221a9c6a1801906ea136479e89ab009a258c2e187c501fa03bc2cd4019970a2e0c5c580110d4e350c5c4800f172a3fb47288fcf00122e34001800500822e4424e83371f7e1af42da8e251dfa3ba4698852d0a76147c207808f102a235471788390b3622dc3158ef1005a26ac1da8073075e15cc09a8156802b2e3c2828a55072a2e445c989810966019c11a822f099100460048b8d000a2e240078b83172a2e2c001804117221af40058207168a04e416888af088a090c5c2877b0efe16bc41987a50c821ee45038570801f2e4c0048b8d0aea3bf47748005171216d4698852d1c4a07245c38dd3036a166c45b86930d3236f40b38b8503ca2a9405d89ab09b2394441c801102f62e0c0018b8b17123fb435786ab001200b47748ef1076a041c5c68b9500623dd40028b911f7a07dc06980dd1e7a2d947a281091f9e008c125800f12c100465c38b8502f63ba40048efd1a6214b45c38dd3036a166c45b80051b7a059c5c281e5154a02ec4d58e51107200b477883b51716000c5c48b95168a009c79e8f4502122e342ba85b51c4a0724349869909b2041c5c180311eea23bc14a8fed01662e447de81f703d604344b0800f1f9e0e62007cb8900062e2c0048b8d000a2e0c3ba803f1a86033406d883e80072e140018b830016001400780110d222e4a008cb8f14aa15e42bf80df009e2e443f98135099214ec5c9400f8006003c1d985b7172612b40f8400f8016000c5c18b8b0766001400d8b87163a2e4c23e85b70eae084456a8a030022024c00a4003800603440638b95171600245c68b83000a006c5c381c3115e002c10380191f9e00145c5801b170e000c5ca8b83001e0cdc58e8b93075e11f44ce825100122e342ba8efd1a6214b40028b8b003620542cd81bf1dd2394412a8699172a2e0c5c38b1d1eea3d445c488b712c6035c7f689ab10721364778802d097e0d2430d8fbf0332039c4ba4019971e3cec52a866f165608d4117801917220cdc7288b1d17263dd429d849d09920c4c3f9880f078e213c4df81a10e7227ac2c18fed1a862e24015847d0406052a00cc0b702a9003e7e780051716006c5c380030f422e54698852d102a166c0df8009171a2e0c6e885751dfa3ba45c88fbd0f9e36f45c98fed02ce2a9423586930d32394458e89631eea26ac26c834904a220e2001cb95000a2e0c5c58009171a002c001835d1726003c00c8021172214ec09680770b9e11f40ac85e3013900660048b8d0aea3bf4698852d000a2e2c00d88150b3606fc7748e5104aa1a64001800f1e760dd47f68b931f9e2e545c18b87163a3dd46e88b89116e03544b18b911f7e0cdc29d83491b7a012c41c81670d4e049a007c00f17160d745ca80051706006c5c38b1d0f7e0ebc1c28009171a3fb45c989391f9e15d477e8d310a5a20542cd81bf1dd2394412a86991eea070c7a888af1712389445b824312c61dec3bf874b135604b433184d9082214ec23e894b0d3a2e447de89b9038e2c9c4ce80d7107238bc778802d0692186c4908019109e27b2001cfcf00122e342ba8efd1a6214b40028b8b003620542cd81bf1dd2394412a8699172a2e0c5c38b1d1eea37447a8800b00062e4c014800f000500a65c78f3b06ea00845c88fbf066e11f40148b83001600140048b8d171600845c8853b171e2cac33785c500362e1c0e182631196099c134809b005e2e2c465800517062e3c33788af0016036401b87f0805f012c35386ab112603d401780fb0d0e017c3a9840d012a16bc35c85cf00c500a61c68963006a076401486a71a863fb41a4824b09aa1f342168a3b03ea170c1bd4029800a2e0c3378a55172a2e2c00d8b87163a3dd47a888af01fe3fb4014404b800a2e0c5c7866f171622bc0058243006f27543bf81b280432e3c00d8b8703861dc40aa820304020f1c54287410dea068c09686950e85003e0028b8b00362e1c5ca8b9317062c7412840039f9e00245c685751dfa34c429680051716006c40a859b037e3ba472882550d322e545c18b87163a3dd47a88b89116e258c7f689ab09b211f40258f5100122e342ba8efd1a6214b40028b8b003620542cd81bf1dd2394412a8699116e258c4d584d9070a1a745ca8b83170e2c741d780211fda2e4c7e78f7508b6000c0108b95000a2e0c5c5801b170e2c740048b8d17120ebc22d8f510aea3bf4698852d102a166c0df8ee91ca2095434c88b712c626ac26c83850d3a3fb47e78f750386002c1038747164e003c35585c10dde267406b88391de200b430d803712ea213c1ef87f51392226a007cb8300422e540028b8b00362e1c58e8009171a2e245c983af08b63d442ba8efd1a6214b440a859b037e3ba472882550d3222dc4b189ab09b20e1434e8fed1f9e3dd4457824300a214ec24e89a9133a035c41c8ef1005a186c01b897507d203c2001cb911f7e14ec19b824b001e00d40018f3c80973cec06a803517223efc0ec83370692092c41c84d50f9a035a010c009171a15d477e8d310a5a00145c5801b102a166c0df8ee91ca2095434c88b712c626ac26c8b95170e2e0c5c48fed1f9e2c747ba81c31ea222bc005820701b2090c3bd847d00422e540028b831716006c5c38b1d075e00245c685751dfa34c429688150b36) (ReplayFast.packedGroup 6 0xd4c1a6849680132e1c5c98561000a000c256843b030e063c0514007800600140038009170e2e4c348834f003201145c240099726000c002804702e62e12003cb8b000a2e24004800b000a00245c98b83115e000c2918b89040a006c5c384ad0b7224dc1e18691001a0cac003831e8017050c00083c30bfd001e4f380068013050c5c28005171208140028b93095a2e242dc8b8300122e3c00082ab057a000c2a1866f170e0d3c3fb812d13420b1458e8a0314ae1e12004cb85000a21a40014005970a005c5ca8b8b000a2da40018b93069e1134000855f002900165c28017172a01bc0028b8f164a00244d9800b1726000c0078b8d0a8612cc10c400b8bb217ac103800b000a005c5ca806f171e00245c5882310422e0c52486b3171e26cc0cf83ff00f5003e00b800317260d3c00784b30866150c10c8000801f005c5ca806f000a2e3c5928009171626cc5c185d90bd6081c4108823003a002e0048005171e005c5ca806f164a2e2c4d9883500062e4c5c4800b0002157c00a400b97260d3c0a682e102e21ccc07c40059726003c00b8001000a008c0a14005802e003c000800505b60eec49f8b84800b003c00b80011a6214b46e981b51c220704728835b0802258c13e80111a863bf4001846700de2e2c0048fcf172a2e24712866b0ce626cc7f68f751e7a0dd45c28dbd07de079c0f2801f0216004c0e2811f1e8a023403c8fbd0016041400240119a6214b400b8e110382003c0008dd3036a3bf45c68e5106b609f400882db077624fc5c240119a6214b400b8e110382374c0da84011ca2258c5c18b8b1c32158403780091f9e2e540018b891c4a2d1440b866b0ce6036c3448e2f063620744d98fed1eea0fcc5c28dbd07de078c79e8543003e012454b89e906ea14041d38b031f7a1f84008400f970a00840118b890006003c51183bb0e860eec01d4023802e01bc5c58009172a2e0c1444021970a000c4768b86802f2e14001801700422e445c9849d069e05dc24281b0804300840048505170500860018b93002e0d3c07b401797262e0c5c58b95101a00240018729069e2e4c58e8b870ac223e2008cef302c5003e18281ca800b3cf45c781ad055219847ee80051fbd00265c9800f172a000c5c1800900de2c74008800300122e0c0078b9500de2c741a78b8b101a22bc4658017170900465c48023170900260078b95001200840088b95001e00240108b8900062e0c58e8b8500470d3c23e8543025a06040bc85cf02b201fa010c003069e0064000844d170900665c588171196000c1a78b83163a22bc5c280178a8604b43bf818102f21ad4042400980060d3c00780090abe0064001855f069e2e545928b83002e00545c240199712171405485ff064e0f142c48b84802f2e545c5881713761acc5b48773077d00561a785430fee04b425884af0b9e2aa2008c143000100265c78003172a00440048b8a802300440078b95002a00040a18b8b102e232c5c98003170a150c1f78b8f170611f423383af00f20d3c22e899d091e11ec0cb4015971e003c5ca800317062e2c4ca8b1d01b223241a78b9280232e3c5ca8003002200245c54011971e003c5ca8b8b17261d6c5c488cb102e121c196800317061c9c2af83470bde1df43bd877f170a150c46b83f5096203a435982ef091e1d8c4bf80a5013e23ec02c80430531003e0018b87170a2e4c2b0849e80172e145c3801f07de065a004cb6904be2e4a002cabb0191000e005800f040a2e4c5ca8003000a002c5c18b8500122e3c2828a551722260411a822f007900265c58b8500122e345c18003172a00c4128800f800a000c5c5800f0d7a2e1c5c18b93002214145c8817b1709003e00a8b830012000c0078005002214145c485b51a6214b471281c90016005c5c9800317060014008850517222e3c00789b30281005e7ba8fed171a15d477e8ee90a5a394440a8255039a1a641418016802b2e4c0018b83000a00442828b91001e2e2c359814680232e4c5c28009171a00547f6893b1eea24e41ae8b8b17122e0c001800f0022232c00285b51a6214b471281c9115e002c1038ee9095a0eac3fb88150b3622dc0e686930c0a006429d803902ee1d1408c8e51089e090c6a186ab0b82024401084ad07660d74020838709d61c7455e4021811e20e405a8aff104e17f200cc009171a00145c4801506ba2e0c5c5800f0016004449d88cb115e081c00c81910d6a0db200cc00f170600245c68b8b000600440028b89119600540058d310a5a16d41ae84ad075620540e685751dd238940e4859b116e1a4c3028efd135613645c88fbd0082081c1d980191ca237443fb8fed12763dd401085c301b61f141e88d431e7a36f400b8035089200b44b08f45004900867ba8ee9107e005c778802d076a021c04b80f0802b00245c6800f0022002c00a853b004226d4458402180122e340028b891706002c1038b8b0006003c0088015095a0ecc2c987f902721af429d88cb115e19043ab8745105e088a00ac00f095a2e2c5c48b8300122e3400180111196001435e83b3115e002c1038b91008200643ab8b8d002a104425a87450d6a088c320401990a61a041574011801e12b400883b30b6e07c200ac03301e50046005800f170e2e142bf87570755003e5c48003170600140058207172a00545c9800b040e00140018b89172a)) (q (ReplayFast.packedGroup 2 0x2e14465822d170d002e2408344800300145c98009000e000c17a8b83001600045c38b1c801700140018b93008e05cc5c24009800e002419d8b8880132e2c0058b85000a000c43480010012001c5c982f5095a2e0c51c877f09f610ec1a9834d095a1924276817e80172e145c98561000a001c00184ad1076) (ReplayFast.packedGroup 1 0x200145c98b890182001a000c003000a001c000800b00122e0c5c5881716d22e4c25689230bde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000010000000000004000080088000000420000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000010000000000004000080088000000420000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000010000000000004000080088000000420000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 58, 87, 91, 103, 122, 172, 205, 230, 234] 0x44000002000000010000000000004000080088000000420000090000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
