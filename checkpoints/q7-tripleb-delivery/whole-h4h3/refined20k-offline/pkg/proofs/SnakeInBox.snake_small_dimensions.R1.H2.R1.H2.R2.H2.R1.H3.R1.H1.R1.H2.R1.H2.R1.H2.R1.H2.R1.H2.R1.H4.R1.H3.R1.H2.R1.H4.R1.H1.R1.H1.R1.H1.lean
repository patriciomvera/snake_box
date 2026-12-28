import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61d439853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcad8e240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d89b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12789e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35462855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13625449883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd5da4346)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb6d66234)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xced96242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe6dc638a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5a034)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf5de4258)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x121892)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1a2334648c5)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33857) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe7dc838e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc29833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcbd9031e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x128820)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1622a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3ac728e3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6604c)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12d8aa)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc658523e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe0dba372)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b124a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5602c)) (.fork (leaf 0x14227c4b81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf0dda256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1298a2)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639471863)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee19c2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea5cd252)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xcb58f240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de39c678c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe45c1380)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x20238440861)) (.fork (leaf 0x15229c52889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12581a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc5712e0)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x85)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac568ab)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x10716d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd65a5348)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11b806)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xcf597242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239c728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x17e2844f81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12d82a)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0xe618c29833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235462895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac678cb)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee35c63857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234467851)) (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x129822)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x117195) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b839) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x121812)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ba36c668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10813d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be36c6989b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239464869)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x122894)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x114195) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdd5b3364)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12781e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14585a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe95cb252)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1052254c2c905960e12252ce7f1d1d0fbe1f78cd289470fbc668449f87de333a24dc3ef199912661f78cca876f0edc5f84485876e2fba240c3b717d911ee1db8bea88f30edc5f443cf879e2f8a23bc3cf17c111d61e78bde88c70f3c5ee445f879e2f6a1e9c3d3178d11761e98bc488af0f4c5e1445587a62f02227c3d3177d11360058bb688970f7c5af444987be2d72223c3df16b5110e1ef8b5888770f4459e43d787ae2cb221cc3d716550f661ec8b1e87c70f6458e43cd961e0f8c1e68b00886f0f8c57e443593ce1e12219c9e30ae910c64f38536885f278c293442d93c6149204ac9e5012910ae3b589f88853227455488a0884f0e6c082441591b2226a209c9e90086039a208c2ef06f1103e3108623140d02960528378881b0e942b288310ab9102e08489ea87df331c0008cc887db2f2432c8bca87d71bd437b86f90df60e344118825140d0fa60c389ee87cf01dc03943e193da1a9453986a287b72cd459b83d58ae227c2049c58d012627ca1e9cbbb074e2ef21e7cbd717b205560aa89ee87772fcc5fa83b982e227ba1dbcbe507562f9a080cba7174a2de451b8b7a81eb2e3c07a8b908017002c5d08b8f17220ed400583dd07be2e840808b4f16be2dc400583df07a22e840808ba3170e2e245bc8b7b16da2d741f38b4c876b2d8c51a8b6482032e445c78b4514522d1a005c3e902020f7c5b083dd16a60f6c5a183d716660ee41db83bb079e0f4c1da800b1d1a3a2c561400b80162b421dac3b515bd0f4e1e98ae8879f0f3c57b43bb87762c1a1dbc3b7162d0ee61ea8b2482030f7c1ee83d107ae0f645ba8b7716c62d945af8b4f16a22d145a38b3f165a2c7c08083cd07722bfc5808afb15de091c5764101961e2c24585810107c10fa61ef83dd07a22e2c5c68b7916f60f945b88b5f16a20f9e59e8b3514462cda1f2cb7b16f22d8c5188b6487c70f8c57583a315d90f8e1dc8aee87c317dc4f543df96aa0ea45ab43dd87a20f6c5a043d187ba0f7c1e883cd07722c445898b0b15fe2c0457d8aef047a2bb21efc3d916410f761eb8b2e87b70f6c1ec83d516450f6e1eb8b3087b32c640018b1a87af2c9c1d28b2887ab0edc1e88b14876f0eec1db8b0487770f3c1dd8af4879f0f4c1e78ae687a70f4c1ea8e8b1d122b021eac00b159d0f4e1da8adc87a30edc1e68b02876f0eec1db8af287770f3c1dd8ae4879f0f3c1e88e891d0e2afa1e8c00b15990f3e1da8ada879b0edc1dc8af0876f0eec1db8ae287770eec1e68e871d0a2af21e6c00b15950eee1da8ad887730edc57083b907763a0c7408ab88777002c56343b9876a2b521dbc3b707723a147418aba8773002c56443b795ae0ed64f28ad2801727845624009801229c400543b3801229bc00543b1801229b400543af801229ac00543ad8012298c00540078012292c0054005800a285c00343ab800a285400343a9800a284c0034003800a284400340018002283c00143a78002283400143a58002282c00143a380022824001438d93ce278c501438593ca2784500437b93c6279c4ff437993c227944fe437193b2002a1b4c9d300150d6e4e5800a86a726a40054351934e002a1a7c8ef00150d363cc8006866f1e5400343358f22001a199c78f000d0cc63c4800686531d3400143278e92000a191c74700050c6e3a28002862f1d0400543138cea001a186c673000d0c2e3388006861319bc00342cf8cda001a160c66b000d0af633480068567199c00342b18cca001a157c663000d0ab62cc80068557165c00342a98b2a001a153c593000d0a962c880068547163c00342a18ab6000a13fc559000509f62aa800284f7154c00142798aa2000a13bc54d000d09d62a5800684e7152400342718a8e001a137c545000d097e2a1800684b3150400342578a7e001a129c53d000d094629d8006849f142c00142498a12000a123c507000508f628280028477001c28180048473001c2808004846f001c27f8004846b001c27e80048467001c27d80048463001c27c80048437000c27b800083eb000c27a800083c7000c279800083af000c27880008393000c2778000838f000c2768000837f0024275800a83770024274800a82ef0024273800a82cf0024272800a82cb13740044163899600220b0c4c90011057e263800882bb11ec004415b88f200220acc4770011055e23a8008829b0e94004414984fa00120a3c2790009051613b8004828709d4002413f84e6001209ec271000904ee1378004827308f4000413784760002096c2390011049e11b8008824b08d4004412384620022090c167000904760b28004818f058c00240a982b60012053c1590009029609f8000814704f400040a18276000204fc0a70009027605180048137027c0024099813a0012038c09b000901be04c800480db01c4000406980de0002033c06d00010196034800480c7019c002406180ca001202fc0610009017602f800480b70174002405980b60012028c059000900d601a8000806700cc000403180620002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf941ecc3cd16d10f5e1e6843b16dd0f3622386770d120f5c1ec867507991a261ed8b3a8cef061c5a546758cea27ac5848535161519d65848057161519ce65c8007197519c6679800519e919be68087bd1a0519b633689eb1b8a0e7c6e1466d9b8623ac6e2466b93da27e471689951c5d180672786011c9919a673783b31ce1112e73b80091cf1112621d8b730896061c1ee8b4e8877112433483db087519a60c38b4c87b72cd44f88b3707b6140c4f4466799ce09b467241b9837227ca0c5c6570dad061e5a28091168d029e4f78187014e062a2b5c9f50a3e22e42b54665871a0ea41c2466393ea22e44fa851f0f4a1f42326c265052a08fa321c9f906660cc448a46418eba1f6231fc601092d18f637c86f709e118ee40187fd066614c41c6462f902218ba31cc99d12fe25d231bc977155625c231ac5690dc118ce36e89f08c63195c36e462f902e0e32316c98512e9168e2d185130a1d18ae3d0898312e90b5e16b880f13e9188e709841b1c2918864fc891b153e2472307c6d513e1180e16c82d3070910466c48d8b064222344fb42eb85d610420e1c1c313e518062fb89f88927124c4fd45fd84d60ffa2fdc8ff12020dea2fcc6a113d917de4dd89f08beb27ac30482a50be7184c1c645e38bc627a21b4c7b10f6e0dea02bc05713dd0c5e1a7831706d2281a2f6c0b701760de21e5c3cb07920de2152c9eb0c120a9430245eb90b627da2f2c91713f11786709893d1c291726444888f071916a62048a3b0805166e46988df140d164e087838d0aeb001426d45498d661ae450345458f4a0dea167c88110fa0e32157c9f50fba0c6c3ea427b89e21f52086c907120a0dea01ec7a70fa100ee6148c3a807315fc377402b94f2183a013c10d13d50066014802b007200ec00c805d00be00f40018027074615242d489e913ea27b44c48545059e0abc4f989ef1172166c2ba85a10e7a164c2e4837b0b0a09ec37945db90c627da2e4c56b13ea1d644fc45af893a28122d4c9e913da15144fa88b9131216a42d385df0f5218443e987d115320e322d4c59b13dd16864f78191147613da2cec5410fa50b3e16789ec8b3727ac111810e8b331934322457385460aa430545599c7a0ebc71f454980be00ac01389ef02a608740c84543843a152a29fc79f11450c866c4834b1b15089e08789ea81270b7c24940918122024c4f542159aba35c20dbcdd1075a374a04bce59012d006600c803b13ea00e44f4805d004e00a44f789fb036e136408488b90f521522084c9eb044604220dbc029007227a401d89f5003222e44f689ef00ba017c01e802b004e000c1d182150ab206dc2a2853f0446089c4f580930b4e177c15489f313da27d44c4856b0f42150c157859306421bcc13d837b0eb227e22acc9f513da26244f488b90f421f4c403871d0b2e0e3415485b30bbd154e2cd89f48a8727d4278879f0fa514fe013802b00be27bc0c88a3b09ed14f61de848c8a6f297c24a432f8de627ca190c9f50fa6201c2a18536842b27d44f685750a7e088c4f541b793de08740c881b703fd040e2ac8e62812f156473040198ae6006401d89f5007227a42a989fa812b24dc49a8a06803300e44f4803b13ea22e44f6803d131216740018029005600f401d803913d215cc29e89f5064227ec4f68989065e27bc0818093003600342cc85a1071a165c2a285a90432087411382af012a025c00c8215036a08042498165042516a64f7805f0056009c0c88a3b09ed16763d487d0836b27cc0da859d13e1165e4f6871d0b2d16862b489f08b3b1bdc379459b8fd21f943e945998ebe27e22cbc67f058116563b489f8858327b435082c10d3d16362c689ec8b2727b433d86470d3d0b3e18582cf0d3916462e485cd0c150abe15789ec8aeb15d44f4458f8b42157229ec57313da00ec01c803d13ea27a445c85450a79154e26c85528b1b0c34184869c8b03194c1c645759172151429e4573944e27aa2b8c9ef08ca13da2b5c9f50fa22a943e7455b90fe281a2acce5d0762397a29fc53f13d115462a889ea855f0abc158869c8aa722e42d388e50aa5155e45c85488aab26243d0867f12e5154e3d4889e8aa3181454286068a7b14f44f4454d8b5a17722a5c1a903fd14fe45c853f0e3a142a0c8c19113dd15262d3854791c2227a2a2c72513e1150e15682cf07191506404880b140d14fe4f4820308161cbc29ec5dd150a176a29dc9e90e3a142a29bc9ed13ea1a743e9830b09e1149e2028a57080d14963d489728a2b088c104450993da1c7433f85088a1b12444fd450b93d222e42d985dc8a1327b428f89890d3d141e143828106f114161c684f10ef22002281c07d0ae627da280c9ef02a611841f444e18522138227fc15307fd13f61d3864b0cf6191227dc209148a080a27cc349068a0e1227bc18b13dd13d63908727140d13ce3fe8aa3100113c64068807071905d626b81b102ea07fa277c9f50a3a20343ea44ed8bc227a2275c4bb091913a646888db140d139643884e489cf0bdc17c837889cb21d41c644e185160de203cc0790dad137e4f984bb011206e226ec5690ada12c44fb44db822604541c244cd93e612fc04681b8899712fc24644c9905220ac1bd44c7891a130617982f106f1129e25386d6897b27a41be84b380ee039a258c9e906fa01f407344ab85d20b9c1bc4415904e) (ReplayFast.packedGroup 6 0x33a2338c67119ed19be3378d0487df32a41f74443994e110a21ccca5087119ce650843689331e5424c8673193e1a5c65746738ce632f23cacc890f2731d43c8cc5f0f1f312433acc390cd7309c23ccc1508bf0eec602444f97560f6a1ddc669077611e422f8bcd1752113a1ddc3bb17ed19a65c9855996ce2df20c3cafb030d129657c81868897129422586691ce9112e2258e7c894b12942ac86691ce515662258e7a8947128c71d866b1c65128e2ac8e42893f127c71c866b1c61127e2ac8e408937126c3368dce893706dc6ee4481890219b46e64481836e376a23dc47b0902199c67844818ce233fa23dc66f1a1911d623a847b0cce33ba23dc67119f911d63378d0a88c7118c23a866719d911d63388cfa88c719bc684445588aa118c3338cea88c719c467c44558cde341a1f7c3ef08aa1a5c65b44558ce63312221c4a308861a5c65a44438ce6330a21cc49f08721a5c65944398ce6330221bc49b086e1a5c65844378ce632fa1f1c3e3090202d45e8847487c70eec5fd43db87b611ec2318455179d0f6e1dd8bf8830f110c0c383db08720f8c21b86748cb7196c4f845218a42010c4f4478d9b6a36cc3c68db306fe36d23c6c8b513ed0e7e475839f13d5164e2c589eb0122160c2c945a384560da41bd85330b45131e4fd84b9098d1a3e4fd84bf098d05061d3816b029e0502208cd891b161044347475180021ebc3bf87508cef12e433b464d80021932044c3a5015a0224039478b8746168a2ccc3a70b311e261d2807705c201ca193c3a702d205440a042af864e0aba2c7c3a50b1d16462c889ea836b06a40da42f593f60bd42654785867a295c19f440d8b861b24206410f93d6018402d810e80df01bc04f833a8f030d04513833a8dbf227454488a48dbb080451e8204892f27c436f8a7f0db912464fd8497148a12422b9c57313d502ae1d480aa892b12544fd448d891a27ea3bbc49713f51bc637889f28ddb1bb44f946db8db627c236cc6d913e11d0e36f89f08ddf1bbc4f946eb8dd627ca003c0070e851a9e35389ec85ff0bfc4fb476b80021d421d7c3af13591da648c89f887630ec44e64767800a1e6a075c0eb13d117762ee89e88bbf177c4f4459f8752167a3b0c85d13ed08fe000823e8ebb217c4fb454f8006153a3a9c3ad11ed1d3e3ec89f48e9b1f5c4fa42fd85fa27da180c30113ed0c0e18189f6860f0c1c4fb4305860a27da3a5c3a500e5039607289e881df03bc4f440e781ce27a2074c0e913d103b607689e885730ae44fa4037874600da0c6c18d13dd0ade15b89f488fb0ebc23e4189831227ba035c00300d519161d38644837b06f44f941c1838227ca15fc2bf13e90aee15d89f48e93246c4fc4747923a27e2351c6a313d91a7634e89ec8d4b1a944f6469f8d3e27b23a2c91f13f11d063e889f48dc30ecc4ea460d8faa27d2004c00913b5182e36b89f08c1324544fc4107820e27aa082c10513d5123e24789fa8c0f182c4f5455d874a1572302c60513d5148e30689ea89c7181c4f544578c1227aa223c00909c5107620b841d14090f664fc89910bee1792021c04313ea148c4f640b588ae02d45d78bb1174e2e940808447016a2ebc0808ba5174e2ec430c89eb17222e545bf83d916c6033c5b2444793d2046c4f58b8f172a2dfc1ec83b596c617045b240b58dc2111c5c88b8f076a111c5c787410dc202d41ec8b8116ce110c0c383db08720f8c33a843715f2286c57d4741888e2e3c37089e916f62dfc05a83d8876b2de45bf83b507b102d65b180b516c90b3e6c482cf1b151cf619e84f9068e0d0c0cd819f14091c2645985b308511c0e14a829b06f11c06261815307bd031606580c506f11bfe44d8aa711411bce4f5822d009e0412269c00909a6138a085c10b13d51ba6442888b140d19d633a8b0c888f111c5cc46018c02394a373c6011ca11b862238b9a87b70f6c59c4187830e2d2236ac9f3011e08b40dc46b593e215b435646b18fa627d2356c9f10df21b6a22cc46708b22812166cd39059a34ea355cc710dfa31ca350c9f10dee194436f469b9b1221dc6c54699800a0e1234bccad044232aa34acc7f190231c46398c65148e3172349cd39101e34ea347c887140d1a3637489f28d1327a40738a2d01c919de13584088a6b054c203408793e6130c04381b880af015c29a89ea8c83261431b45fd93ea15b446285e989e219041c6418f831e27ba2b3c5650ace15844fb89e906da039a2e3c87310de281a275c4eb13f5143e4f480ef143203aa226c4c3037108ae33d868106f50886110822b13e61cf44f54449836606c41bc443b8b1618121acc35910ee27da1f2c6830d0a0dea1efc46b0bf90f761d1850e87a727d43d089830fb10f464f886df151e1b6a1e7c64f0dad0ede418882f06f503d64f5840b144e043a078c3470686281206bc89f155e226a005c6770d120edc1e783d717aa0f4c224843b00160f441ee83df176e2e945dc8b6307ca03c45b28b63174e2e9459a8b3701ae171c4f440f1967a2d4407a8b6516c62e9c5d28b45168e03c42f489ea81eb2d7c5a68b5d16e62e1c07a8b9c887710ec5b6844d02022e0a224c44d020211245c38b9f00162ee2344c3bb17fd19de6008c1088bb0eec5fe43d788ba19dc2238b9f07ae11245c44677976a111c5cc8b8f17222ecc5d38a391749111e1eb8b851706))) (q (ReplayFast.packedGroup 6 0x24764fa84f1123a0e32493c3ff080e098c08e83848e9b27d4278838d0ebe1d3a153c74d0e9d0a8e15182a707990c4610e8926854f0a9c15684e2861f0c4418785a885470aa415184e293ab308c0d08c2493a7304c33249d193e21be42b683cc8db735a41edcd7d1b250f364f886d915161b6a01cc9f309e218f401c4101879a04041ed49cf8086147c07349cd8abe1b624c9c99313e1272e68c8d2c9393308c3578c2480bb03ac073806f00ba0e124e3ce1312b238524dfc0eb00ba039a1aacd8906aa362a201c40314aa101a4b3c9f113da08444b3865106161a924dec9ed0ca21abc35249bb9bf2381a4dbcc47189d1bbe11182028c8f08ac32345c99b1217246c542b38dde0acc34649b1931225c24d6c26907fd26ae3ab876a935311b44f741a785320a4c1bc41a5834a069c1bc47fd8a621ff24d3c9f10dee259a4d2c0490311266e66a859519ad26666d983831b69265e107820d1409191e3238644927f1bd449f474d94ee1d3232fc9f30dee197a4c9c65713d9262e4f682110c6227c24bec5030ade039a4b3c9f1042218cc32889ec92c32e9c5d2812b12bf04c41c2494984d216a24a3c3090c6525064a089ea928b08944a1c469088d25061118104927f1bec503493d9b02365a03ac0750e9524ce66a825519ad24c6111892782de07fa492c25f04a2138a491c4f1071a1de4401491f8df21b6248ec75f0c1909be34f826f0d49246e1158970923337ec48bce0b1c350d661ac8384922b38d42368e3692271e5c33681030dce0f8c04b84769213096413a84e292071df43ac88ff0ed523f637c838c91ef1be42cf48f5844a2812479cc4f18c923c635b869c91df27d428e898911db1ac454d860c91d727d4278838d0ebe0f4a2c1c6f90b061bba45ac9e913ea146c35888b504ea29ec2f145f98a3a1ac413b85f891cb0c4c15e86f091bf1d943a082710e9d21f64fc898311f221f246dc9f50a3e26443a048cf8b0e1572463c9e91186147c4f4856f0e4a1772462c20d043213ea460c9f30986054c36a48bf871a0d3419a8608917727dc2b685ea916b09d413885de8557182c1558632912f27a4308856909d921f64fc886310f922564fc89ed0cae26543a3486990d227ca05ec48d097e27ca05cc0b9017a0de2215c7170cf21c4212ac42b04aa27da448c99d12fa25e2447c9f90e8e218c12f888d84e61a72445c65512b2182232fc65f0de104d64d18008826704d40998a048ee71d543b9876a91130e4c05983668cf319f433c837a910f145c1ee4885878e27ea441c9f70aca26e42f54881854e0ab430345eb93ee1d942f5487f871a13c43bd880290fb27e43a287470ebe19541c648778e8e0cdc2f24873915622dc04a44338caa1b6203ec9f700fa10ca437c8fb11fa0dea436c7590ed521ae38b867f0e2117a62f489f490d315fc37c8867865e2a44377475191f61d420cdc05f00c203b20cac195033613e2431c93910c324ec1c6407d80fa0f561ea89e8838727cc0e08a2b0385217e33f898512f5217614680bd10911d463ad875090b7091411f40a384d208fa050c0a30142123242cc9fb097e1234429c1af035a0de2428c3c507860de2426c0cd07260d9a425c67f131218da3e6c7c90f9a17922fbc5f713f1190633f8640909300fc0b98036908f16d42ae4383870623144fb4845853a0a7c1bc48418efa1daa41fc7bb11351e563ca88b506fe27da3cac8bb13e91e4e6cb8d99064235f46af8d688bd727dc45785ea81df27a40778a2101d11e464f4812b0f1f01ec07547879aca35fa39fcd651af11af669f8d54886f10dc69446979a2a34a2339cd151a5d19be339866e8ceb31dc645467198ee3242335cc4b18c119a66258c6687cf0f9c61d4667980e307216cc2d9182d19966038c168933115434b8d4088ab10dc3388d2a886f199421b845509323372332c6671a2d10de33284370f2a328a332c6010f263232300c4790f2231e223cc45f0f1e318a22fc45f0cea313222fc3e70cd630f21f3c3e708f230aa1f3c2d908be30621ddc3a5002612ac1f342d9889e0eec6044073874a02dc03b81a700e50b4e16c8815103a0b4c33243b38e4e0ecc4608997136e27522bdc73f0af515e647685788a572694295455993a21e1a29cc9d10d7912164e8853888e7273c467445388e6114a1e6c3cd09090f6e1e68b9507b619a45d6444f879a113c2ac8b968947128c300479989461e623cbc7970f3120967088e209047383c71048179c22387a407ce0f1c3d202e6f68e00901337b46ff48059b5e126a3f4cd851b391f9e6c38d9a8fbf36146cd47dd9aba35ca3eccd351a951f5e69b8d4a8fab34dc6a647d388f634821f7cc9707dd1f4664c83ee8f9f31bc64147c598da320a3dfcc6f19091e966218c568017002c6194485972a113a1e6c485079a2daa242cb671701112e733844a88ef3994225445d9cce39aa1f1ce651cd502d605a8c1e801702d40058c2087af0f8c60540b58f4a11742428477016a0f5c5e947a587c6303a3cdc3e31819112e734844a8207396c08146019c9618023ccce490c011b9e72386e6894738ac25147979c52128a24fce27093d19b6712849e8937370424d44819b7e12020dbcdbd036e19b46e541b7836e376234bcd270ce3199c689447b99c611ea23acce108e9118e66f84628cdf336c22a4667893219bc3388cd90cce) (q (ReplayFast.packedGroup 6 0x15423884f703460674502410d83c60724360810c8187030c0648378943b1d9446d402793d6042c50e80268cdf19bc4044a1f9a22346216ac2d505ae2812113c9eb0216287c1134b1191f2268442f4b0f9b262c365458da7036d2c2e4a78e148a93308c2a48c2494e7308c0d18c24821327ac02a810886570cac6ba45e393d213b453985e296131b3c366837a94cb0c341c6411f804600845d38ba512c2047c4f4861913d528d64fc8def1bf238344128797020628d404b86e714ca19b2583c7b311c2226a4d9c9b30dc12c163d98a8685af34e416b8d3a960717ec580c75b0ed50b5669d8d3905aa2bfe34989f494b734e452d8d3a95f720cc57d4afd81ae2bee16f89f695f31ee41f245458f561512530c9fb091e298424a4ac193de05bc5604af793d623843024af591c222cc4534af393d6087c0854af18b5a1584361861c8ba3195c4c285e48b9b27c42fb85d10b9a129c577ca950c1d1c2616f89f710661c22397c9ed0a3e1cbc34f4147828e0e12576c9f318b61aac575cc6518f529564f6851f14a9295e230840514ae2af2489c9e916f6244a574c66d12332a2448c4ae79c3619b2572c8af13e92a1e4528a8711352b8e1ff813f080d2b864f887250d412b7e4f886f707992b7641a883706f5187641b85890ab910761738281848a0a0430e4117822e046420e84da8d2b320434a8c5b18c92b6e1038a2f03fd2b664f4872515a12b5e1df80a295ab0de42f6803695a710845024ad193d222e428f85de959f22cc44e4acd81862b22565cc710e0a31ca32cc65913d92b26045874a958f02b40578378958b2a246fd4ac384d61e02560c46507d1263638d898d0dc129365268302957f11841ff4abd88c2101a516c5c50b860dea083c105145a041a529c795115e0c0a32dc7170c1516564fc865b0c110cee19e8a530675095612a859513e928864fb830714420c0255dc3ad140d2ae63ca889c951b2a344fc45038e3227c21eac50307a92ab6513800307092a8655089ee951b1da45468744955705441ff4a2580060e320dec9f3038228940de4aa793de063450e818e954b09543ad82fe80bf0aac513405180be01440c64aa38f2a22bc17f4aa18092233e11683e88a7727a428f853a8d8b34946a18d450d26344434b41ab8b6e233a073c6c5035627ca04dc0e7013603a254fc9fb0352132a54dc2db017e0e3c50445f38c2217ca540c9eb08ae2a042914a999172227a54bc11702322812548c2dd04d2216a52ec149070929664f68657130a1a7a4f2c08d0f11244e080844f14222e3a402c533110d0bf64fc875907b10ade4fa82b714b20afa093c9f705fa297417f4123824e048c27b479b87560e323c6c9f713ca1d82252c4a5122519be3c68804836f1e340db43ed87da1e6a300c9330cdd118e4998462830f0fb40c38601192111d649984748fa724cc3e943d787da0f5a05ac3ed016911561f68933030e115221bc18707da24cc21b447987da061c23c4499830e0fb449984991aa90b660c383ed05b124560c383ed0c02322a1f3c3ed030e0f9a227c3ed030e113a080c3ed030e040222fc3ed030e117c63347a580161e923cbc4a50f2d128e25284a28f3312943cc449f894a127a336c4a50cd9202e48a880a9013245440444818f1a120224dc78d1b62126a545c9151bd12a2648a8dea950b0de41758269067129fe0b4816d06f129f60a981c094f71a546228c4e8e0b1c1c382838c887f10fc7114a7193e21afc537c6f907a126ae3bf89aa8ebb1d8454d875c947f11840a883e88323062451f819094db34e41698d3a8a07140c4f84a6b85120a3c1bc4619974e18645d246db93ee358419086da94cf05bc10e820694cb386c70e85e11c06381a531c7630719297e4f6851314ab1c9434f4a519c26289c70a4a4f830e0fb460983e6949723644534a498f5622bc44e452d8a5a14441ee4a4193de08740a9818e947b0b346968d0f1a311bae08186e7012e28d2346c6eb152a1a323d1c79d0f460dea362c6c513e128ee4c4891a94731be42bf86ec946f17042d380ee9467260c4bc499b8e2e27c24ccc75b0bc9002e1f68c011466002a48acddf110a37821f6c9ed07da27c2252c91513dd061e4f681870a421292499c933133627d23c6cdb51b660dfc3c6899913e90dfe1bf89e8946b39b42254a3387ae02d2518c5b70b0a1572514c2111326182a513c95912ae0e32236c46d08c225ca026c1a1009a16821c0c37707022812511c16f02e225c250dc38706cd28663ca836d0dbd285e048858b0675222e44589f8942b11b423089789427098c1a2878094232e9c08d8ba4941f013c47089ea941b27e44fa875f0e9e282e1a6860894130db41b34a0393f219543ac85e484f309e4123837a940327ac4ffc5b70b760dea086c37b021a198427e45838b0627ca139c25704e6138a4fec79506da228a4f3c247047a1812129c60704a6181230ac6150c2e281a4f2ca7d0bb510ce4ed8a7b086517d64f5838d0a6217d24f0c9eb0c2215fc30349df8032011c01b49dd88c211020c2c1850306101a2c7c5850b1d10ce4f886f70865276e4f886f70caa18ca4ecc6b1066a1d02465c9ef00a627bc235815302da0fa2464c72513d91876133823e849727e412582450bca260c4fa437f8c3a232c1bf89f48c3b23244fb4081810201d230dc61d0c36281a4ebc22313d5) (ReplayFast.packedGroup 6 0x1af656786bc830f033c5c581868fbb2b3c3ee4215959e085221bc0cf171610da23cc0cf171611e216cc0cf05b124560678b8b12290f9e0678b8b07cd0406067810080772e2c01d445f9716033c22f47a597161e92005cb8b0016310c62c4103971a040a04bcb8d012d2e8e5678d5897432e2c6204b9f971630fa43fcacf1ab51da63d987688ef71dec43f8a790ffd2e760158606808b011401b4a4393f61ddc521848e91fb1bdc47e4769916616cc52544998b661c4222acb8b159e033c22a86bd17261262375cb8d0f321baa32ccb530752289a2cac6590ed22ad42ca4b5d930a19fc4b843bf93f22d7444283bf0c8227b25aec203016202fc0fe81f316b92d2e2618b4a96bb27ac4fd84b9091a2d745834b9b91c22e663d9889e8ce319c421c4b97930a25da5cac12107090f0639b809f8d7e21aa02cc05900c21682031c09f00c6051a1ccc399088d070e4f9815303850efe1e083bf0bd92e4e52d8d24971b39542628e568d2b31ac34a4195832a065c07849478626251a0e8c6fd03a227ca5c5cc3501ce30da53dc9f318ba31a453d4b89870627d25b2c06107092b466cb87ac8f6b2b1470547af8f5e1ed41bd4a8d93f224e43a247238c2a1c8c56846758cea1802290c52113d901ce04682e100e51eae2d888b90f56227a515c9f912722a3219fc33f14560d025b1cc71039a31ca313cba7174a18a43138a068ed70dec56e876a889f12fc36a43b5819e113c48940cf96c62d941da80cf13d52ab66288c651559024e25f8092970f0edc36f421f811e087a5c2ca011a611eb65968ae88f4f1e9c3d6837a97071b1c364837a889f113c080861917212e06394838f16b52aae428826b15550c9e428832696ff15a43074b7d8d061912301cd390c0634ea5bbc43918f6323a3cdcd390f3634ea5bac0c707092dce16f886496e32c346fc4b6f93fe2c1a581c6db1619219627c8a13067a02141c243079166219204ec2ff013a0c1a432c56f10c910e658184388c032c0c30044439606110a3e8cb030fa10fbe58183ee88ab2c0c22a4437960610da24ccb0309312bd62d38af496db27dc1c284f9049a0c125b5c5a71172229a382cb6b0e0a1bdc0e14b6b871a1c1437c81c284b7096c11f4b6986fa27da5b3c9a112f12d8610e81fe8197032c027803696bf09ac33b80a907fd0c4626b831095e727ac0478af296bb0b8c41989f680db019c03681b88cc319840aa8abf13dd02661a0809906712d6e1b582db06cd16962d287190e212d664808b1e936f31fc34a86ab136d2d5e480864096ab27ac02a80f491db27d427885e90a3a23b25a9c423084a0e12533c70513e10c465338a2f06212d4661186b71849207669c881d1a752ab663e8c450cd529de2128aac94cb09bc53286a48e3f22bc3cf88a48d4f1a9c53b86a48cb319644f847158e2a1c7c5034b4f87aa1b625a6c00507192ab62118aac8f1727dc438878a843f087c0dc4b4b82a62afa29fc8d90a7d2d264d489a115112d1e0b8854296872d0c3224b458b860f925a1c1550cc227bc23583fe96831ecc20a4b3f88d62a2259ec9ef043a05bc2804b3b811e0e4c19c4b2793da26e458c4b258df61bb2581cc9d0b7e326a05ac0b51826306a567cd511a9e0b8c41989f6957327e432b8765153b182455985e49527187c312838c89670db455c413d827604f418241498292051418240b993d20de405c84b284bb097411f46cb8d7e1b2c4f989fb09760b9426a853c951727b438b8a58951312ec27f45b993f21da454e87468b6b16d42dc837a8ac7158c2ae4a4792f22a4c4b749c3876e2b3a499c2df15f62b3c4fb491b9386002243dcd931b2a1a6c6ba873e8ab721ec2ad478b8ec61e321efc1d707bd177e4fa875911b5067e2ef8b24832f065c0cf84f887bf08ac3c543c789720f1c1ef47cf930a246a1d8c9af07611efe3e787bf18e231cc6348c5d148e316a2efc5df05521772405c9b913e1202613a82590a45126e24d880a88c7126c40444398872118a05ac0b51861202e544880a88f72a246fe41b7836e363c6d4447588ea24cc23d8d22947311d468f4a0188ea34720dbc1b7151512066d684808e53034459345c1819e17044f545bf93da1ca44f84203819e16fc4f540c1945a03041018223140122fe4f889f913da195c4ca82ab0d4a18cc13b830b117d264e0fa8b028e130bb438442118422264c35249ab947227ca3cec79d135528fe0b58a3e920708444c9869e886710cc4f848498f4e240a05ec9fb0d961afc05e48478d92159442342918522212229ac4bb0a690eee00683ba821b086c086441d87861072569c28b077e2a420d5c83703551e6e40a8603103a1e6a4f1ce131c2a188c569475d8eba27da0c8c19113dd15f6361855f0afa1572476c8ed13e91d4641787508e1b039c1dc870d03fd1db612a89e30ed9199e1f686669673088439b84fa966f22cc2d388a08f1f1e3c4f44b158d862c52346c68d13e51ee63dd87b906f52cd64c489d896670efc1e08378966327ec26b848e965f1d944fa4b2d9b561202595c053006d2ca6290851301d92c9e0698378964b27641c64b2393d202fc0754b2193da144c52c4b1f8c9e191258ec9fb09b2124a58dc4d9150d2bbe4f88aef0c152c664f887290cae2bbc51445d193da27e42e88a590d0217ea58bc5d113f12c562b2861c96270e541b3447193de)))) (q (q (ReplayFast.packedGroup 6 0x315e5328746957327e44c88ab8828b06641c2413b828a04ea626c4210836281209dc13b080112a647087af01ad06be1c284a900960b1a0bfc9f3035e05f40bf84cc989705bc2204b158b862c5223bc4970d4a09bc23b4c4993d215bc29d416b82e605aa054c0a9023a2a9a153c2a713e9311e0aa83e8988727cc1168a7c988330043e84b5f89722d7a588c9eb00aa08b40834191829606640c84b0b9616384a46dc9f50a8a236a440c2531102289a296c52d06f52bae3d98b10896f12dc1cc4a7d93e612ec0a981b893a727cc25d8a7c931f2bac5e647d18cce274c5c0443b8e6e10ea205c9eb014e102a38ac4b90fa1041e4f5839b020d025649a89370b7a228446a88e3012a1c544c74c3f93f208dc11d865314ca18220b5c16b06f1263e4c786e090bb014c42e4c15988a313c60a89f0982f305c4f84c3d98f6110a051c0a306f1301e5008c0693cf1214218427f87ca24042fd89eb0e6e279a123c27f048e17ea433c86713e530ee6a387dc987319d435589f0986f1a4c6884c358a62103c5404b2f965e1d02619c7650fb5204e69286930d792046408881298630a343674aed989e2bb2617c08b0f09112e2bf832e8207040c2254c2d8f5225ca615c71909311d764dc875c97df19c45f781868ebb15b43ae4c2983622112240cd9309012c4e394854290f721ec24040b381662c4a613ca391a6102260d780889593130456446e787961b9a610c30b07192a0e541832e983f193c2f24c1d8bee298260cc6bf11fa125a60bc56f0e322bba60ac669087111de18584e487c70f8c23b4c1195da2f325e1cba715262e924f3c9eb0b16239c4f38bc2981f29a42474c0d85062c4a1e7c9f10d8e1c641e74c0b91fe20a2604c1010cc9301e6988c059a8e2e7a5fec2ed17f9139e27384ea97ff27ac54988fd0a62138a5bec8fd0db11b365d381331749192648086cd0c9219745be45a58d7e16925fec4b9091920764e1844f103a1a5c565867497eb2fd43c04bfb91b21c7a5eccd831b2d2b4613685a8804f023c0134009938a0022555c1af09bd2106341884107c9137e4f9822d09bd16ae6c18ad08b1316ac2c44a359c2629dc70a487f88f628d23e8c013001e2aaa193c1b100260c9a2d6c1c70b5911d63e8847487df0fbc23a47d38fa21f4a22ec3ef0fa5040e081845c87c7040c1f147dd90fe1f725d0c87f1add2e7e43f8d6c816b02d45d04443992a110a5c0cc2f173d00ae01589ea951b0a0c5c040c5818a27ca426c4d9109920a64148a8c8127024c4fd43df838e0f7a4c9c1d71325084e2df8212967720c45ec458f8ac2163a2cac59513f128fe51f89ee90f721ec36d460196761802205c4db0815245648a860092df1ecc4b74bf98d7e1c425fbc1b900e20702556cc7b0ce110e65fb8aac830f061c21c4be593f2260c3b285e4974723744504b0591b22c1201dc03b0cd12cee6228914950b22bc3d488a48de723744ff88a087b70f6c240438f871e2ad2227cd4517450e3e4c186830d0a1e9c5f241ad89b20e3a062c4b905da27ac59d82690726023c22781ad035e03143798a8497ef2fbc63d443584da10d2032c06506812fd6131838497e70e6c19c4387870e28122d6c1e30b592fc645488d311492fbe3558c5c97db23e44bb4beb95b613ec05d8448820f041c4f54be98f662ad25e0c47b1c150e3e1c7828317812cde49f83d08863015c2184a5b9a7234ec40e8b368bbb14c4540425f84be1772362cba314b61b125f3cd2d13852f7e4428bde97672ecc4f54be58bf625e25f1c8af0f5222725f0c2db01e20d02199c34d06652f7e51989f897bb324c22141479c262d4c70a402b8bea17cc01540cf819e1992032c09900ca051a5edcc2d173d2ad64b98ab512dd028e53580a286730bcc19c4bd98aca28c24e1cd43174510a64578a2d085116b62d689c294631b0c518433981160ce25ebc0c515912f5601d8c5097a700ec3354bd19a3634b25e7cd43174635a25e5cac51c8a2f2a5e6cc8f087129761a0809914b92f2e7058e1b0cda1baa48bc265047d12964078ac5122e129228dc51b0d612f2670986591c292b3e5168b4090f735ac6be887b159e364a5e3c085004d2f1602780af05212f0e2da837b0a660f72242c4850a511b9e373837897830bb41b780bf06cd041e0478106908f22bc3d488a68b0f161c42346bd8d2e1af25dfc0bf0162170458389ea909b0bb41b7884c977b1a7c13c8aee97771c9c37048758d821b0c1bd475d90ea1d725dcc76312412ede08389ea831727c44dc818a83a331c40e88c72976b27ac473858b0c0d087e10f89f28d9f0bb41b78888858327b428f89890581132e17684ca8b131b3c2c44bb1976227c2499c2ed12652ece54b80f4976326e45d7c65715dd13b63d988e11145097e12f84ec879f15bc4dc83ce975b1124246484186d221022c4c5890ac521063ad88ff10812a363ad884091d3260c3d0897a801323a40044769904e1da22fac9e10be908d611a85f494f327e43b18a8c86670ccc53c4bab8efe1ffa5d4c3a907192bd63d98af4971b14cc540477b8ef60e32022c019008910de21b86bc94f31ffc53c8802971726e4219458f8d86163a59bc81507192b3e1908d5e90271be437b893f10260e32373c4c10c99025e37380969227209c46e8b36819f033c4894a35971a28d2527cb8b019e293a252cb8d0949) (q (ReplayFast.packedGroup 6 0x27bc01a802713ea0a3c144885913f2041404687bd06c627e401389f5051e0d7c1448859188e22145ae89ec811b2d8436e821d014a16fc046874b13da0f545d8844c82ff1a141f28683076e2c02082c36306be00d44fd84bf092617dc01389f5051e0a2442c89f913de0d944fb815310a202343a589e507aa27a410e81b9157227b2013c1a513d627bc1b2835d045a023c0828027006a311c1b1835f0f7a27ec25f89f9091a124c09c85f70aaa2d8436e8a7f02fe27b43a583d501b22ae44f44555910a26c44f641a5806a311c4f7836306be0d943de81a5098627ec246888513f2260c4b88687168d06962618035188e27bc1ae836306be0d943de8b61034a00c44fd848d0926214444289f90bee0e94046874b13060f544b886830d0a0f942f5808d11c21d2c4f282fb13d215543c245eb93ee20bc2f5455595ba2daa0d2cc4706c600d44f7836516c227bc0a98555043a0fa201acc4706c60d940d2803500620a3c4fa89ef1892054c10e855507d106961b1835f034a04e454f4555935215544f64c4993de150c4fd44ff9352268426184fe804f009c4f54c47853e0a741b1835f13f60ef442c4bfb84c6136a052c139006a029231fc4c50c7d2dd65fd89f68e5b094c1c646e1831e016c5ba4581930a160212dc72d0dc10906120825a97ff09bc476409d813a0e122cbc9ed1312147c2cb40ff93da08ac4c480fe85ff095417f43599b160d541ac4bfb848a0bfa356c6ad13e1192e02584f684f71bdc5ff410f93da1c9452c40ff8c96295207ec25504f503ee18183050bee27e412a8bdf0bc903e608980fb01fe03f407c810e8cbb044c3c7413d829204f420246478cba191a12ec9f509e21e8428d88ea8487090c12e4a7594ea1832356c5690d592fe64d088f9148d2fbe357838c80b7063c02d83e8903f207c4b94be586920c0a5efc98513d92b3603b8acc978f11240618930811301dc0444bb780ee0c124d8c67f13612ebe41b8b04974731b44f84b9793ee0b741228304932b26544fc4a438bee290a5c3c39f0726227a184c30d06120f82087c0a709ee043c1c2410b93d604641c5810a84c3136c08b82609663090412e499b87aa266c3054ac7937e13e255bc9eb158e0de402780f4838b054c11681c480ff0e2c502407580fe01d2476c2ab128e0e32099c133152e2a0240fcab712e11c164fa879f11d919364fd84b910a212421f5c705103e0faa1e4c3c90c992afe3dc8b86949b29fc595430193ee293418049b7989e29ec63589b695331ea454c433d8042006c04284f906792ae64f88725175d1e0e46c87b30f061fe2559c3b9172d28ae2d38ba2943b0dec4ff8886932f27a44cb80ee88bf0b74134878081570d240428113015510e61da83ed18362f6c628845f087227c2375ce1b0cda1baa4eac51f13221aa24dec36d016526ce4c28970922b11e45f748ef93d6044c5e3489598ba2452441c379108a032a410cd0f10251f8e4428be48f4f0ef45ef447d93ee20c4441437f85a211f21b9c37306fd1d5e4f8856517611cce1de8abe828b308c61289ef13aa05122cec4f914410ece45889b2852b1e9c4c9837a812b02541de89fa812b27ec04a8285052e27d43de88af052a227450e859d0eae1f8c1534371957227e214ac095052a0a6c4198733012a0a5c418882f0cf220cc14289f513e20ecc6248717052a0a6c3de84650d7e16740b780d7029e1c441cf84d708922cc44f58b1104420dc424685f700aa02c45db820b098a274420581070122269c00286ed071a0fac477473393e6135c42c459d8b7a1ccc2de89eb00aa080c5168941074e1672399c39b13d51c1649f882107d51a962de814e8d1f27d44c88b2e8b3b022c381426184c21022226c9f302a611322a7c6b70a9d089e4f584db070a01fc11344df904e2fea17ac9bd09ed064e4fa87a10b39041e1108c46815f02bc01b409593f619fc1de89f9130a0bd404a89eb00aa27e44f886570e2e1a3c07386bf0d9227cc11686a5032621bc52f810713d1064e4f9822d00aa119429a8a8913a6054c53e826704c201c409084df02d60e140d081928d1f27e44f889b90cae1c5c23282ab04de19441c687630c122acc4f889b9055609bc513867685eb27e44c2809513d601544fc89f11372195c2f2875b05ea1afc5c189f3045a297c08389e885eb27e44f889b90cae21dc31087170556299204ac9fb077a02520a7c73717f102564f885bd078227cc38089f911f219fc4fc8985012a27c438b89fb0b7a0f044f981a913f226e43808a2b0cae17943ad8b830746135c10e868f190209bc0a7856d0e0a183a04ac2f513e227e44dc89fb190a16f41e089f30e021c5c232871118f61ccc26b8095112a312a17ac9f113f616f41e089f30352135c17a4c8593f613541de89fb05da27c454f89f3190716f41e04c8184de160263dc9f913e226e438b818b109e2c5a515c9f90ec628aa63cc08d14f931de10a87de98eb08bc2234c6f84c20b2416348e586262a0c4724c6d8aca062a633c9c916a20e3247ac7170cae1a9210cc21911e9318e33c826e8bf317e44fa4c618d662a9a572c9f913e22ec432b89b90ada188443b8a64943b1ef41428ae51149237e46f89f4918727d44618a1d13e92ae64dc8ab898bf162c4f9465193e21944352830b092d29e62b7818a8b0327e4431874714f2160262cca5f06f5) (ReplayFast.packedGroup 6 0x27d44c4819e8eab1dd43aa876a921f22f444e487198d231fa42dc9fb09720b7c24848418bf626ca406c89d114220dc3dc464d93f60b7c32647bb93e21d7c4878b7c8f1b34943498be68f1727ec0d48ab0858302c4540419f93d227d445c851f058216240cf433f87120d0c19f471d8e621c4222ccb5108b108d611882348dc315bc2f3468f814e13e2101c20313f60ef444289f90c8227b211ac2330469158e30a8a8087f30fdc1fc453d832a192a275c0d711661eec1db88a089cf14f44fd44cb93f612e4056449584ca216a101c1fd03e61134101448f848a028a101c1f303fa080c3d980d713ee27ec25c80ac879f1c744f88b830cae158430540d3899627ea033c531101900ae01583bf13d100ae01589f300ce07f40f981ed040627bc4fd8ab109d629f44fb88330122034c2b186c913e1034e0f981fd00ce00ac4f98ab113f227ec4fb84eb106612ec24a85f70f1627bc0f68a7d0122123c0fc82031596210406980cd09ce27ac1d385f311ce0da41af852280e327cc0a9805b13a629f403886e086bf054c02b8a8f0a022ad2015c2030f1a27dc015868f016227a41af89f9079e27da347c1f303fa27e4033848f0f1a1a3c1df89e88d1f27dc413868f183a1e2a41ccbc313dd00ae0fe878d00ce07cc06689eb0e6e02fc4f480d3091e27e4101802b074e131a29fc8b90a7d1e360fe806703e627ec25c80ac89331c7424c46718ce227b212cc25910051a3e4f585f316b5126633f84988a071c6450744c995e20f94615402b93d6162c4fb868f005614cc3b18871099230743c6448f8a0627cc03389f903fa07cc101864915ca140c4f9806713f207f40f98203016203344f488d90f66226c41c848e95cb27ac34787370b1614cc58489f315ca0acc35f89f0961327dc5a087b1099202fc584837b0ac627a2247c48f0bee27c435f843286bf22cc1af87b911392f7e02a89ef02a22f0e23583e897530f543a145038a0627a405f806703fa07cc1018ab1168227da405c9ed0a3e1a72281c9ef047608cc03389f903fa07cc0f68ba913f62ac44fb8503101627c42aa856f13a6299c3074ba993f219544f84acb960a20e42754ab193f612ec05644e789ce27ea312c75f07190b26164862480cf019c4f848d793d6185c46b8606951f015c4d483e892df26a41f447458e8a2a3c3a4489d913e2ac444e40b78cae1aa2033c06713d202ec05b885113f503463d48983103d019e4fd80d1110a07e40f981ed078a0ef41e180c313d60e1c4f789f300ce054c01783e9135225ba068c0d10d0a1a0c56e8b0488732b745824139988a10e2068c0d101a621444fd406790a2019c53e4033827200cc1bc469996c61a645654b6593ee13e41804b0d8ad20e323e8c9910cae29523bdc9890ef50396095807b01c9151e3cf85468ce3147c34f4187949e311433583b50fa230544f88671030e0744565800502892b4633f89ec87bb1eec1ee4a979322182243fc9f10e2e2e8a20fcb2d161a126c43f4117822e106420f8a9689e7071c0e487af11b21fe222bc9f700f62f92152c80109e62b4213ac2a508ae09d41c648c798f227ca105c20f0415205669689c3102a34ea312c24d057d0d463fc83511001187e30f862512391a3e4f588e7087513fe4f7826909fd14f625c853c81ab02fc06a88c68cfb145c3474545838e151433e477b8f522ea232fc11d16c900e6434865f00721dea2fcc0bb007e17e25d4c67f103d2d6e4f5858b11ba1cdc2de860688b327245d48144837f134425b41bb837e06ec22c84b6965f0ee433f89ef043a0822576c1a913e231145764b0186f61df43b542cf81ce13aa0d2c5fb10bd0596167800303490586092816102ca2812370c6e102960e1257cc9ed13f2195c4c289150456315a542c8d9104e2a12572c4c501592a0e47e89f0942712e416f8a1291d317ec4744a75933a268c49f4a4d809203d250ec9fb089221623fec7fd13f5134e1ce84d2941f27c42b48a70901b203427947fd877a135c14e829f0892113207ec80d0ff903ee4fb89f517be010c1d4807b01f60c1432a80fc93cb27d44578b2e932b0b9426a8a42922b27e432b898510ed23964f480eb01da010c4814211930a0842297ca7f0a851446288852f07b923360468a6c903b27ac110821d18be18121fcc3f907d120564e1881d102a34e2443c9a90ff1220e58683211b2519f633e88868f631ec4605485993f6303c249483b93da19e434f482b85ca26f23c2c057141e1fe23aec9f514ea1d3a3a5c239046e28445e189ea8ca7194c4ac89208de30e4c5ad4687816a30041eb465193ee27a44fa837d11990b8e4fb82e3107511464f6899508a110b64f48043085910be4f48043085d09fe47f827e82ff2be40bf46478a8a287221cc91513e10bae57289ec81470bac051418787ce061a07cc1e30c8d03ce07980f887cf0f9c21c45f9802229322f5c16b1105169632889ec8b1317e44f64587987e27b22aacc1913e103fe10d80fe8a6f0af4472443b887627aa226cbfd13f50f263ae89f6870f1cdc2d240ad93f614dc246408985d2022203ac0ad00e902ae03d80aa81030bcc0d980b701010d964f98a830de10d8e17883c880131cec004435f905616221acc82b0b0d0c9e0078326834b0d646c44105870e2f82052c01f00360512046c0250042051201ac7e30a69009e1b2835f06c6))) (q (q (ReplayFast.packedGroup 6 0x20c41db85fb183d17be32b89d48bcf27ec25c83bd0eed142e2708440823722e42d9822100ae142c2f385ef13d6046c05880f498db27c435f86fd092d09764fa88b91306097253cc66b0cea34444fa86bd119a115251ecc05147a29e23bfc77f04b11e0e4d08782895f12bc24e84908dc31c6437045038a0627c254bca9713f131ae4f5822316a903ae1ea85d701d5082e267820a8e9b17dc4dc874c828305bc4ee400f801e214c0a046018cea074430046739a3619ca634c2210e6e07fa62fc833091929a66b48d6b0d7a35844578d10880b1004534840485930b244fa4bbb932226d445b8bba9237267c48d46ef81621bba62ac5f710b1314e2358055072a31ba57fce1312aa3852301c60315fd1f7661d8b930fb931466028a7917272e4c6964c4b936627e2624c28706f108062df87170401311e4df838498832bec2734a4d8cae27e2338c9ed132219c24d8c9eb022a29323dec7bd050626c25c0c3b903190ed61da8b811826199261fc0cd044607fa486cc4513e22ddc48686ab18ba2f4a61cc5f7092530c633f8a8a97731694155838d10c62ee260ec4f90605306e4f780550446029a60cc9eb171e186416c4c1598020402605c8d51156229a5f9cc010cd52fb61c281990a1d1d864fb89b90ec119f633e89f4979b27bc1118630974b12e41358bf28cb71ddc4f885f70cae196a47ac8f513d92e863dd8a7a973f27ec26b878a884f01542134811902223f227bc4f713dd0ff61fe8b75832a13de0c784f70296012427c43fd93de117c3c0837907fa2dd25cec8d9106e226a37bc9fb05be1bdc250877690db27c42b789b915711e8e3d1886c96c727d428f88b90d61263e68889f5180a29e45368d2d011a2d8c68c8bd5131d04060808b811826302228bc9f913da2a2c58b85170bf52c266008666892b1e9424a4b0180161eec3df86991749146e37c851a94f335245cf4a4f9a922e823eecd490fb928e66a38ba08fab28e43ea4a01947234ca490ca010fa9110e63e8442921b31f45e646878d0e314a05ac0b518a51eee05a8c54801702d40054669949e19a2335ca4f0cd5199e5278c50876b0ed433343ed876a0fb2080c1010ccd0d7e1af89ee8eab264449044c98eaa0dea247c90d0f7504fe09f89f287cf005424743cf8d7e1322038c07113dd04e61f381388377071c1e7416782ce06ea3c2c0530f091ebe3d78b00934b29e44f8498d934a27ca4c3cc0b13dd02ce14180b2903b26845f6465d85b62c22269c65d13d108a611484d28bf326d44c6454584462072143c2870bf107260e4854481f3086c07c42ef973a27aa01ec03d13e9004e177801284b7261c45e825a81ff078c07f45378a6e27ca5b3c23316cd2f7e46e8add114d248632b88630eca26e44904a4b8f3e292a5edc4d51861131e60d81d117b512563df84c687df1a1c643849518aa0fbc5ee8c45136d2e965ee83ee898f131c1f747b793da1a1c0058c4518a61efc22e87d3174a26da1efc7b707bd2eb601f816d01970a3c0654ba5990e27c46098c410cfe1a645d28c5d18d231fc0e88bdb183630041eb4ba782020fb25d2c101076a2e441c38b7a971317ec32043df8a660f7a34cc9f318b61aac43841d183a202945a88698892b002c62a87be85bb0b7424a48958f7225ea23cc4791129208641089f48d4f349469686c48c532e9c3148ba48a1f1a9c4f640eb93d2143c5c480ea936326c44fa4895987222525bac04f07d12c261b68b0896931c840034acd969227ba189c9ef03420c4a4d2c9ef043a06a40b78bde862727bc11689a4857b0af4189832e8b3b27dc16f859c93a7010c34f48fb93f226e44e94829959a27ea3cecbad13f51c7635f87130e390ca647d882906521e7212cc2590ff115b64f8856d17612c767098e1512ae108c22c89ec8d8b1b144e14afb95f627ea34bc5c10b6607fa233c9fb05da2c72227c8ff13e217ec5c1887e888f270c2278b930d2d02ce1b780b287430e84233844696d32da45ba4b3f93de015423588ce84cf099c59f462d91f218b248ec9f5132224725ebc75906f5004e00a801317ad303e4f485690a75302e02a8570907727b40eb81c71322145c41d4bdf93de27cc230813e96cf08ec533463193de0154560448b93e21c9431843018916120c1804b619352118455a43e193da26141f04acd877a2ac2367c7b316cd131e4db8bdc896f31144db403d93061d6401e420394fe2d82013c0270d9d07f62fb8a6083f311bc25b41ed83e607f40f68011802e00444fd83c3098d07b610181f903da2b3447089ea959b27bc5ef80c288132974204413f93de14d4544813f00e113ce11e84f28faf0b7c1bc844915991f563ea87d7172634c25b9c4b916e52ff662289b68ccb0ed433246f7897203c43c0451b93ea1bdc31e851a86ef1e84491435793ee01ec1ab837706092fee08b8a570b52052c5fd474d90b627da088c4db022e098c2d4408582260214088451b8a361d32467c9ef02a6233a00fc025003e16744fb493993f21d7c49c874497cb2b7429f4aed990e2bb45e64be198362f6a5e1caed08851d163a289f896fb27dc0788a2096b7169c5bd4b35851608fa584c02711112b9639c893e9597016c493818e953b25c440f83c6941f2a744fc49d393f223ec4cc45db93ee209c2ed477593ea147c59a471588d61c523b5c5fb1229067e4fa87a913da) (ReplayFast.packedGroup 6 0x1a646278a5b0dfa319461e84750fb208543ef830d13d22dec20f89eb044627a41df89b101560df44e983850d12052c0ef8aca883f28446878bf3155a107a28dc9ed13e627dc12e89f8861b1bec33f871d0d7e21ac12d8ae50b3622b45cc425d8cfe1ecc08d87170d7e195c5f482510c822d5c4d188ff145a035c469893f092d001e28189f513061e8438c86bf117217e412e851b08660f443a689af0ac222143d3863713460f943ac803d0eba1d142e58541061a001a2cfc61b0b3d10de6928a790d2610da024c0490b410ece6928c270765107e3378d25170a35847018d75076634646c08d2d1b2e107c59686db158a270c705801b046220945e486ea8e371ecc5f846c584da221a28bc6750853346c69686c485b730dc21b418785b60e4c4324139830e04e211dc6db16e100966398b6718e1008e01280230c0508c6118823314b5007611c823b14b5006e00d801d0c05061e5a881868767301461b88f2871f01a44fd423d93721c5c32b887f05560e3a0f9cc01076907a65a68144816f1674126814480d302dc0d4806913e505fe5388b4c80d327a44f681e9017e19fc545823d190605fc4f587b3008602dc02b84b907260bb44a0806903e62f6c1d989f7185228220f9c67f01ce2d745ea888503e6196a206c0e70b8618740f9c1db0acd07a64f68c8302fe1ecc33f8a8b047a02dc073840d077a07a4542876713ee17ec38f41e993da320c206867f0f662d844f580b713d2015c0f489ed190605fc0f981e303ea20c421441f38eca26e44f6867f0a2d07a64fb8a1303d207cc0b7871a8e3f12e416f87770bee133238dc0f501e6102a206c7b313da19fc5b0817f13d627a45458043047a261405b805716ba30b45ea8855110a1fcc1d285c308fa2bf444f81e903b606c40f88795014e103434445f9916e17e2364c5730db119e63dd8bfd178515967098e15161629444aa861a86770b7c27c833a88971be422544a5965a117e72284a481cb03944f4440d93d6284c25c84db0eee2adc17d845e876727d43d4898313ca08f43b288af0e9e1f943f083b3120223fc5168846876727d43d4898313ca08f43b288af10be103212bc41d1891094638d8981076505fe4f687170cae261433f826f0e3d02de0bf825704a202dc4f6407980f22b220bfc679137205fc02b89ed0e2e195c33f8a59047a1d5464189f30aca17ec59e86408acb1c5c36485650dad1c7e3aa869e816f261405b46798e3e094433c471f82fe1c7c4f687170cfe29643aac23d13ce10b238fc9f700ae1ecc4f68c8313e612ec36a8b3d16b919e661889ec890b1fac3fb8978871f21bc3aa424f8bee283c4ed82ab0c49092656e867882ff121446f87ef13061ea425c824902fe260c25c82490f521d9436a89d512f21fcc38f417f88fa0e3c5ea85fb0fe205fa124c7a9049e09245248971110a317a3f7c8df090a22bc3d9898318821c7c3f787e10fe630cc11e8be31326170c5a288e891bf27dc25c879f11be27dc16f84e691bf1b545ae89ec8e27289c30440078e261cc437a800690ab1e7c33f8bd50ecf170c5ce40b78e2e19fc05b474189e21d9a2f4c9d11762276c42a85e88dab221405644cd93da1c5c32b82ab14cd121622688850f420bb42738b5d13d910c62dc887711d910be5498606881b237c3a08431090a10ba062c5b3018a00dc04f89ec818b0c9c20689f302a600dc3b480c50a661332206c40d064e27dc36586d513f1299e4fc89ed0cfe261432b891518ad24363a38a6716fe299236ac6c91479133626683b715e9103601b849913d90c9e2d98037064e027c4f64327806e27cc25d815303520c9c20686d513d50c9e4fc89f3035227dc19386c9105228f2193c037093227b2050c0a1064d211e1db8846881b133420646e180ae05540c646798afa0dea2f7c03b1219111e2238d688bbf1c642ef86790bdd18d6600866683772e9c5d089ed1802199c0dd45ff91fa18d22c0c9f911f216022cbc7e50fee165a2f8c58510cd14063598b48881b16cc27588b30be217fc370840d047a2afa266c6c70d0630aa01bc057044200dc07386bf13e631444fd81530a0231d400084cd02d531d65c18533118227aa62ccc6503a1314601b86c9147a27e235dc3ab03321aea31ac63507192f9e3a285f705fd2f564c185fb12e12c3668c88148b2f34ec2cb4a3f8e3227b451e86570ac2129c50e4397896a0e5c63a4a3d93da261432b864116ae23fc3ba435f8f6619fc1af497f984e28f20e8cb7703a224320c5cc5d031627ca40acd11102923ce68c8588919b11645ea4815919a20544e48bd2919b34444fa8d2d102a270c4668bd290f313241c6477593da19e462c475384ae094434e450993da195c28445979a4a2f9a2c4ca0118a1062e62288f30315110e43c8752806f1ecc01b41bb98ba31944f98c3d088607446228bd2831724340e88b76806f00dc4fd411b933a25fc4b94037831627dc01b84d713f227b433f87191642195c5ae88850bf61584253885a806f046c0dd89ed031627dc0b787190cfe088402b89f914b2148416f84e715a628fc0d981f30892138401b41bb93f227b433f871916422d7444285fb11fe1d340dd411b93da19fc38c89f51172165c28f89890eea046c2c48b0c98df15a45324c1f834201aa338c67113d9062e4fc89ed0ade1c640c546718cae19c24eac9f91372)) (q (ReplayFast.packedGroup 6 0x2b3c4068afd13ee1e540418095013e079407484b102fe136a04fc6bf110a12e404f417f8d4205fa04fc0ad0cb6076c25840958296066455340838cae077c0fd81f10d1231544cd406993f601a4041809f13e627b40038c83005602540a882230c6102564fa8ad113da261404a89f7083a2f141bc82230371027e26b800711b205bc04189f30d7e27b432b8717077a27d403484610cfe2a2c4c287b3008623d4137809f0f661d9c35f86570e2e209c5a082510e3617140d28a75092d027e4fb822706fa0914173800105160ae415f8b3504da027c00387b313da19fc54588d90d7e1c5c39887390e162e642ec838f10020d4440c821f117d027e04f84990b8a28b41c7842d16b2192440083510a520554169853918c21aea113c9f5077a01a45e289f70892132a0dcc9f513da02544fb837d00aa0a1432b871713a623d41648191044e136c1658c1e82d7045c07a41378cea2c745e9408393da0e0c1de80690106025413389f7011205ac59f4083870611841de84bb02a62b8c29a8069151227d40b784d7000e2364136822d0976054c4f686570e2e2f1423087b3154202a41af83850ff20ea40418965037227b438b83bd10a604dc5218a66837307146218c6d105227da034c9fb070601a41de898c80d3001c4f588dd0372135c1938068877f2f9c3a3438395d627b2192c52b085906e64f585bd087501e613b869c800f001c03c83bd13f501e61e0800713f612e420f81b913f21d344f686570e2e0f0400386bf00f227dc04a867f130a09bc60b84cd0aaa0e3c4b286430ec6282c20441b993e6087454f8153169606a419281b880f31afc03c83bf13f21d344f686570e2e0f04265899b15de076c1c1837d0cfe2a2c2ea841287070f0435f89ed0e2e27e432b874d0556276c26581db00f2266c1df89f51322195c38b867f151609bc4e7838311d5107e4f68aeb13f10b7616e8c4888131fec55487fe83c723e4266407993d227b41e089f913f601e44fb856f09721c2405e865a80f301e44fd89e913f227b432b87170782001c16f80bd0e9a2b4c265860b089215841d185fb099901e61e089e9081227ec19385b313da27e44fa80791322147c60787a91172078c36389d9116a177c1c6830b0e9a122a204c9ed0782001c4fd82ed153e27cc204841f17b6320c4f5441f881202fc1e089fb05da02f44fc89ed0cae1c5c4fa874d089a19fc30581db1076133452c85fb0086159a204c3c113f60bb405e89f913da195c38b89e90e9a19fc4c2860b099a297c2b085fa8677000c52e833b073e024412943c1800e135c4fd413998ba04e2094c1290f1d01be037878e867b1e441c2433984de2ee2042c39b00aa021218fc9f51312067a186c34914ed08f65d18c63047907ce5858aff081e15920f6cd0f13ea34943498c0683930e141318408833f27d445787048047008c4668c10822b34643c6402183e60b6431a8c588037006c3cd8a5b0042276c2fb8b6480f327a42d989f50a7622e40e4856117ae236a031c42713d5001e03189fb000e01e412e84b904d611ac0f689ed0cfe320c4f58c6b07361ecc08a89f9130a26cc55a8a9d110a23fc480814b0cee28b452e82ed0fea2bf2031c9fb000e01e412e89e90b6627b4003807913f226144fd84b904d611ac38a81ed0cfe1c5c64189eb18d601541cd87b3067224cc54e83410296067c0318507058d097638a89f30e0208740d483c31196231c1bc407993da01e44fc421f935e26d450341e993922d440f441cf980219920e5c8d51156227a0c3cd75030d06be20e84bd1891061e3c981211b01058e6ba87e90fbe36041908d5f11e5048651c8b93149d009e5af81ae800f001c4f6807913f1001e00389fb0352087425f8153004e07ec3d981210b7a27e44f683c100e104864fd800702a606a425f89eb011e087c0e286fd13da27e438b86bf0cae1904442874d0c6502e60b181cb039e2fd2013c00713f606a425f802713d227b44fd8709091a221432089f8804f001c01389ed13f606a40088153043a12fc3d98c83118e29fc03889f8804f001c4fd81a913da19fc1df8153097e27ac04787b3038a02e44fd81a9097e27ac0a9821f13da009c4fc825d0c821b544fb40b993ea2624425846d110a2a245718535153e0c7c09084db15e501c633f864116c22214571807080f323e43204007800e27b457589f8800f27cc4fd89ed061a146c4fc8079000e27cc4f6830d0a3601e44fa87a113f612e426c89f905da27a405f8c830cfe27ac1c98223067a26c40c3864116c2052c44286d503e22b2a03cc079017227e44fd84d905da1afc06686f105120a3c51f40b9990627aa03cc36b13f2261432b89fb05da12e426c80a10cfe1c5c4f4807913a61d3461c83c303b6107c05c451b861a27b44f989f701aa27e220fcbad190627aa06ac9fb09b20bb438b84b90d7e195c4c289b901aa26e438b86bf134a01e206ac9f50f421d9406a87e3118613bc226865b13d2076c2b689db07aa24742fe89ce80f3195c4fd82ed0972136405087170d7e27a405f841f109a2eb41448a6b089201e220fcc8313d50c364f6867f0e2e27ec25c89f30d7e1aac62d8d251c8a388c6ba8d9f0f66320c08d89eb17222e9c00587c50a360c8450989f91bde195c4c2864116ae2d8412e888511fe35843a6885b145a305425387bb188a276c155863307aa) (ReplayFast.packedGroup 6 0x17c4f984bb03521b543d989b280bf01a400789fb05ca0db4015846b13da19fc5458043130a23d435f80bf190627ac1ca8055181a26f41cb8109128227d41498299023203dc2848c2d143a020c24e84a108e100ae00789ed00562214320402b93da003c4c2867f103a27ec034805f01aa00ac06a805f13da003c4c2867f000e1ec45ab86bf137227b432b871710fe125c5de86e3085500ae01584d901ce034a015c9ed001e2d5c32089b90cfe2a2c02189850cae1c5c4fd806910fe113c1b480ed08da08740d4802b03be04fa015c007005625f436b40ed86e60dbc33e40d593f6017c03489f709b206a4558405f93da1c5c007867f13e62d5c32088ff01da017c4f680d500d103b62da814e80bf01a44fd84d9000e003c4f988d900be2bc451e405f93e6001c00789fb071e27b438b8069017e27dc3d982e50c8223fc5ab867f1516010c4c2865704de03cc4f989fb13d627b438b80690d7e02fc4fb87b30cfe261423682e506da2a2c02188f50cae09bc5d68083012a03b41b685f718aa28740ed82891662017c07440ed933618cc076857511f903ce4fa883b0bf628b456e8249081a292c2828c550f8e161a02fc0f3141100d64fa8d0f0229003e034800f09aa27ea007c00f077a27ea007c035001e27ac02f800713da1d941ac89b90e2e195c41d89910bf6179202fc9fb00be01a44fb803513da1c5c32b883b132204f44ca8a0f0eb22e0c0f140c58a1e09bc610405f93ee01a401a813d13f61b2c4f689910cae1c5c4ca8633055619fc287826f061618942308657132a14d402f8a96806b27ec01a813d00d2039c0694035806a03144f689850cae1c5c4dc88f90cfe0ce2062c069027a031407380d2818b00d44dc89ed0cae261409e84610a6a1c5c33f81b9017b1d8c4ab8608806b27ec01a806913ee0b9405e89f700d204f44ca81e300d204f44fb899505ca27b432b871713ea0dbc00789eb000e118425d82cf0cfe2a2429a8985133618cc13788f5055609b4513830b077e18241c6833512d60314140885d10a61b52062c8e7100100d6062838e801f27ec4f681a31322067c3b286571372003c44285e4801f068c0cf8007001e0ca40f8400f93da195c38b81a31322067c3b289b9027a01a40038461006a19fc137869f00860794172882d05f20bdc1e485eb144e003c2ca41f193da195c38b883b1706264411e41e593da264438b865704de1184544826d137200d43b28007059e0aac2d284770372289c3a041a3834627ea0dcc26f055616941c641a393ea2f6c034419f827a01a432e89f6827b01a409e84d513f504f64fd81e5034606e40f8821f13da26444dc8007104e22ec09e819e843f2f6c03441f180d22f6c4fa41b980d207c43cf81b883e3068c4f989ed0e2e01a40dc89910eca26e435f8bdb09de17a20dccbdb13e9068e4f9806913ee068c0f889eb037227b20f8c297105627ea0d1c1a303cb27ac4f989ed03731c5c33f86a48347068c4fd806913ee0b941b68888834701a414e829f034627d44fb89f3000e27ec17288d913da1c5c4c886570cfe09bc35f844918aa133415589db12ca0dda0d1c06917b627ea0c8c6550a6e182209ec9ed137227cc38b86bf13b5041e25a822f074102b65858aff1576278a034c9ed0e2e195c034867f0a1e296400389fb0f5220ec4c88107027a1dec6168bd516ba087c4d4847d110a12ec0d481b9015904f60348107000e27ec26f89f7077a2e7a083c9ed0e2e195c034867f0a1e296441d800713e6087c09e846b13da27cc64189eb00aa001c38b867f0d7e00ac32b80690a1e1ea441d89910bf207c409e846b13da27cc64189eb00aa001c38b867f0d7e00ac03489910cae09bc28787a9107617e411087310e7206440b7857105ea041c35c859316b2079456e81a283e305bc5e68223183607c40aa88d111562d6456e88a4843f1c5c33f86bf00561ea44c885f9185a2f541a988370b8611f430e86ff0e2212cc38e83d511a213a44e78ae5135e262a0d1ca0709d222ac452413d93da27cc64189eb000e1c5c33f86bf00d2264432b826f13f61ea441d885511b2137c3b389f7034a11841de81fb074e19245ac8155043e27b433f89f30d7e001c03487170cae20ec3d4876703f62d640aa8649074e27ec42a8aeb077a11840d284df13ee236464189eb132209bc2878221027a27cc4f686bf000e01a438b865710761ea43b384df13f621541de85fb13ee10f438f413d87d2063c02d8a8f009e068c0ce850509560ea45f68ae3096a12b41c0813d07aa29c210fc16f09ae088c1f48a8f009e141425585830c7e0aaa0fdcadd10920dea0f8c9f313da15c41f481bd0d721abc0aa859306ca1a344e2893e83cb27cc4e08b2482e712e40888b54815f01540b9829b015d06f64f6851d11e105fe4f6851d1119027e4f98153155501a60348685000e1a0c56e88d90f661c3c44d40698f6601a2038c85104ce0de2034c069013e001c038809f00d205fa038c9eb11ba16f406b89ed13f627cc4c2881f16ba12ec4fb81a90daa27cc25d815303f6087403841b993e608740fd813e82ff27cc11689fb0976054c55a89a913da26145ae88f5103e2214189853515c606a40de8bf71729027e03489ed190627ac35f8717000e19fc01589850cae09bc47a89f513a627ec46c87b317d218dc5ab8767135217ec47f87750b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c5d887571372262c37e8ba70f7626dc5ee86571a4a309c1f781e50ada269c52d8c3b01b612e44f58223016226c44f6898500be26e432b82df10ae02ac3048b1716a622142fd894901b1036e6af8d69041e23144d884b905920a7c09089851c46036c4dc898b13da16fc3ab89850cae1ec41158903037211dc3b187790bb622a44588a7512ee13cc2fd40db9aea061c0d18d7d01b61a0411585fb0eb6179206dce0304de1724240849b101e062c1f180970cda386c3da8dee81b30e8c3ce40af801e27ac02f80b1044605a405781b3013e081459383d5001902be007816d02d227ac4f6898500be26e432b8e231c062e44600810107de321c5d387bb0162088c62289b717ba07946928a1114fe21442608011097200541348949153e039c5768d5f02fa27cc62d89d1042a0ecc07a8def0d5621b40898b7b146a29dc33586090cea09543b28d1b0d4e27d46888d6901461e6c6cf86bd0f0e076c59687b51c3619b404b83e30946208c23187e70d36058a02fc05f001e27ac05889f7044605d426b8931036605bc27d80d90e0627ac02a8465041e135c0b7822301622d540fc839b01b602bc56a83cb04ca110406a82c702b22eca06cc9f900be003c4f580b113ee135c49880d9021627d203cc27100f103664fb800f13d6017c05884d7126205bc4f682230a96041c27d80e702ea06cc32b89f3118a083c2df84d702de0362083c9f900be0ef4230800f13d6088c058816f09f6083c26b8127020e2d7c0b94127801e27ac4f6898500be0ef42308e031ac22e446008101174e1eec0b784d7096e02c44988bc307de2bb43ea82150446152c4f986ab13ee05d40d98c5b01ce13ec10785bf118a31145088c8707661ecc19089b105be12e4114874d0fce37bc14f89a7021627d468782991a322dec3c6866b1ad219d45ec881308c61e1c40784810f6a386c0bb8103012e127c70b8e071bf22c3c6cf836d072621141b3410b978a2b4c22440df8b7e269c155892280bf27e44f6805f0f662fe206ec7b90f9d02264c287b30539017e4f589f700be022400781a913da27e44c28223016212ec00a808f0f6613ec2a181c50216134406e845b142a0584442885a81bb06a425d808f038a054c4678aa7009e1934428816102ba14d202fc9f900be27b43d98bf881b30b7c4f68985044612e406c878300ae1d4c1fc824f10b50366164815f08b60fec1fb86f680bf27dc00789eb044602c406f805508d6060426884cf05be12e400a839b16aa017c27d80d901ba11fc09383030286102a0c0c0df08d627dc00789eb044602c408389b105be12e4135801516aa13ec56d80d901ba083c08b805f0802120c0a58c1c81bf380c0078c8717222e9c4f58c0102021eec34c8bdd1602316c6f78e231ac227dc4f682230162284469281e5042a060446284fb041e31146278c1101060c844d887e701be13642688d9f053e304c3378c09101e062c08180970cda386c3da8b2d127a2f646ba8d6905ce236460087b31a4a0b2c5bd829a81bf35840078c8717222e9c4f58c0102021eec34c8bdd1a4a088c058818109f631146278c1101062c040f2821513ee0c843f384b905be26c410788c51c0627cc3558c5b1bde27e47118a1115b6028416480e703660a7c16e866b16f6037c55b83c304d2252416787810dee106427c42e79a222c32167c00101c216fc4f689850cae27dc57882cf13ea2da411584a70baa240a16ec9f70642358433a8d1b0d4e35a45ec8463101e062c1f180970cda386c3da8b2d0902367c3c3836d111229ac410429f93d6278c14f8146859f27b44c2865701fe2bc4397868103f50b2e26c80ff16361eac56e418193ee00560b6816913d6088c05884b90fae00541e182690c9a2524250817d01ea045c1ce84d1128905f60be818107fd0b261ce8942857f118c240845e853f0e2c477429d942a04fa14dc101189e27cc62d8c110d5619ac28b40e381c6038417f856a853327d45b186ad09e10a5e4808bbc801f003c4fc42938b56025a145c09702050a1e6b48250843f062c10f4283812e0f8a128c1a31afa19bc0ed825084cf300408042618cde094212ec7df180a19bc49e8251901e2cb45e5423d8fbe24f433784a4845f062c116ce1b043f087c1f141f583162cb40fa83e2844f2b9c04b421f8cda025a0facae9012d07c649e87ad012d079669287d9186e24820dbcd93036d078e23d8e0c83bf2b1440b41db9b0636620d1cd810fd1002e00587c4833f1e943e2419180161efa0c5ce450f2d05de7228798812f391404b416787aa15720afc3fd13dd053e0c889f8827b141c16e41198c420efa05cc15f0171028605089fa801b0034564411583ea1e8a00bc01707cd025604a89ee817b02f44fc410984ba27ba07bc6bb13dd03ce22589f281db062c4f840d585be12ba069c17702cd0346034866881670034143408392fe0eca034c3b50ccd017e08b846b04c2052c201402b842a1f9a007c00f13f601a44f6867f0056017c06881ad13e9017e4fd806909b200ac4fd805f02a60f1c00789ed0cfe1ecc4d9405f80be00ac235800f13da195c38b800713f601a44f980bf19062c544f58083072a0154084894101ee034c4fa80b318a60be417b8a7f0815034e4f6867f10761ea45ea405f93f601a44fb84d900bd020e4f682830f7a27d441d85fa80bf003c4fd89ed0cfe) (q (ReplayFast.packedGroup 6 0x26fa02fc9f706da003c05f8a451bde0b7c1908d61035227cc3558c4518b6067c0d981b11c06321c0d68a6b01ea017c6928b8f174e02d434c8bdd08ea079410a807b077a120c1e188511c46115c53f803f13be304c56a8147020206cc42883a309060ef444287b313f2261432b89f705be06a44f9800d065a0c54510830104aa09341ea8749070a022c5a9814b0f5e101433d8156820335d43ef810102f6308c5f08aed076624f4231880f03160f8c04b866d1c361ed42408d7d1ad210a433a8bd318023022080c9f70642358400781ad035231140d881b301ea2e3c5d380b50d3227cc3558c5b033e321c5ee847503ca08543ef8d25017e0b7c52284fb180204046048aed076624f4231880f03160f8c04b866d1c361ed42408d7d1ad2047c2148b7b0cea03845e9808d16c9055e4d4897480f7003c0d687b3036229140d980bf13ee0b7c02f839106da29ac50d800d11c227e44c28657035227cc07384b915221ddc06a879d0e9a29fc250803f13be231456a8a0500ae116c03d8157189a056c139860880f716a41878407030a0a941368263029613ec3c283850b7e269c4c582d300f618f415d8305117e09544b18b1684e70954161417389ce05cc132ce230cd9018e3dc806284c304343dc822b00c5093e62e8ba1098e21c2123c16f02e2207a120c5a71531036e06b85b701b508a639a873b140d08162dd883e83f327e447f899883eb06a44f9858b01ce06d41b280f309fa0e34369808b099107262db857c837337bc4dd41ab9382271427a41a38f421f3c0c0c22b0bf605f62dd880482eb1b0c3608875045614cc323417382ee0a0a011cd250d322f740f28b85042a1f7c337880f03160f8c04b866d1c361ed4596893d0766008c602416b8f662fe20b4c085015e2ad2097c147025e278a0b1c101174e1eec4db8bdd189e3044041811f050d0586404863a82bf2e3c31482d916f6169c46b415984e6249434e411f98b610a414d811f0ce9048613d80e88013268c00440158d02349400a82e6823f047c3a581208287159c0d5412791ce16ec2998544824307a45e94107976a094c2b985cf071a2be403e8a030b1a0c942bb40db84562102057c9a9027d02ae2db8b9c811720dc5184085910a312a031c9ff0a59017e1b78a6b06cd00564f6867b15ba21245b7400d93da017c00a800d13ea0dc2006c9eb001a003c0588223162227cc00a805f13da018c26b808509f616fc4fc86571372261447c856d0eae23ec57c408593f2268447c8ab280c7003c00689eb0162088c031808b162227cc00a805f13da02ac62489f90002195c4dc898511f22684507825506c62acc4bb84fb0e1a16fc04240ab82d206c456d408593da1d5c1158120804f27b4392830904de17fa00ac01513ea0034235805f13d627b411180b1131226c404289f90cae26e43b287e30c122d4c33b4015801a02cc23589eb044602c41cd808500c609ac38a808b0982312442885070482009a006c0ab13d6291446080ab09ae00344f687b317f227e2006c9f9001e27ac11180b1001a13ec62285bf0d5602ac26b84d90f66017c60089ed14222e446438657137221b458c856d0eae2dec0688b77002a036c6ba8b91174e003c4f58c0102021eec6438223016213ec6228495136e2f740f28d25184e03644f680ab09ae136460984d1099e23144d8829f1c0616fc3d98d9f1c46017c5088def00ea0e7c47781e908f2346c21480af030e068c13040db930a12e44f58223016226c4557882f106608ac3e7821112062d844428247012a2e1c47781c880eb27b44c289b90cae035c452884f0bca174448088ff04f100564f68757130a1ecc20a87b104560a5c3e7400d93f2041c6ba8b91174e003c4f58c0102021eec6438c45092a26dc5ee81e502d205b426089ed0156135c26c87b302e2046c3558223016226c46cf8e23099e13445228d2500be28445fc886d156a26cc7018b7b1346221425c80d1002a036c5bb8d5f00ea003461380d90766051c1ea81a317621c843938411127a2cb424d880f0316040c04b866d1c361ed46f7410793f2017c05584d909ae1ecc41388d9114a22c45f8841513d627b40b8811b02d2133c2688a4501622fe455a89b3002a268c53a8885120212e408380db0e42003450385c707aa27041d8890b0ec1044e5348250820f27b432b89b9130a1ec45de40ab80be27b4055810713ea0dc2083c11313d6003c111810715b606c45e28bc7000202ac07380b10a9627cc27d85bf00be27b44fc89b911f215b45d18af8824327b432b89b911f2261419c4113801e27ac111810715b627b402f80b109f616fc07380ab13f21ecc4d0862d17461d44115410b984e34640b18d2d0cde270c407818703e9041e055816f13da05c44d087b30c5a27e207aca6b109902ae00789eb044602c4055817502de24c41de84fb0366083c07a848705920bc45fd8ab681eb003c4f580ab00be27b42f385f713f2195c058822302de152c4f989ed09f616fc0ba83bd1262039c35a89a713f21d5c25c8985063e2f145e38001129202f44f6822b130a06e2055c0ab13f1036e4f58223016229fc134894902fa05aa057ca39015e048206ccc3b0fba02be3498a1e81572e4400789eb180202c41118c45142202bc2a58c5b00be2b6c07389ed09f616fc4d28b7b0cd6321c0808c4f182227cc35586751a36) (ReplayFast.packedGroup 6 0xc840d489f3036606c40738e03001a02fc1b6805f13ea1ea401888e1005a22141de848307862144711845714fe0e8c60981151132224c04287a70cf62b746ba80e313ee0c846b081a913e61aac6228c5b033e321c687845d13ea1a4c69287d9042a1a1c34c8bdd03da1f9c49e8463130a195c07387590cc600f41e98b7b100e18f407d810481c728ec2c2827d01c62ce43778af704a6154c3f28105054e1d7c5414115801e29140d881b313ee00c4016888513f20ef4609885107460b7c1b6848308ae388c02f89f50f5237bc1908d611c0600340a780850cf627dc1908d61035227cc3558c4518b6067c6438d0f08ba27d452281b1036600c43498d250fb208544c28c130d0e1a645ee81ed0fce388c05f87a906da195c073822b03f604543ac87730cc635d427788fd16f624f423180fb020a0abc51940e39ac2321c0d48c450d0e1a645ee81ed0cae27cc35580e70b7e038c3a18c0116f61be41eb86650291053e64381a9188a1a1c34c8bdd03da27cc355858f16f630041f686650392052662281a918b6067c6438d0f08ba27d43498d250fb208543f38a45146a07a45f08aed17a600d433a8d6910422f643c382be820b1a445d489ce81f727dc16f83211ac231140d48c5b148a039c64385bf0e8630041ea83b50cca0c0c5768345006a11646b48bd31afa19d424088210f6a1cfc41181b701bf062c6fc83e31c0e025c70e866c805b003452281b1036627dc01888e1017e017c4fa87a913f2261432b82df09721ddc3a6802d1132224c50680fb11fe04144fa8bbb130a195c0d489f301ce00340b78171034625cc13e89a3094e1b6439086fb01be2a0a082c05d030103ee4fb8a4513f2195c4c2874d00be02fc4fa87a9036206cc018802d1126283444c82df09721ddc00688e107b20bf4511825500ba08ac3e780fb0ffa2b5a06fc51d032501ee0d9844914fe0e8c2fd805d8cae003c0d489f3148a039c006858504fa2c6436c8b390dde094c5414031834e2a6a016c9f7148a27e43a680bf00be27d43d4836d130a195c16f81a913e6039c25c800d11c201ec06f8d75005a23fc48089ff006200344fb800f148a27e447f890113fe0c846b081a913e61aac6228c5b033e321c02f8d0f08ba27d43498d250fb208543ef88e1017e1ea41b68def01ce380c1d185fb0b0a163c0b3857d16f630041f683b50cf22bb40f68035127a35a42318d7d09021ed441180c512da258c71180fd03160402018c79d04d225240188963045603f45b5858502ce15f451381490c121d7c1c683ab134e0172018c00d13f223fc48089ff13ea1ea40d489f301ce05f42fd858502ce15f4062402d81be003c05f807b118a27dc16f8a4509721ddc25089f90e9a035402f89f5130a195c1ec874704aa00b41348949047e106c1ae8945020900b64fb82df148a12e43bb89f90cae017c4fa83d904aa26143a6874705fa01ec250836d017e06a44f980e7001a112407d867b045627fc2c28a3102ce15f4182834914ee0c3c5048945005a00c40ca856703a61682080ca510459031600688e113f227d45dd800f148a1ea44c28657035227cc073814f13ea27e42df89a7131609bc27880c511d6190c4558100829f2ce437789cf04a61a8c0ab891c820329d440140fb801e11244fb8a4513f2195c4c2874d0e8e017c4fa82df09721ddc05f88c509421ea41b681b30362039c04584fb044a18dc3fe83671436277c62685a914ae0614187826302962b5407d838481eb1be436440df80f60034470800f13ee29144fc874d017e017c4fa87a906da195c16f81a913e6039c25c858b1092053c3ce894901ea24044ff81010d02258c115824901fa2dac0b380df1246052459c86ef137e0eac19e82ee820300344fa8849120227fc0d489f30b1602fc3d489f706da039c0be85fb04922bc40b3815a81eb27dc16f84b9148a053c3ce826913f21d343bb805f0cae092c11f87fd02021a0407a414f801e02fc03d88c513ee0b7c52284b90eee12844fc874d00be0db44c28657074605ec1d189f513f221240d489f3001a162c47087a9130a195c07389010bf627fc1248af102ce056c4b180fd114e302c06f89231672276c0a782bd05661a2c3e083af035505ee3a381010ffa0d9c50d8391065a31342d4415b801e06a44f9800d0b1623844fa8bbb148a1ea44c2865701ce23940ad89f50b7e269c4c5826f11d6050c06f415b96721bbc4e782ef0d46187c0abc2b10369050e4558a74820327d44fc8849035227cc006858b0e9a27dc1b689850cae0b7c07384b907b21d1c12a80f50cf608ac4ff824902ce0c141a4831914ee16a207ac9f913ea1ea44d9408b8b7e09bc218407b9ac2003c0d489f30d56311462d819f190e017c687845d13ea1a4c69287d9042a27dc16f8a4509721ddc25089f90e9a03541b680bf130a195c6f783210366039c701816f02e2076453f8e2314aa30041348b7b07ae0ed433c8aed03da00d43f38d6917b2118c03d84b9036629fc4a482690002003452280bf13ea1ea40b8817d13f2195c4c28a5503b223843a689f706da0b7c0d489f301ce162c04589010bf627fc124814302ce010c4df8b2301ea095411f830506ba13e44a283ab08322474298813281eb27e4277888b1239022e4fc8985144501ee6ba806f1afa12043da882303160f8c04b866d1c3628d40a386f9169e))) (q (ReplayFast.packedGroup 6 0xbba02fc00d035227cc2c281c711c21d3432b89f70362039c25c805f15ba09f425386d915721c9c37d86f9150614c403780b10bda055c54089490e76253c207406f86fa1d3432b82df097203ac134806f1291017e00681a913e616144fb837d0362039c25c81670afa017c2f68949061a2e5a02fc00d035227cc2c2874d0cae27dc16f80e7097203ac1348949048a109402f40238db22b7c37c863d0c76072c53a401d801a23843d989f7148a27e401388ff120227fc16f84b90eee12843a6802d130a195c0d489f30362039c3048255011603f44fb800f148a27e43a68657130a18240458e15001a23843d9802711fe24044ff802d1b3e37bc6b08c45035227cc0d981b101ce380c643825706fa34940608d110f6e0454011801d066a190c3ec8803042a25943438b070156388c34c827d17ba2ae40858b7b02922bb2011c00d035227cc07389f713f21d340138657130a182404581b10366095c1be802d018204542c281c71c2a23843d988ff120227fc3b6876f0ab2008c0588bbf15ba09f421a86d9150614c440488008047071c68887b7001e27dc0d881b304ae00344708a4513f2009c47f890113fe1d340168d9f1bde0c846b08c45035227cc7018c87160e2b7413e807b00ba35d455c8a91087e2dec6008c13076a1a1c01140fd93ea05f43af85fb01fa11ac135867716be053456e827d091e000c52e82c5122e17b403d40fd93ea2eec47087b3130a195c0d489f301ce05ec13e86d9091e18f428e80fd02861ac20bdc8ff120227fc583414d88d600340d489f30b0a27dc16f80e713fa059c0a6830503ce07bc27c81bf0096056e0ca85a0829330041da40238cca008a08ac8e10f6627e447f890113fe261432b85fb00c60f7c29983dd0086045419a8643100104563b688fd0ee21b642bd83d500fa1a241548a80818323843d988ff120227fc3e4889e813303f4247408b84aa003447087b313f2261432b89f705be06a44f981b30362039c2df81d903a62c644c5821104de0f5447e83350ebe190c4fa825706fa2004401830500ae01344d4868e80bf05342be839f11ba026453b4027801e27dc52289f90e9a2c5c12a8657130a1d1c48a80d505be12e43bb81a913e6039c00687b311c2022c00688e10f66003c4fb8a4513f21d3458b82550cae26143a3891505be12e43bb81a913e606cc0d880e704ae0df4082805f0646009c1dc867b04561bbc060858504fa017425386d90bda1c9c37d8a83129214c4129894f0229009e4fb89f90e9a2c5c02f8915130a1ecc0d880270bda2b4c31b4027801a12e407381a913e627dc16f89f90cae1d343a3825511c206c40d9825706fa041401385b70b0a20dc13e80eb0db22ae413489490df201ba013c323001a12e407381a913e627dc16f8a4513f2195c3a6874704aa23840d881b304ae0df408287770942035401381b10366095c00688e10e9a195c07387c302fa0dec3228155029226a4230862a829306a44f980e7097226b41ff844904da00fc400853101f5009e0138636811727d45dd82fd01160ee433d822b13fe16140a4800d11c227e432b874d0e8e27dc16f81a913e6039c25c85bf145e074c218817f00ba14c40de89fd1502168402a810482931bbc0ab82210e6a1cec59c8beb1292253c4aa8a07177e22ac13e81930d22129a045c9f90cae27d417e8bbb001a23843d9874d162e09544c28747122a27dc25081a913e606c407384b9011605f40ad85c1016217b41348949129e25545df817b0cae06a44f980e7097219140aa8661029105ee1bd858504fa1b6454188810a6204520adc00d0f6627d40be8bbb11c227dc250874d130a0b7c0d489f301ce056c0aa814b163e27fc1bd814d144601720adc00f0e9a195c4fb82df035227cc07384b9029205bc55e88c509f6106c1128219070203c41ab830514ee0f5448f415793e603d415e872c829b16144fb89fd0b1e059c563830482931ecc007874d130a06a44f981b3148a039c25c89751352268c4d68527029229fc5f5841b075a08620a4c9850cae25d431c89a914ea149c319895509e90456540873b081d01be0378a7681d7003c0d489f303662914073800d089229fc01f86ef1672094c07d405f801e003425c80e7035227cc4fb82df13f2195c3a68915130a1d1c58b82550f6623840d881b304ae0df4082802d1ac23114643805f1a221edc08a86870d322f740f28215177e003c52283b90dde19ec34082df09721ddc06a805f1a2206c40d98257001a23844fc8657130a1d343a38915162e12846f781a913e6039c70188c5167213ec11282d501d60ee40d489f316722e3c5d38c87188a304c343869917ba34941be88e10f66367c32b8a4501ce000418d8449007e03ec1198b510a6209645f0880112d22bb413a8909150e388c51b858b013604bc08540eb81820dec4508585146203ac15e842e822b27dc522802d05be12e43bb80d500be27e43a68b1704aa195c4c28747122a128401389f9130a18da082c9f70b7e2c6447683d5000614c418284f9084a052c2d486c50a4d009e00780e7017e0df40d489f3036606c4522816f15a613844ee8beb0bda11240138445007e086415b814d01d103ee47688fd0e4a12c436c40e3874614443ce8a27129102fe2df8bfe80bf00343d989f90cae1d343e686de805b27dc0078a4513f2261432b8def05be) (q (ReplayFast.packedGroup 6 0x214424189f705be0c840268c130772195c52280e71c060df401f8457016e2f8457683b30fce19bc01a800f190e06a4622806f016a1a645ee8c1317c22bb41d9803f06fa003447087b31a4a0b7c190867b0d020ee432b89f30d56316c52280e7127a2f646ba8d690b1610a433a8bd3018a08ac3d784c9154a24441ea8b190db22ae43778b39024100d659687b51046062c1f180970cda386c7098a35028e0fd41f884230df2011c02d8b8103a6197c26e80ef0e4a1d0a00cc9f503da1f9c337801904aa0cdc4888759144208ac4ff834900ba053a00cc7b303620f0c2f683bd1c4637bc0d98851077226145228e0309de15ac5bd8019077a388c6f78a451c06074c60083b515da00d46b48bd9165a1ed4411818b07c6025c3368e1b1c262f241fa80e080331bbc5c78c1515da00d46b48bd9165a1ed4411818b07c6025c3368e1b1c2629445e483f507e2108c1d48019008e2e0432f80ee81c30fc402d40c595e22dec0e740b793ee0b7c1be8457014a023405b408b804e00b46cf83bd1c4637bc24189f705be0c846b0804d182619ec34089850cae003c0d48c4500de02d434c89f30d56316c0cf8c8717ba11d40d981b1148a039c701800d1c2a1d1412a801f14420d2c1a4814517c22bb43ea82150116095c4fa8d0f0eb223cc11589ff0fce1614337880f03160f8c04b866d1c361ed4596893d1aea2b7437980bd82ce2a8a045c747136a26bc70a8def1a4a0ecc3f3866f101e062c1f180970cda386c3da8b2d127a2f646ba8d690b16002456e803506fa04641ea8a3103f6344468c8d2d138634e469d82310f36206c408859e809b06a44f981b1148a039c25c800d009a022c59d89b913a202f444288ff120217ec03183a3144e130407540bd930a02f41de8636817b039c0d489f3011626e44e8800d167601344c28657097202f4235826b0cee2d0c51381f900c502f607381a913e6022c4dc89d1001a2cec4c284b90f66038c0078657009a022c0d489f3001a2cec4dc80bd035227cc4c285bf05d502f647087b301ce27444c284b903f202f44ac894f12aa289c29880630c8a0554062826d07fe1ccc07040bd836606c452280e7097225242f6844914fe2fac1d1818506f60a44322897702aa02f2071c9f5063e1d940be865301f216a41db80e281d725243ce40e384da0a52070c9a912ed03164c2865704b220044d182770c5e09c427a86a8817b26a4293408b8116221400e40a38702115a045c01d130a0ef431b407b971e344468c88150b2e0b642a88b7a80bf052c0cc818e809b01344dc81a913e6003459d89850cae06cc0d88a4501ce12e402f888511fe24042fd806313fe0e8c260879d129202f430488fd04aa1b64421884f07461ecc0be89f5014613b202fc9850c4101364fb82df130a195c00781a913e606cc0d88a45001a007444283bd09060f0c428874512ee17b453f825513522884026826b1892014c4fa87590ebe017c522820f03a6034c0ad405f97d62ce411280c50b0a038c202818d13ee0b7c510834706920d0c00f81970cbe047452a808a809b27dc16f801d0906003c52288850e8a095400f8a21069205141de8e23005a367c6f783211ac238540d48c4500de02d434c89f30d56316c0cf8c8717ba11d4701807b1ac2003c0d48c45003a0ef444289f7148a27e44c28c130d0e1a644f986ab18b6067c6438bdd08ea079410a8977133a268c00688e10f66349416f84830e8a095400f8a210692051432b8747136a26bc70a81b310a20e8c1e18a7f036217b4711802d1b3e37bc19080e71c060df408c83d500be0f5412a89850cae06a44f980e70b7e074c481821101c21d0c13787cb085a1bd440888fd0a520cc429c880101ee01342ce405f8dde2ce45c78ba717c22bb404187e70cde203c0c583e3012e19b470d87b5165a24f45ec8d751ad2162c214867517a6057c53a805e80f707940f6821518261f9c5f0866f15da203c01a807a81c706a4073800d02aa052c0da80f3144a1672062c9f705be28841a383490686007c1d180e706f619140aa8405031a065c32f811d01fe022e4cb80190b3901ee0c58d6905260f8a037cc0107ad017e27a83d0803b00344fb800f148a27e401388ff120227fc3a682df09721ddc0168d9f130a195c6f783211ac206a44f986ab188a316c0cf80e71c06321c3d9801d077225b41158c131c462c1c055868704fa35d434c8b19094e1b6455c8bdd0dde1a2c37c8b7b08ea2e3c6008c25076a30245768bd30faa19d410a8d1b0fbe1624337893d165a1ed4411818b07c6025c3368e1b1c26385452889571216017c277401d8f66009c4fb89f90e9a00b44c28657035227cc073800d003a242c03d801d0f6600344fb800f148a27e401388ff120227fc3a682df09721ddc0168657035227cc0d981b101ce095c03785bf16320aac07185fb04fa2c1a037c08b0b0a017c1998957129625444d18949160e2e6c2f68a7f04fa1bbc59c806f094d022e00688e10f6629144fc88ff120227fc3a6865705be06a44f980e7097217ec031853301c60f7411c86f900861b6407d82a9058101ee4fa84ef02fa17ec03d846b0cee255c51388fd139901ee00681a913e627e43d989f502fa17ec2c28bbb1216261427788e111fe24044ff874d0cae06cc0d880e70972008c1ea855f04fa289c4fe89490bda29fc062406f862e) (ReplayFast.packedGroup 6 0x1b8c372860704a604d418b88fd102202ba013c06102a60034007874d13ee006425c82df091a135c26c801d004e380c32b84d1099e37bc7118d9f006a001448088ff16de27fc47087b3113e1e5401f805101622e3c5bd86ab130a3114643846d00c6022c5208ae316ee04744b08c0101a1008e4fa8bbb0396068c13e83cd004629d404c8608810f27cc460824f043a054c5c78bdd027e05a40e1808708ea079422d8681045608543668add04fa35d425383cd0e4a1a2c38381cd16f630046128a350c0604e423c83b31a361a9c08940af92960eba030c00d001e1d344fb801909720b7c24684d709b2007401388e1120223fc4ff8e030cae13442678def1c46367c6098035000a2dbc3d9889f0f2a00fc02880b100c235840378c45016a321c5c78c15092a26dc5ee81e5042a313c5bd86ab1a4a3044031868112c608ac56e858504fa35d456f8c011812058c70a816114a1018e6928d111a3234b40078c8713ee0064622806f016a0b7c25c848d09ae380c32b874d09a2133c6f78e2309b2367c01a8005003a240400688ff16de27fc47087b3113e1e5401f805101622e3c60a89b717ba35841d98061092a079410a89850a1a11b44b9811b1346022c031827d0156129c1e68adf1aea1bec52d831713862a046b4853114a20942031c90111fe261432b8063022a1c4a045c949080e05442f640618df20f342af82a9171a17ea028c00d11c2003c0378c45016a27dc1908d61190e23141048515167208745c780f50d3230545ee8495189e0794608821507661f9c337804d101e062c08180970cda386c3da8b2d127a35d40938adc809b28d409489e2804f23843d9890111fe27fc44f89850cae1f2401381a2803b00d400c89f705be12e424684d70f66291c028801913ee0b7c25c848d09ae1ecc52389a3112226143a686570e8e21dc58b800d11c2143400e85c101622efc19187cf04fa129c1e6872711fa0d6c61a401d801e00644fb82df0972123426b89850c6e19ec3a686570e8e21dc0028035001a23843d9850d0a2a2cbc59c806113ee006425c8def001e0b7c24684d91b3e0c846b0806f188a02d464384d7006a001428a8b8f182a12544c28637165e1a645ee81e5042a313c60883b30fce19bc06a84cf09a2231416a867b0e9a2c5c12a87b3142a00344708d251c46143432b8e0306fa007404587c905fa0132045cd111a3234b44e18d6917b22cb43da88230316040c04b866d1c3628d41ab89e280c327d417e87cf13fe16140ab405193e60874057404d93fe151a002c035003227dc16f84b9091a135c00688e10f66261426c874d0cae16fc0ea8a2f14520aac1ea805111fe24045b789ff04fa227c2fd822b00c61e542eb853308da08444b38169071a239402f800509b60164026838480a31d34514801913ee0b7c25c848d03aa00d400688e109ae1ecc4c2865701122c5c43b874704aa04141be8a1913ea0c8c13e8a3a809b04ac5404035801a2384007801913ee0b7c25c848d09ae1ecc4c2806f188a02d426c874d064235847018c8702e207740fb8a2308da25cc47f890113fe227c3ca802d008e27cc47087b311fe24044ff889f16de30044c289731b3e37bc622803f16f60ed44db8c4f17ba12540f28c11042a0ecc3f3866f009a23843d988ff120227fc44f8795130a25cc4d1811b182634946cf8e231bde311401a88ff130a195c0d180c1004d00d602888ff120227fc37c848b079a0f542af8413006a17ea028cc5b1a22300432b8b7b076a19946278c111a3220546b48bd9165a1ed4411818b0206025c3368e1b1c2a2bfc5288a3512ae299418b853109a62a02026c9f51776068c0e58a7504fa0f32023c07309fe29fa01fc5d7157100d629983dc805b05b425c89490b52101c53f826302960e9404080770b46311a013c60911c21ecc47f890113fe195c5dd802304fa2c1a00ec9f307521be415180f309160f34370815507aa066c493401993f206a44f9800d009a1a0400c88850bf62cec00e4019809a261432b81a913e6003400c8b3b137208ac0fc401993ee06c40d9801904ae27d401383c30bda00b424182df009a19ec1dc81a913e6039c00688e1007e358400781a9188a01bc05a869913e61aac62d819f190e2f7423a89f7036206cc00c82571a1e248410a8a4513ea1ea4013885100a609ac235808b009a0ee41e185ed118a00b46cf83bd1c4637bc190867b0d022614701800d122213bc2b58b7b006a003c0d48c4500de02d434c89f30d56316c0cf8c8717ba11d40d881b304ae343c490821513ea21440298d9f077a388c6f7848305be0c84522800d041e074c60080d3107216841da819507ea2bb470988f30fce19bc407818b07c6025c3368e1b0f6a2cb449e8d7515ba07ec51888490de60f5452940358dde2ce427d8b8f044a305457688f30fce19bc01a842107ea106c32c838100a22e0403080e8807f2c5c48a82550eb208ac4ff858500ba02f42764035948a380c7098405101e05540c581f507c635d40f840198116009c0168d9f001e06c41e185ed077a388c6f7848313ee0b7c1908d61009a304c33d83b90352311403780b50d3227cc3558c5b033e321c5ee84751c0600340f288e1042a00646b0800f190e06a4622806f016a1a645ee89f30d56316c0cf847503ca08540458027005a367c0d883c30bda0ef47118def0366)))) (q (q (ReplayFast.packedGroup 6 0xf0c2f689851446231450a88e113ee0b7c25c80150c4607cc05680f10e6a1bd45a48a17065e318435986e109c500fe002801d08fe003c26784d109b227e432b800d007e27cc007800d000a27e432b801d09b21344267847f007e316c70983bd0f66021433d86811826388c6f78d611c0601bc64386ab0016311405a869917ba11d40f282151802009e05a869917ba316c6cf8d2513ee0c846b0802713ea344405b8be1189e30441d98d190fce19bc407818b0206025c3368e1b0f6a2cb449e8bd91aea35a456e8b05019e205201fce131b3e0ef43d980850cf61a0444289f9130a288c5238a15182623847118def13ee0b7c1908d611c0601bc643821d02a601cc52083e9080a2a3c4288195188a300413682631002013c51080b5171e095460a8c090e9212544db8c4f069a2f7422c81e50bde08541d9803e802b1aac007806f18b6002c00e84d91b3e001423f83bd0f66021433d868113f2304c7118def13ee0c846b08e03001a321c6008c45016a1a645ee847503ca085401389f5016e2f846278c1107661f9c337880f0316040c04b866d1c361ed4596893d17b235d46b48add160a033c00a403f8fce19bc407818b0206025c3368e1b0f6a2cb449e8d75006b02ac3d7402d98b6367c3d988e11a4a313c60883b30fce19bc407818b0206025c3368e1b0f6a2cb449e8bd91aea35a42c580ab03f601ea013cd9f0f66155c5bd83b5189e30441d987e70cde203c0c58103012e19b470d87b5165a24f46ba80ab03f500760078005078a0f0c2f68885077a1ecc4fc898514462314042865713ee0b7c00c84b91872124c5a38adb04021d1c58b84a1093a27cc112825515de0f5400e841b004500764fb83211ac2003c03780190972311405a8005077a1ecc04283c5078617b45a389f30d56316c438800b190e2f7423a81e5042a27e44c288851826288c56d8223171e30546278c1107661f9c6008c0905be30e432b820115de0f5424984a1093a231411282d5162e0954110874710ee1a044488d251bde380c0068e13005a21d4361832305fa007450c8d1108c60c1468c880f068a20540b984591ad2386c5e987b50cea009a016caef11c218cc4a388ed05560d6c0ac895b0b0a25742bc807d0b4e08d2013c4810d7a1e1a011c0f107020c1200ec9f30d56003c1118b8f044230044fc89850cae1d1c43b88e11a4a3584643893d17b235d46b4858b024e041c5ad811e800b27e4002846b0cee1c044f98b5f0e2a00644fb82df0972123426b84cf09a21364286874d001a1ecc470801d11fe24045b789ff113e1e5401f802311fe26144fb82df01660a0409e85ed0fae0e94040878900ee17ec115809111ca2db429981310a45008e4fa81cb034609f4055817513ea2eec48088ff13fe1ecc13589850cae0b7c25c84a7079a2b7c37c86fb14ea18f4292868b0d22183448e890b00060ebc27c822915860cea00ec7b30e2a261432b89f7001a003c58b8a230c6e1d1c340841b12aa007443a87b3148e268c4c286370cf6224438a8657001a2dbc3e789ff074a09f412b84a713ea072c27a401d84aa27dc16f80010eb20c8c2f689f51432231462480f1176d001600c89f705be12e424684d7130a136400687b3000a00b4002800f003227dc16f84b9091a135c00688e10f6634944c284d91b3e388c0378c45016a37bc06a874d0cae0c846b08e03190e1b0c54a86c1003a23fc2fd89ff02ea08ac1ef85330a220f7444f8d1108da25cc08d80430f2a1edc4d18023004e07840f580b1171e2a0460a80e5069e26dc6278acb17ba054c0a581e5170a30443018215180a34643f38d2d0cde270c6b48bd9165a1ed4411818b0206025c3368e1b15fe294427a82a90c1d009e007800d13ee006416f84b9091a035447080050d82007447f89ff0d8617ec1ef8533130a1ecc115846d07ba010c26c889f0f2a008c0ba89f516de133c268874d0cae009c0ea8b1904220f5402f8b2902220164540812b16d9009e01a85150962049c5408aef05c60d3c3938027107900d607386bf041100b64f9821d005a23fc4808b6f054208ac4b9804702d100b64f9821d0f6626145118088804f11cc3284023899e13440ee81f7005a03bc04d811702662a0420c841712bd007600286c3001e00644fb82df0972123426b800d11c21ecc692898509b2367c711806f188a02d46f784cf09a203543a68657064235847018c87162e285451186370e8e1f3c12a8759064627d46888a87177e28643db8b7b118a0b543ec8215003a1aac609800f0e9a35844fb8e03190e075458c8c0107aa19941828343032a278c6268a4109ee16a45c783191aea058a00ec515165e2e3c34c8c1517ba313c5c28c11180a34643f38d2d0cde270c6b48bd9165a1ed4411818b0206025c3368e1b1c260134212842307520e14097804101dd0016007801913ee0b7c25c848d09ae304c00688e10f6634940378c45016a064426c8d9f1c4637bc26784d101aa14343a686571ac2380c6438035003a23fc4808b6f13fe227c043800d003227dc16f84b9091a135c00e890111fe27fc26c8b6f11c21ecc4c2874d0cae008c70180190cae1d344fb82df0972123426884cf1bde135c71184d91b3e00d4002801d1202003447f8b6f13fe23843d9889f0f2a00fc02880b1130a1434030802712c608ac2c2827d094e0f34393868b0df6) (q (ReplayFast.packedGroup 6 0x262c59c4005930a23e44d089f3103a2acc1158b390be1000e007801900160c44001800d11c21ecc00a883305e60bb41788afd177e081453f85b70a86122400285fb13f100163d98a47159a00144fc40158f6600344708019000612e400e8885091a136406b85b7002a27e200ec9f90f660034470800f0032002c188821d0006195c4dc89851366288c3408adb09b207e406d400b801627cc4fc800d05da000c41988e1040a1ecc17882f314fe195c4dc8985003a135c06d81f8803b1ecc001800d11c22efc59d801904022ec403a400b800600344f98b3b0016006425c8885091a13644fc8015920223fc4ff84a8801727cc4fc8003001a2cec00c84b90cae26e44c2800b09ae07e41158636801726144dc8657001e004405084e70bda07e4310891501ba1b7411586c1017d001613687b30f9e20bc4c94003800a0f144fb80150006087403988cb00e1000e00784b9003227dc16f803f002a11ac00289f9130a195c1e283c30bda22144f9800307ea002c00283f5001e12e400c89f705be00fc00a89f9077a195c1e283c30bda221400685f718aa119c268803480171d1c58b8421084a106c12a800b068613e410c804b037e06540c4400b944211fc36e801f041a0072001c005110a0ef40058b1704aa003c1e189f9130a0054235826b080a008c0a589f3078a17b44fb82df003212e400688e10f6618dc24280270cf60884111804d001e321c037800513f20ef44c2888500320f141e185ed002a11ac13584050296008c0058b1704aa009c1118b8f182a1eec34c8bdd160205e40c18225044218dc33d8681090a195c43b88c502aa27cc25c89f705be00fc7118def1ac2380c27c8003008623f460887d5042a13e400688e113e6003c07882d1008e21d43ac89f504ae01043c4806b012200b2023c9f313160cbc36e858509b2011a026ca21142e11fc30286dd13fe2c6419183d514320c1200ec01d163100d613589f9130a27dc16f84b90f6618dc51186810cf6231401a846b032a03c45c08419009900d651082550e9200d462683890681013602584f8807f133c2508492805b04c4271402795b6082c0df847f004d002e0078c8700de0054235826b080a002c1118b8f182a1eec34c8bdd160205e400c89f705be00144fc8c5503aa088425c85f708ce367c26784d1136a26bc1e283c30bda22141de8985004623140a58e1313e6388c6f783211ac2380c00688e10f6618dc2428891148e1a0433d89a30c4e00b43618c45189e30443ea8215008e288450b82550aa200d45bd8d75180200fa016c00d000a27e44d789b5077a22143d98891148e268c31389850c6e19ec3408015090a23840078c8700de09ac0058223171e30543dd869917ba2c0400c89f705be088425c85f708ce367c70989f31c4637bc1908d611c060134006800b04420054235826b080a055400289f9077a22143d989850c6e19ec34088e1001e321c0378223171e30543dd869917ba2c040bc801913ee0b7c62a81d5097217dc2338d9f099e13441e283c30bda008c462814b1c26388c6f783211ac2380c07884f906fe000c0168921042a014405589f309922a0c1b240519aea1f7c337880f0316040c04b866d1c361ed4596893d11e6010c608404d9442285c12a8551006a2dec6ba8c45180200fa023c8e11b3e384c235832101e213e41bf802d11e61f9c337880f0316040c04b866d1c361ed4596893d1aea0c740fd83bb04ae27d2021cc45189d00b66888d0f04820ad40d7400b93e600b4360800a805b0014442801508d609ac202815509fa002e007806f000a22141de89f9130a0054235826b080a008c62280b50d3227cc3558c5b0016321c5ee8475180212e400c85f708ce367c4fb82df18aa133c26889b5135e052c7098e231bde0c846b08e03001a23843d98637090a224452386811346189c0138255005a00d46ba8ac3171e00fc5bd85a70ac500fe4f986ab18b60ed46278c110faa08543ef866f0cd6203c33a818b1a36040c2c481f0805b065432584f8804f27dc16f8a210a7a1672011c1710c6d00761ea801c803f08941cc401d804627da00ac00513f20ef44c28657001e0f141e185ed1c4637bc44289f705be3584701806f001a321c69287b31826021450a8a230d0219ec462801d09b21344267847f003e001400e847f001e133c26883c5078617b444287b313f2261451188c5142a195c4fb82df097200fc1fa8015043a290402d815d023a2df412a813b0e920e1421080a2802b001401f83f307ea00341de87b313f2221444889b5148e268c4d78627001e007426784d109b20f141e185ed130a288c46280850cf61a0450a8c1311c2388c6f789f705be0c846b084b91c0601bc64389f318b61aac0058015152a311405a869917ba11d40f28215004e08841118b8f182a00b431181f3015a03c45a48a170d66138c02b8b80804f3584007806f002a311405a869913e61aac62d800b190e2f7423a81e5042a2a54002803f07ea27e44da801d08fe133c26884d9078a0f0c2f68885077a1ecc4c28a23118a291c4d180850cf61a0450a8c131c4637bc701800d031e300401381f3015a1cd4280401f90ee2c5c12a801f14422df422c819505ae188c5f08a4116021f6410a8c451802009a00ac9f3000a00fc1f983f5001a0ef43d989f9110a26d452389a3001e007426784d1078a) (ReplayFast.packedGroup 6 0x16c01e89fb013600c44f78013044627c44f488c90f66006457889ed012217ec4c286570096039c043801702da013c06585a10a42296434e867b0069005e0d9844910a2005a009c0cd05ca12e41c986f101420a3c1448a6b143a112403a82fb0025016e4f9809f0a9606a40b68058809727b432b88c905ca315461f8aef10ee1d1c01bc17118dd00d635b86af10f100664f889ef0062026c4fd89e9000e1ecc00c8b05106e20d41f28b61006a27bc4f88007003227a45828835106e1ecc1e7803713da024405481a4806b27cc04f81a900b205b4025401993f6026c01887b3006a27c44f489ef000e2bc43b4803d01360dac4fd82e500621ecc38c89ed0122261432b867f171217ec236869f07c20ef4146816f0a42006404a80cb0a06299c2fb8a1d048a090c04e403593e612ec0d488290daa2d744f6403193f227b44fd84d909ae27c44f487b3012200d45d78b050062210201ac9fb13da304c5bc8c010cca27bc0a4809b05be13442678a4513e200f400384b90116321c0418d25006a30440e8808f00fa311401d8c23014a0234539812d0e7a02e403f4035813637bc4fd84d91b3e35d419089e913da029c6b08b7907da135c4f781490f7600f44f8808b0d2a001c6438bdd032211d43ea82150fbe19bc3d98657130a1c947118e03184e00e4688869300b622e402e851f1016018401a80190eb22f2403c87da810712e44f78223083a11ac5d28ac314fe022201ccd751ac2380c0418d19010234b459687b51046062c08180970cda386c70e8e131c2a271c703842514da00e2054c99d13462ebc582883507ca1ecc2d9889d115a243c38c86bf0e3a29d450389af0f6622741e886330ba6193c1ee8438814f1ecc4c284d909ae16b4053822b105e23fc54389930fda25e2053c7b30b5a210428987b30b5a26144b98637108224042d883dd0fe613aa051c00713dd026e04d89f713d227b443689f8813727cc4fd81a9118227ba048c9ed0e4a024200cc9ef03420062007c985001d02664f784610132029c0278b32813327bc0a580a90a4d0056692801481231a04590408b988a313a044cb7513dd01764f487250a3e22e402e40878ad229ba042c355161d01c62bf807080bf2bc402f821b15e216cc02f81d717bd009e4fb8081009a35846b48067093635d46be8321160637bc01389f8803b27bc1a18347032a0072040cd75064224f202bc9e913d61864024400d80a22cb4701878700ae2f041908def001901f604784c3038901ee3368067123101de2d389d70d2d01d61708c2e808f011c4f5405b82e2016a039c21d038501c62b4861111ed01be3948c6880d731144db403d93e227d44f489f9117227b4392851f00ba00f2033cd7506420f6a031c72b0dd101864f6822b00b5017e1f28386807b27d44f6851f0e4a19c401e822a80bb27a42b0854c80b71f444f6405990a22ac202bc787110501461908bd8809b0c843f3404b809e233a024cb79171e2fca023c6130bb9010e4f98153043a12ec5fb404193d2169c3918a068073270c11d403593ee3584190825c806320d4115402d96f230644f440279bf2078c00f800d0316380c1f185e1044d008e69282db08a9007e0ef88230bc2380a00ec2190ae1006611180488007000c4fd4015984e0362007c22b0c6d000e00189ec801b1f9c587866f1bf2208c7038e1d043d0016711822e80071ecc007801903520c440028003001a007426c89a111c2291c06b8907002900760078019035208740018adb048e26144fc4019800627cc002800d13f223e432b89b9130a07e459d822b021a1ee44d0897a802b24144ff400b88de007a002c005077a000c4fc8005110a2614367400593f2261400188f9001e00140d483110d9d0016001800509ae27e447c89850d9d00164fb84cb13f2261432b800311f227dc00689f3000a009c08682df01ce06c40d984b9027a00c424889f50bee0bf41ec87a9177616e44ff8255126a24dc0118019001602ec373862d0456161400a88630a3a007443383cd0e6a08a413e887311aa228a00ac6f90abe0f32005c9f517761ea44c289f3004e0054431851d04c200742c2800a804f1cec471891a801727cc0058866803b00744fa402393ea2eec3d4898513e6267c494892b1356218c28e82610b0a1bb400ec6f507d621cc358401982de2aca002c003000a135c3d98bf913f1001600189a113e627dc16f800f001a23843d989f911f2195c00e89f500ce001405d801913ee27cc4fc898511f227d449c87b311c2019c47e86571342043416f80e70892000425c84910bee21f436c855f0456225200cca61091a006417e84c5044205d401c400593e6000c4fc898511f200744fa89390f660034470806711fa195c007802313e6000c4fc898511f200744fa89390f660034470806711fa195c4fb82df01ce12e424885f705fa21f44c5801502de0012011ca610dba07f417e817513150076001800d13ee007426580bb13f2261447c87b311c227dc4d089f305be039c2248001048a12e424885f7122a2fe45df897b166a08ac136827d04b223f41e6401d93ee132c4fc89850cae000c47c87b3001a23844d089f3021a27dc16f80e7097212442fb89150e8e24ec123801510c618ec12c877f04c209dc138892f13fe161402e869d14621b4449686ec803305ac0b78ada802b27cc37c88690017))) (q (q (ReplayFast.packedGroup 6 0x27ac4fd84d90b4e23845cd88bd115a01644598d61117234444f78d9f009a2de41f68619171e099c3dd81911c0635d419089f1188a37bc3558007136e00dc61e8c870fa624845bb804e80b327ac7098e1516162bfc4e38957045217d2027c8f318ee02043378b2d008901364fd84d90099012e04b81b90095013600689eb13d2169c4fb88b3173501163da81df008a01041454001809e01344fd8001077a00f4265885b002e039c2fb83a313d227e421989f1001a27ac47085a7008e27b45268725157217fc2b0876a80ab0b7c2f3404f93f6135c000404d93ee27a44f6886d13f1007e6be81db165a1ed400f803b07c6025c020804b146a02144dd404b9c3a0992022ce1b02ed010670d8264807f346c500403b9c46062a01ccc3b0fcd00d60348694806301644fd402784ce06ea011c08713e1006e03989f2802b00fc4fd400988ea0792000c9f913d200344f585a711c2011c5bc83ed171e186413387bb18262c2434a8e231a4a06444fd80350002039c52281a9178627c46228c5b08ea07943558c6500922ab46138015004e2bc40188d610766013401c8c870cea10a46b4805113da02442fd89e913e21c940438657130a00344f5800911c2006c6118c251392319c35c8877135e26d42a48615115a18bc221401b93d200344f585a711c2011c004803b0072321c0188d6113e22bc43558c450f66388c6928619171e27ec7018b7905be0c846f78463101e062c1f180970cda386c3da84810f0e008c60183df130a1c9432b85fb010e006c35e8d11177607ec56c84310cf6185c4d78639008100ee4f889eb161629444f08071010e1cd4395855a807327c457889eb0b1600243d988e10b4e1c6439b805f04fe224446b8591117a2cda018c9f1104e26e45c584e5060e01c4531402796f200345c789e913d618641338b0918ca27c43558c4513de01245568d251c0635d400383210fbe321c6f786751a3610a40c38463004e2c744f6880f10da062c6b083e31ad201ec04b402788c634945bc800d171e27a44f5861904ce304c5848c6513e21aac62289ef00922ab40038c870cea10a41908d750b4e23840238e03004e27c43558c4513d200344f585a711c2011c30c8b8f1c062de4459886d1716300c21b887b0f6a208c0c583e3012e19b470d8b0b14a2278444b80710e6a1cec03140279ac235a403380310f6a300c41187250316021c0804001806a27ec16f800d13d227ac4fd89f1004e00e44f68af1012217ec32b8725130a00242d388e1008e27bc62a801304b621dc3a3856914ca2be41c683b9000220d44a689530b1a18542e984b9176a28ac050806e807327a44f8802715e200344f587b311c227ec58d883513da003e1ef85fb001d009e4f886ab006a1ecc00689eb11c227a42d38b7907da2e3c30c82670f762c2434a89ef1c4627ec00384b905be0c846438bdd0032004436a8c550142311401c8d6113da30044c28ab90e4a195c48a80d10ad21d1c5328b7718ce0ee41d9808116f20fb40068b8f13d227ac30c82670f76304c16c8b090d2a27bc0038c8717ba358401d8b77076635d40c8847503ca08543ef8d2513f6380c23c84291ad2009c0188d9f1626316a01cc9e910da27b200ccb7907da00345c789e913d6186413387bb16121a540c889ef000e321c5ee847503ca37bc1908d751c4634944fd803d09b2006454c8d9f1ac2344410a87df0cde00e45bb8c45006f3004068403593d227dc43689ec8063304c4f78d75000e35f464384810046126c39f81b71782208c6f780de8033136406b4017877a12e416f8ad30f39003600689f880273154577400d8062026c4fd89ef0032012c0098d9f0032321c4f889ef16f20fb46098149044600c404d89fb007a27a435589ed180202443928665002e039c0d4867915da269458087d51ac2085401a8af10bf6003401b80551582055427e8438806f0ef457888d901ce1ecc3a68044801b27a44f88091002600f44fd809b006200646cf86ab18262de46008665002e27bc1f681490cf22bb44f6872501ce26946b08c8703522c043ea8215006a2bc42fd8087036206cc32b89850f66088c006841d00aa141c2248a7f0186168401b8b2b106a1dcc290869d0d6e2fba006c9e913e227b439289fb002e039c4d28d6113de2de41f68c1302921aac33c801915da0ecc6928e230122004c01e809b0062367c6008665190e06a458087d5042a00d457885fb18b6311404381b30f66088c16f800d02da29fc42880010e9a2be2006c01b001a2be401b85f7009e1932025c9f3013e1e2c0d48059078603242974045812217ec4f68725010e195c4c28433122a1d1c57c838d14ca1df44b48258801b17ec3d9821b106a1dcc0fd8c671a220b9c5e98d690cea1af4006401b93d2269401e801b14b60f5457040378bf626141bd822b0b3225d40aa896e806b06a462d8c45036206cc64389ef0446380c25c82df06420b246f78037006a388c1de846102de2b4c2f384e10a16026406a844901861284222804f008a13ec5b9812300fd00de16f84b9036206cc4f78223083a11ac02a839b04d6141c53f8c1b0b42019416340359aea358469283b3004e08f409b8428802f27a44f8801913de00c404d89fb13da195c4c28725044612e416f801101421b5462a80c3157224543a3803703fd004e00c89ef044600c404d89fb019a) (ReplayFast.packedGroup 5 0x244c4fb8c450092321c4f9878b1bde0f0c1e28d611b3e2de41f68b8f04ce1eec0c88a7b005a009c00980091a4a06a410e8a7d02a612ec0e080430b4e380c4f68c0100420ecc3008bd1005619bc0028afb05d212ac195853f040629fc0178d110b42111c063801f0c0608dc0b2804a800b27b44c289f113d202444fd800113de00344f5891313ee27cc3c583c3078a12ec0d486d50f66054c10e81c10b4e00f400a8859187212740028b1700da00cc12a803114fe00bc014820707d204944d4845b08d2084c4ba8a05042e19ec1ba845317ca114415c40178352005c17c82f706c2080a00bc01d13ee26e40d484bb091a028444283c3002d00760d484bb0f161b5417283c5078630e400bc7290009004e4fd80010211002e07689ec800b23245a389ed021e261432b89150a322432000c005007a011400089fb077a27bc4f689e9001a27ac2d38285097209ac00989f705be015426589f90bee128407389f1130a2ae42198a4d0e4a158400b816f0282002c1d18053088a17ec470801d122a285c2f9804f0bfd004e4f689e910da27e2002c9f916f20fb44f4800d13d618645c782670f76300401a800511ba169c4f6858b009a011401e8001059a06444fd8e03130a27c43558af10e4a320c32b8c8717ba11d401b8d9f1226358400980e703522bb40118c4518b61f5402b8675007e301402c805b179e0144596802b0936203c01d83e3012e01043da8dee802700dc4f489f1000a27b4006804d008a004c4fd402b864200aa02dc0910ce6344407f81fa80b327ac7098e15138e29444ab85f3009f1d4c291401381222bc42fd86570e4a26144f588dd0b4e162c25c82df092630e402c801315f224543a38835145617342e985230b1a1d4c1c6403793de00f400089fb009a011420e8715151900164f489fb008a013416f89f9007a00044f689f10e4a195c02c8c4516f20fb400689eb0c322e3c13387bb0146321c24a806b17ba21b46b086ab1bde013c1908d75083a0b3470189ef006e1c545bb8c01151a1f5400289fb097227bc0058c13188a09ac16f89e9001a27ac30c8b8f16f219d423c8057184630945398c5b033a06a4049833f002a16ba002cd9f18ee00fc3378c05010223845968047000901664f885690046039c00940058f6a2944002404f801a27ac2d389e8800b208c002404b807e301449e8b2d09362f445e78d7d161e2f04411803b00960f8a026c9ed13ee27a443689f8808b27ec26b80448073272c5e78b85009a014401c404d8b4e23cc6b088b3173501164fc89e9001a27ac4fd84d90b4e2c1c0268baf106a003c4f640399c060c8401c8def09360112026c9e9001a)) (q (ReplayFast.packedGroup 4 0x2c00284d713d227ac2d388e1008e27e40028985001a17dc02a4009801a223c0048986800f27c44fc865713d21c94000898511f200343d9800704dd003e00284d700160b7c273400d800227e447c89f10cae27a455c89150e8e15a4430400b93da27c44fc8657000227a4392800513de05bc26b89f7116615bc4d289b901ce183c03b85e304be0ab42c0400993da01e43a985190a9d001e4fc8657130a00044d089e90e4a2ae43a385690ac2218c11580790ea62eaa002c9ed00021ecc5fc89f8800327ec00283bd00022632002c9f913d227ec00089f313de27c400280070352006c00787b3001a27ac47085a701ae27dc6b089e9001a27ac2d389fb000200144f789f1000e04243d988e116f20fb430c8b8f04ce1eec0c88a7b182600b401380091a4a27cc0d4821d118e006c0218c87097631746cf82411a222e14008801918e60094383898f14b6002c51a8081165a00e2008c9ef043a054c36a80110062080c53f802f07d226a452389ec801f136400b400593f227a400689eb13f6001426c8b05175e20d400789ec800b27ec00089f3035227bc10e8153097607044f889e9000a005c3b489f70daa19044f64005800227cc4fd81a913d200344f584bb122627dc36a80050c8227b2002c00d0002317460989e913d618644fd89ef13e2) (ReplayFast.packedGroup 2 0x9f10002000c4f7400193f600144f889ef09ae27e44f6816f000e2614006800b044627a4392800f01ce06a44f98023000217dc02a4001800227e447c89f10cae27a439280090009001e4f6800f001600140d489f309ae001c2fb8054801b003c0d489f313da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404080008008000000040000000000000000090008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404080008008000000040000000000000000090008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404080008008000000040000000000000000090008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 100, 103, 174, 207, 219, 235, 242, 250] 0x404080008008000000040000000000000000090008000000810100000000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
