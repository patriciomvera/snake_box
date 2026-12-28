import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x105e04406)) (leaf 0x1101a1)) (.fork (leaf 0xc21642b849) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1776e72a2)) (leaf 0x19a31442845)) (.fork (leaf 0x1fa2043e87b) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12f6574ac)) (leaf 0x1762d459833)) (.fork (leaf 0xf61ac3182b) (leaf 0x60040))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11b62f26e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x10815f) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14624c42883) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1468dc)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d2394648a9)) (.fork (leaf 0x1b22644b895) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1348b8)) (leaf 0x15229c51827)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x18ff182b0)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x13b66f280)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x108a0f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a885) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x126645488)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xd219c31827) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f236464899)) (.fork (leaf 0x15222443885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xf21dc34839) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x11419b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 36 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 30 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 39 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 33 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x10a60d418)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1b21e42c849) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x181efc5f6)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13466127c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1c2374688a1)) (.fork (leaf 0x1622844888f) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x139842)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18a25442805) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x156ea6290)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21dc33837) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x114e2226a)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc30841) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x145683286)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b434831) (leaf 0x620b414825))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225c49817) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13c848)) (leaf 0x1622b454831)) (.fork (leaf 0xe21a432829) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115189) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x16ced229c)) (leaf 0x1822f4588a1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 59 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 37 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 47 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 28 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x108609264)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xc21642a819) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17d6f32a6)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f43685d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13165b4b4)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1c43684d) (leaf 0x7f07e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11e635270)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1c21842e859) (leaf 0x1fa3745e87d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18a22442883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x108175) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1422644a819) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1358ba)) (leaf 0x1ce2a453827)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bf)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3e879) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1428d4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21bc34851) (leaf 0x14226410819))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2744a885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x128e4a276)) (leaf 0x1622bc568a9)) (.fork (leaf 0xf21c434867) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15222442809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14d8ea)) (leaf 0x1171bf)) (.fork (leaf 0x1021e42c839) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 25 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 58 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 36 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10ce12266)) (leaf 0x16a2b452885)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x188f0a612)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13766727e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xfe1c43782f) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x202384688a1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a8c4)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xea1b432863) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x1721e420839) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c44887) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14a864)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15229444885))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x117e2826c)) (leaf 0x1d22c454889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021e438861) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x149e8c288)) (leaf 0x1722d44c839)) (.fork (leaf 0x1021c428831) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12ce524a2)) (leaf 0x1e230458831)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x118201))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1508f0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x104a07) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc74871)) (.fork (leaf 0x1c23045089d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 26 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 60, 92] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 43 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 35 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h 63 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x106e0640a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xb215c24819) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x17a6ed2a4)) (leaf 0x1131c5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1306594b0)) (leaf 0x1762dc59833)) (.fork (leaf 0xda1ac2682d) (leaf 0x6604c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19a2b446885) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1388c0)) (leaf 0x15e2b45582b)) (.fork (leaf 0xc217c2e821) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x150e9a28c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a855) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x110e1a268)) (leaf 0x16e2a453887)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1da3746684d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e6754e8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc36851) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a885) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x13b8c6)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xee19c31847) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x164ec2298)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1f21e43a869) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744681d) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 57 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 36 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 27 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 40 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 51 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1338b6)) (leaf 0x16a2a452885)) (.fork (leaf 0x10c159) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13f84e)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21bc3384f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c2364688a1)) (.fork (leaf 0x1a625449883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x12263d272)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1c61ac31823) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1f23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x157ea854e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1dc33837) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4988b) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13683c)) (leaf 0x1d22a453889)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f438861) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1448d8)) (leaf 0x1722d454899)) (.fork (leaf 0x1e21c436831) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e2644b817) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12be5049e)) (leaf 0x1e2304588a9)) (.fork (leaf 0xf21c434829) (leaf 0x20238460881))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x16fed829e)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114a27)) (.fork (leaf 0x1c23045089f) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 35 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x10960b414)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xf21842c849) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1548f8)) (leaf 0x1d2324638c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13365f27c)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfa1b43282d) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422444788d) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11f637270)) (leaf 0x1d62b45582b)) (.fork (leaf 0x1c21842c821) (leaf 0x2023fc7b87f))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14a23444885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1546a128e)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x10714b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x113e2026a)) (leaf 0x16e29c43827)) (.fork (leaf 0x10315d) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x142e7e284)) (leaf 0x1722dc54899)) (.fork (leaf 0x1021c437831) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10f195) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x129e4c276)) (leaf 0x1e2304588af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14e86c)) (leaf 0x2023045f8bd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1be2844f88f) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 25 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 31 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 46 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 34 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x10de14266)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf616c2981b) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x18c7112ae)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc3785f) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1408d0)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13225449885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x125643274)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1c236464859)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x15eeb6294)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x106a0b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17626c4981b) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1378be)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469853)) (.fork (leaf 0x14621c42883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1722a44c839)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23c4748e5)) (.fork (leaf 0x110197) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12de544a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda1ac3182b) (leaf 0x54028))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x173ee05be)) (leaf 0x19231442845)) (.fork (leaf 0x10c17b) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c230450899) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 33 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 55 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x106605408)) (leaf 0x1141a1)) (.fork (leaf 0xc21642b819) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1528f4)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12fe584ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe21b43582d) (leaf 0xc3))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11c63126e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x10aa13) (leaf 0x1fa3ec5e87d))) (.fork (.fork (leaf 0x105133) (leaf 0x1ba354698c5)) (.fork (leaf 0x14621441803) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14fe9828c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xa213424845))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22844c897) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x10fe18268)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2b3)) (leaf 0x1a23346288d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x13be704de)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21bc36869) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2744c895) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x126e4648a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xde19c31847) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13224444885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x14c868)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1f21e43b839) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d88d) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 24 5 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 36 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 27 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 33 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10ae0e41a)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1b21e42c819) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1558fa)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x134e6227c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1de1c43786b) (leaf 0x11221404805))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x2023846e861)) (.fork (leaf 0x1a625c4a893) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12163b272)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c23646b899)) (.fork (leaf 0x3105209411821441004) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1576a754c)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11562326a)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43c861) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x146685286)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b428831) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12b64f278)) (leaf 0x1822c456831)) (.fork (leaf 0xd219424829) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14f8ee)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 32 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 47 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 35 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x108e0a412)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215424819) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x17e6f52a6)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfa1d43685d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x13e8cc)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1da1f43886d) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c237c688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11ee36270)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1c21842e821) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c69897)) (.fork (leaf 0x18a29442883) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x153ea028e)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10c175) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1161e9)) (.fork (leaf 0x13225444819) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x11361f26a)) (leaf 0x16e29c51827)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3e861) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x141e7c284)) (leaf 0x1822e45b899)) (.fork (leaf 0x1e21c437869) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x12964b276)) (leaf 0x1822c4578a9)) (.fork (leaf 0xe21a433829) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a448889) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x168eca29a)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f21e434839) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 58 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 31 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10d613266)) (leaf 0x1ca2b452885)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13866927e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1de1c43784f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1c234450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x124e42274)) (leaf 0x1622b44682d)) (.fork (leaf 0xea19431825) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1f23846c8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x15deb4294)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x104177) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17627c4d81b) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x118e2a26c)) (leaf 0x1d22c454829)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e238468851)) (.fork (leaf 0x20220438841) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1458da)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1e220438831) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x12d6534a4)) (leaf 0x1131b1)) (.fork (leaf 0xde1b435863) (leaf 0x4c018))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1736df2a0)) (leaf 0x19a32462885)) (.fork (leaf 0x10817b) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023c477871)) (.fork (leaf 0x1c22844e821) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 26 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 38 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 49 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 29 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 35 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10760740c)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xc21642a849) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x153876)) (leaf 0x19e32463847)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x130e5a4b2)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe21b43284d) (leaf 0xf3))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11de34270)) (leaf 0x15a2ac5188b)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea35469895)) (.fork (leaf 0x110a1f) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1478de)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a889) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x111e1c268)) (leaf 0x16e2a453827)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2bb)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13f6774ec)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e21c43786d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1d639c71863)) (.fork (leaf 0x13225442815) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x128649276)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13222442809) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x165ec4298)) (leaf 0x10d1bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x10c151) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 24 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 36 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 51 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611266)) (leaf 0x16a2a452825)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1887092ac)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x13666527e)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1de1c437867) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x12363f272)) (leaf 0x17a2b45582d)) (.fork (leaf 0xd219431845) (leaf 0x1fe3dc6f87f))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3105209411822042882) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x15aeae55a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116e2626c)) (leaf 0x1d22a452889)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e871) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x148e8a288)) (leaf 0x1722d454839)) (.fork (leaf 0x1e220438869) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e25c49887) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12c6514a0)) (leaf 0x1e22c454891)) (.fork (leaf 0xe21a424829) (leaf 0x10e201))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1706d929e)) (leaf 0x20230450841)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 32 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 48 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 63 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c03803) (leaf 0x109e0c416)) (leaf 0x15229451885)) (.fork (leaf 0xf21842c819) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1816fb5f4)) (leaf 0x1d232462849)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x133e6027c)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1b42682d) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1c23746c8a1)) (.fork (leaf 0x14224447889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11fe38270)) (leaf 0x1762ac5188b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x12a22442805) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x148860)) (leaf 0x1822f45683d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11462126a)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021fc38861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1438d6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1e21c437851) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c49887) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12a64d276)) (leaf 0x1622b454891)) (.fork (leaf 0xf21c434865) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x16bed029c)) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 59 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 31 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 28 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 34 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10e615266)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xc21742d81d) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x158880)) (leaf 0x1da344668cb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a66d280)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1de1fc37867) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x18220420821) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a893) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x125e44486)) (leaf 0x17a2b44682d)) (.fork (leaf 0xee1a433863) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23846c859)) (.fork (leaf 0x18e29c47887) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x14b8e6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11a62d26e)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c42883) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14d69328a)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13d8ca)) (leaf 0x16e2d459893)) (.fork (leaf 0xde1ac3182b) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6785f)) (.fork (leaf 0x19a24446885) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1766e52a2)) (leaf 0x1aa33462885)) (.fork (leaf 0x1021f43d86d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b474871)) (.fork (leaf 0x1c230450891) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 33 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 30 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(inc h 56 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x106605262)) (leaf 0x1121a1)) (.fork (leaf 0xf21842c857) (leaf 0x2023c474871))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12fe5827a)) (leaf 0x16a2cc51893)) (.fork (leaf 0xfa1c43686b) (leaf 0x43))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x15a27446885) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11be3026e)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x10915f) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0x103133) (leaf 0x1b235469895)) (.fork (leaf 0x12621441803) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14f69728c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10f617268)) (leaf 0x16e2bc548a7)) (.fork (leaf 0xfa1842e855) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18ff1862e)) (leaf 0x1da344668c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x13be70280)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10a16f) (leaf 0x420740c815))) (.fork (.fork (leaf 0xca13424845) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16a2744c895) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x126e46274)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444887) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1626bd296)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1f21e43b859) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d895) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 30 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ae0e264)) (leaf 0x15a2a452885)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x15587a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1346614c0)) (leaf 0x1722dc53897)) (.fork (leaf 0xe21bc3582f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023846e8a1)) (.fork (leaf 0x340580a012223044010) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x120e3a272)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1c619431823) (leaf 0x1fe3ec778df))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3105209411822042804) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1576a7290)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x114e22442)) (leaf 0x1622a453889)) (.fork (leaf 0xfe1842f857) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43c871) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x145e84286)) (leaf 0x1822e45a899)) (.fork (leaf 0x1e21c436869) (leaf 0x720dc14827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13c8c8)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf21a432849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 32 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 47 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 28 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x108e0a264)) (leaf 0x1c62ac51883)) (.fork (leaf 0xf21642a849) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17def42a6)) (leaf 0x19231c43847)) (.fork (leaf 0x1fa2043e86d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x13e84c)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1c43682d) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c237c6c861)) (.fork (leaf 0x11318d) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e635468)) (leaf 0x1762b45582b)) (.fork (leaf 0xc217428821) (leaf 0x2023fc7d8f7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x11221441805) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15369f53c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x10a175) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1101e9)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x112e1e26a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x63e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3e871) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14167b284)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe21bc34831) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25442815) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x128e4a492)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe21a433849) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226448889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1686c929a)) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c839) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14227c4d88f) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 68, 2] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 46 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 2 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10ce12422)) (leaf 0x16a2b452825)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x15787e)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x137e6827e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x820e418821) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc49883) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x124641274)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea19431845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1f23646a899)) (.fork (leaf 0x18e23c44887) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14a8e4)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x19231444885))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11862926c)) (leaf 0x1622a444829)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c234464851)) (.fork (leaf 0x1021e438841) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14585a)) (leaf 0x1822e454899)) (.fork (leaf 0x1e220438851) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12d653278)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0x107169) (leaf 0x42004))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x172ede2a0)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10617b) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 26 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 35 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x107607262)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xf21642b819) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17aeee2a4)) (leaf 0x1151c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x130e5a27a)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfa1c436865) (leaf 0x73))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x15a2344280d) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11d633270)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc217c2c821) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea354698c5)) (.fork (leaf 0x10ea1b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14785e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c44819) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11161b268)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2b9)) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x13ee764ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21bc36831) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2644a885) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x127e48276)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xee19c31827) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1656c3298)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0xf21d42c839) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x107151) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 36 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 27 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 40 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10be10266)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1568fc)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13f8ce)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1c236468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x122e3e272)) (leaf 0x1da2f4568ab)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1721041c829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a6ad558)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4981b) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11662526c)) (leaf 0x1d22a453829)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f438841) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x148689288)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021c434831) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2644b817) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x12c651278)) (leaf 0x1822c454831)) (.fork (leaf 0x1d21e438869) (leaf 0x4004047f0fc1f03c060080))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x16fed85ae)) (leaf 0x1822c450841)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1822844e899) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 26 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 32 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 35 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 54 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x109e0c264)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1b21842c849) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1816fb2a8)) (leaf 0x1d2344648c5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x13365f4bc)) (leaf 0x17a2d452895)) (.fork (leaf 0xda1942682d) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1c237c50861)) (.fork (leaf 0x1622444788d) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f63746c)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c69897)) (.fork (leaf 0x18a25444885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1546a1540)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x113e2043e)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x143856)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21bc28831) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x107145) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x129e4c496)) (leaf 0x1822c4568a9)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14e8ec)) (leaf 0x1822fc5e841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 31 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(prev h 46 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 34 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x10de14426)) (leaf 0x16a29442825)) (.fork (leaf 0xfa1842e85b) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x18c711620)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x139e6c280)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x18210418821) (leaf 0x400708de1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x125e44274)) (leaf 0x17a2b45282d)) (.fork (leaf 0xde1a433863) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23846c899)) (.fork (leaf 0x14e25c47887) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14b866)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21dc3a869) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12e82c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x119e2c26e)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1aa34c49853)) (.fork (leaf 0x10e21441803) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14ce9228a)) (leaf 0x1f22e44c839)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x114197) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x13d84a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf61bc35863) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x151872)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021f43d875) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1822844c821) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 39 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 33 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x106e06262)) (leaf 0x1c629c528a3)) (.fork (leaf 0xf21642b849) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x179eec2a4)) (leaf 0x10e1c5)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x13065927a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1b43582d) (leaf 0x64048))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a2344280d) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x138840)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc217c2e859) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x14624c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15069928c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a865) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1422644b819) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x110619268)) (leaf 0x15e2a453827)) (.fork (leaf 0xfa1842e84d) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13de744e6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021c43786d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a815) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13b846)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xde19c31827) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15224444885) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x14c8e8)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21d434839) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1da3345686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 57 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 27 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x133836)) (leaf 0x15a2a452825)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x134e624c2)) (leaf 0x17e2dc59897)) (.fork (leaf 0xfe1c437867) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1c237450861)) (.fork (leaf 0x1a626c4a893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x121e3c272)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1c619c31823) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1b235c64899)) (.fork (leaf 0x3105209411021441004) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x157ea8290)) (leaf 0x10f1bd)) (.fork (leaf 0xfe1dc33857) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x115623444)) (leaf 0x1622a453829)) (.fork (leaf 0x1be1842f857) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43c841) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x144858)) (leaf 0x1822e45a839)) (.fork (leaf 0x1e21c436851) (leaf 0x820e418829))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12be50278)) (leaf 0x1822c454891)) (.fork (leaf 0xf21c434849) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x16f6d729e)) (leaf 0x1822f450841)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 32 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 47 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x10960b264)) (leaf 0x2c8550a614828c41022)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x154878)) (leaf 0x1131c7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x132e5e27c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xe21b42682d) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c237c68861)) (.fork (leaf 0x12223c46889) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11ee3646a)) (leaf 0x15a2ac4582b)) (.fork (leaf 0x1c21842c851) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be35c698c7)) (.fork (leaf 0x12a23444885) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x153ea053e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11361f43c)) (leaf 0x16e2bc53827)) (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14267d284)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1021c437851) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x12964b494)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21a433849) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a44c889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1696cb29a)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e42c839) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 25 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 31 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 46 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 34 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 52 7 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10d613424)) (leaf 0x15a29442825)) (.fork (leaf 0xb614c2581b) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18bf102ae)) (leaf 0x1d63346584b)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x140850)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1de1c43782f) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238450861)) (.fork (leaf 0x13a2644a893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x124e42482)) (leaf 0x1da2c45682d)) (.fork (leaf 0xca18c22825) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1c236464899)) (.fork (leaf 0x14e23c43883) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x15e6b5294)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x105177) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13783e)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae35469853)) (.fork (leaf 0x12621c42883) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x14be9028a)) (leaf 0x1f22e454899)) (.fork (leaf 0x1e21c428831) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1d239c648a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12de54278)) (leaf 0x1171b1)) (.fork (leaf 0xf61b435863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x173ee02a0)) (leaf 0x19a32462845)) (.fork (leaf 0x10a17b) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1e23bc58871)) (.fork (leaf 0x1c22844c891) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 26 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 33 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 49 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x132834)) (leaf 0x1c629c51883)) (.fork (leaf 0xf21842c855) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1538f6)) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43a85d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13165b27a)) (leaf 0x10f1b3)) (.fork (leaf 0xe21b43282d) (leaf 0x7c078))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11de34466)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xc21742c821) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x152e9e28e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22844c895) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x13583a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2bd)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x142854)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021c437869) (leaf 0x820e410819))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x128649490)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14d86a)) (leaf 0x1101bf)) (.fork (leaf 0x1f21e43a839) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 31 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 46 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 34 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10c611420)) (leaf 0x1ca2a452885)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x136e6627e)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfe1c43784f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1c236450861)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x13a844)) (leaf 0x17a2c45688d)) (.fork (leaf 0xd219431825) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1c23646a899)) (.fork (leaf 0x12e23c44887) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15b6af55c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xee19c2b837) (leaf 0x13225444885))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11762726c)) (leaf 0x1d22e4588a9)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1c234466851)) (.fork (leaf 0x1021f430841) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14968b288)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1e21c434831) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e25c49817) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12ce52278)) (leaf 0x1e230458891)) (.fork (leaf 0x1d21c434849) (leaf 0x112201))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x1706d95b0)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x10317b) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422744c821) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 26 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 48 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 35 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(bitC h 63 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(prev h 54 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10a60d264)) (leaf 0x16a29451885)) (.fork (leaf 0xf216424819) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x181efc2a8)) (leaf 0x1d234464849)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x133e604be)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfe1c43786b) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10413f) (leaf 0x1c23746c861)) (.fork (leaf 0x16224447889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x11fe3846e)) (leaf 0x1762ac5182b)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1ee35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1566a5290)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21dc33857) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3605009912c25044018) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x114621440)) (leaf 0x15229c52889)) (.fork (leaf 0x1be1842f85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021fc38841) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x144e82286)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e21c437831) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12a64d498)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xe21a432849) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3103205409812022443008) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x16c6d129c)) (leaf 0x2023045f841)) (.fork (leaf 0xfe1f43d83b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 25 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(prev h 31 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 47 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x10e615428)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xba16c2681d) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x158900)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x13ae6e280)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a25449885) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x126645274)) (leaf 0x1da2f45682d)) (.fork (leaf 0xd219c31847) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23644c859)) (.fork (leaf 0x13222443885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1616bb296)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1f22043c877) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11ae2e26e)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1b634c49853)) (.fork (leaf 0x14622c42883) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14685c)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x12f65727a)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61ac3184b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19a2744888d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x176ee62a2)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021f43d85d) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 39 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 33 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 30 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 36 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 56 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc0d1cd571de904160828eea83433c3c0d0cf0d03433aa40d0cd471d55007e0ce801f803e3ae20cec19d0343066c751419d833a06860cb8e92833b06640cec19d1d05006e0c9801a8333064c0ccc1991ce1064e0c981a1833e39720c9c1930343054c0d0c1890343391c0d0ce49034338f40d0ce3f034338bc0d0ce1b034338540d0cd251c2d006e00d81a1833206860ce81a1803e06860cd81a1832e068678581a1820a068677581a19e12068677a81a19de6068673881a19d06068674981a19d46068675c81a19da6068675981a19d6a068675481a19d56068675081a19d22068674081a19cde068673381a19cd206860a681a18f8e33da082c01f020b064c082c19f020b0664082c19d020b065c082c19b020b008c082c105034306340d0ceb70343391c0d0ced1034339740d0ceed034339c40d0cecd03433a0c0d0ceb303433a4c751401f803e06860cd8ea4803f007c0d0c1971d29007e0ce801f803e3a120cec199033b067473a4199833206860cf8e5e8333064c0ccc1991c99064e0a98193832638c20a9ce2902a7054c715418d9db606360c68ed88037006c0d0c19b0343065c0d0c01f034306740d0c19f034306640d0ceef03433bc40d0ced903433b6c0d0c02303433b440d0c10503433adc0d0cea503433a540d0ce85034339d40d0ce5f0343392c0c6ce3d031b34bc71f41059db6041676c81059d5204166a28eaa80473b6c011ced900473afc011cd4b1d81006e011801b833a006e00f801b8336006e0cb801b833e006e0c9801b9daa006e76b801b9d7e006e760801b831a006e72f801b9cea006e742801b9d2a006e752801b9d6e006e75c801b9d52006e755801b9d46006e749801b9d06006e738801b9cba006e00d81059c62041672381059c7a041671f8105820a06863bf8cf4803738a400dc01b1c5506360cc818d83260636725818d9c9a063671f818d9c62063602b8e2a80470634011c19b0047065c011c01f00470674011c19f00470664011c19300470624011cebb00473af4011cea900473a94011ce9500473a14011ce73004739d4011ce670047397c011ce4b00473934011ce3d004738cc011c0230343385470d419d833e06760ce8e60833f39540cfc1551cad06360cd818d831a3a9a0cdce990337000c74d418d832e06360c68e96832f3a240cbc1571d15063600f818d831a3a1a00fc1a1003f067400fce77003f39e400fce67003f398400fce55003f007c72b418d831a065e0d08e7a831b065c0c6c18d1cc9065e0cd8197832e394a0cdc19f0337066c71d419f8346067e0cf8e26834749440d1d24f1c2506860c681a1833a398a0c6c197031b063472841978336065e0cb8e388337067c0cdc19b1c49067e927819fa49a38420cec18d033b0664727418d832e06360c68e36832f066c0cbc1971c45066e926819ba496383a0ccc18d0333064c71a418d832e06360c68e20832f492c0cbd2491c19064e0c681938312387a0c6d249031b491c7054189a48e06269228e08830306049004183a3fe060668591fa8017002c856417f801642aa0bdc00b215105e600590a682ef002c8524175a146002e68190a080130024005cd9f001505ce00481739b3a002a003c009000f366c0054005800a001e6cb800682e300140b8cd95000d05ae002816b9b26001a0b0c00902c3357c0054003800a000e6a0800680030004001cd3d00050576000815d9a76000a0acc00102b334e400141578002055e69b800282ab00040aacd330005054e00081539a56000a0a2cd0d028b341468e41439a16050e6818d1a828334140a0cd0d1a3104fe681813f9a16345a09ecba9001504ee5d3800a82732e9400541319746002a096cba1001504865cf800a823f2e74005411d9732002a08dcb970015045e5b5800a821f2d9c005410d96ca002a085cb5d0015041e5ac800a81ff2d5c00540fd96aa002a07dc00b01f72d4400440f9801603e65a7800881eb002c07acb4d001103b600580ed96960022074c00b01d32d2400440e78016039e5a3800881cb2b4400340e3959e001a06fcacb000d0376562800681b72b0c00340c3953e001a060ca9b000d02fe54c8006817b2a4400340bb9516001a05cca89000d02de5438006816b001c05aca7f000902ce00380b394fa0012058c007016329ec00240af800e02be53b8004815b297c00140ab9196000a054c8c90005029e4638002814b205400540a39026002a050c8110015027e407800a813b2034005409b9016002a04cc7e10005025e3ef800281231f74001408f8fb2000a046c7d7000502263e98002810f1cc400340858e5e001a040c72d000d01fe392800680fb1c74001407b8e32000a03cc6f3000501de377800280eb1bb400140738dd6000a038c6e5000501be371800280db1aec00140658d6e000a02fc6b50005015e357800280ab131c0044053898a0022028c4b10011013e004804f894e002a026c4390009012e21b8004809310b4002404787f20012022c3f70009010e1fa800480830fcc002403f87da001201ec3e7000900ee1f2800480730f8c002403787ba001201ac3b5000100ce1d8800080630934000402f835a0022016c0b7000900ae05a8004805302ac0004025800200960528002804301fc000401f80ea000200ec0710001006e0238000802b00fc000400f807a0002006c03b0001) (ReplayFast.packedGroup 6 0x344218dc79919e90c6616b83198b92093a18bccf9062f1b5c18bcb8910f108a627382298452341a189c12f062704d409f422d9a1e08b655d822d845a3182188ca2b062328d468a430f954e0c3e5588140861b33dc186c165061b350c0b3430186020c3661a8cfc86170e8c68441eb83d6050a184cd11061331cc184c5e719fd0c166318d0e860308b4180c5a51a1d05b60b68cf685f31e8467a42f798b6343a17ac26b05eb33ec17ac82119f10bc647c82f191fe0b6e16d8cfe85df1154177c44b05df1144177cb3905d729ac68442e98d9221e2173c2f305cf112c30d42d78b160b5e60a8d0e85ab342416ac3bb02c70d141d140f982c633da063c0cd018f031c09f40e781f2039e07382d585923442168c37f1a0d0b3e5e982cf979a0512164cbe105932f8c0a24235907e08d2163ca71058f29cc2bc42c596720b166fd8b40857b27d435142bb8c460aee6c88620856f0ef42bc423d84d608f211bccfd046f08dc4a442b39a1e0ace66281b0835f343c0d7ccc7035d0ac667c82b190860ac64688880852b0a548b042af852a457a0b9c173237d0aae0b991c0854b0a548b142a1852a459214bc17323850a568ad829582e245720b9d1bb02e705cc8de428f8bca0a3e171862084bf097c8bc428d84be45da144c25f22f50a1e12f917c850b110c1f44283800e12e2140c3e905031884140c04d027d09fe574827f88a6342213ec16b04fb16241f4427b8cd609ee288861e84eb0abc68042698cd6099e6078267982a186a132c3851a0d098e20a8263881204fa130ccfb04c3374446041e3909a078e0f18cfc84bf45cc12fc00522e9097667c825d8d92096e40e888284b33184687425595f20502129cadd04a72b9c0a040ab9a2202ae65d80ab997202ae0558253815a3452128ccb91a21093e62f824f9c02316a126c08b049b020c689424b998e092e55d8c608493162430d405d80ba09263688cf2848f2dfc122c26b19f1090e0c882438fde33da120c07f028108fe0608140847b33e411ec273047b33ec11ec821110108ee57681408473050411cc8fd04731d7c4a34237841a08d6425814484672dd4119cb7f028908c64468231912a0512117caed045f2b6c59f422d98523442115ca671a1108a6274822989d608a667c82278dae21e2112c453044b2b9430d42238e1a3422110c825044320640a2421f819e248210eccf5043b1d7c10ec73b0f39086e0b981428423103c108c403027d083e3a48796841b33f4106c83f041b23ec4a4420b9a1e082e630820b9bfa317a104c3891a0d081e1548d00840b490c9294203a482494a0cec19d226908060ce913283ff067489841fd833a44ba0fdc19d225904160828fe283f304147f041f7820a3f7a0fac1051fb907ce0828fda83e304147ec401b80363dba081c1031eb507be0818f5883db040c7ab41e982063d520f3c1031ea506860d08f3283cb068479841e183423cba0efc1a11e5907760d08f2a803f007c79041d9803e3c7a06ac0d51e05075e06a8f008327064c76541d583263b22068c0d11d5d074e0688eac8337066c74f41d183363a720cbc1971d1d073e0cb8e8c8293052473f4147828e39b20e6c1471cd5067e0cf8e5a8397067c72c415382a638ba0e4c1531c5906260c48e1c838f062470d41c5a48a381a0e1cd0d183106fe6828a02837b343448641bb9a16163a0dccd0306a902e605c81b995b205020dbcb39036f2cec0dbc0b9036f37e40a041b596fe318a0d9c83d036721140a241b19a1e06c64ae81af984e31720d6c841035b21440a241ab9a0e06ae53581ab94ea06ae68481ab868a0dfa0d4c525035314b40a1419da2520676000912a820b3f54082c15d1fad007e06a801f9e0e007e00f8104833303bc0ccc0f1033333f40ccc13f03331dcc0ccc16b028103560c980d581aa066200fc0d5003f007c769419381a2064e0c98eb081ab064c06ac19d1d69034675480d19d56033e06780d199ee03463a380d18ea6034667a80d181a233ca067c0d5019f033c0d4ccf303531d3467a41999d9e066677381999dd206660118ec88327064c0ccc19b1d41064e0c98199832e3a420c9c149032706647404149828e05260c98e6e828f399c0a3ce69012b02540a3ccf7028f1c3c67d4095812a051e67981478e1633ea00dc1030037006c7ae41039e9e040e0b08f508037006c081c01f02070674081cf4b02073cdc081cf390207069c081c14702073bac081ced102073b4c081cebf02073b04081ceb302073aa4081ceab0207040c0a4c77d19e9051e0d081478036051e0c981478332051e0cb8147833a051e0cd81479e96051e0d381479e9a051e7998147834a051e78f81479e0a051e0a481479cde051e7408147828e06a674881a99d423ad20d3cf39034f3cdc0d3ced9034f354476d41a59e72069679b81a59e1a06966ad8f0e828f064c0a3c199028f065c0a3c19b028f3ce40a3cf37028f3c140a3cf07028f3bcc0a3cef5028f3b9c0a3cecf028f05240a3ce6f028f3a040a3ce91028f3a840a3ceb1028f3aa40a3ceab028f051c0d2c7c319ed052677a81499de6052679c81499e6e052673381499cd205260a481a58f8a33da00dc1a10037006c79a41a19e4e06860ac8f288037006c0d0c19d0343007c0d0cf2303433c940d0cf0d03433c3c0d0c1a1034b3acc0d2ced3034b04140d2cf050347)) (q (ReplayFast.packedGroup 6 0x6260678189848606266de80f8828f33d40a3c7ed028f25640a3c797028f0c6c0a3c74505a9042611a894882070624771401b8036007e081801f831a007e0c9801f81a2007e0cd801f832e007e0a4801f828e007e0cf801f82a6007e721801f9c7e007e084801f99f2007e00f81a199e606860308e3c803f063400fc193003f034400fc19b003f065c00fc149003f051c00fc19f003f054c00fce43003f38fc00fc01f034333d40d0c6cd1c7904260c68109832604260688109833604260cb8109829204260a38109833e04260a981099c86042671f81099c7a042600f81098db233d200fc18d003f064c00fc0d1003f066c00fc197003f052400fc147003f067c00fc153003f390c00fce3d003f007c084cf4702133cdc084c1d50213042475f418d831a068606a81a1803e06867a381a1834e3b8a0c6c01f031b3d240c6c1e5031b3d1c0c6c1a51e3506260c4818d804606360ea8ee4831306340c4c1530313390c0c4c19f0313051c0c4c1490313065c0c4c19b031303440c4c0231d89054e0a98189831206860e281a19c0a068670181a1838e068670a81a19a42385a00fc1a1003f007c0ecc1d703b33bd40eccef303b307641c9cf0d0727355c787426f872609be67c826f9fca09be1378fe6872733ec1c9cfe7072723847f2439187220e4e67a839392e241021c8c27520810e3e67d838fa0d20e3e1c78391932233fa1c7c2e520d10e361c6838f99fe0e3e680838fa0f20e3e1819076871b34441c6d079071b270483b438ba29e0e2e0b5915087130e241c5ccf7071745fc1c5c45523010e268c0838984fe45fa1c3d1b1070f001c8d94385a38e0e161aa91c48707473c1c1c00923a10dfe912837f8612488a1bed20d06fb483c180c3011a2101d639c814080cb01d4032c0651a290dee857837b93ee42c21bcc82110f101166138258808733f4021c0450087010c14c4377928e33f219fc33f1a010dd667b8375812a0dd6384837581f20dce0658cf286e323fc1b8c27919f90c7e67b831f9a120c7e0b3831f82d20c7e04a831f9a4e0c7a1b7d20306df0b5c90242dd85ba33fa1b4c79b19e90d961548d0086c30da4689435d9d7e0d763b48ec086b33dc41acc84d1ee50d5e4248d1486ab13ac1aac4ef06ab343c1aacb8b1a0d0d46684835194a20d466f68a4e869334541a4c84906931b0c44143438d4633ca1a0c2fb06830c0c1a0cd11068333f41a0cc27066d0cf667c833d970a343a19dc3810677348c1044339833e051a19bccbb1a210cd636486a2866342bc198ca0121610cae863832ba1920cae1b0832b86da344a190cd0f06432e24127431f94a60c764fa8cf285cb0b94680402d99ee00b667f802d862600b60b4802d85b200b616f802d8bca00b6016813e85db0cc419442d58ebe0b563b381408597309c65f426d880209b62068312823f32f4688408d9aba023658d808d966e0236098808d8276023667d808d86560236448808d99ee023667f808d85da0236046811f9a02047e337831e811b04f4046c11f011b2c9c046cb35011b0cd4046c329011b04c4046cb37011b04ec046cb1b011b3574046ccfb011b2244046ccff011b0cac046ccf7011b0bb4046c511011b19a4046c899011b221c046c447011b03ec046cd01011b0c84046ccf9011b09b4046c093011b33cc046c823011b0b2c046c169011b04dc046c135011b2b5c046c823011b3404046cb37011b2cbc046c08d05ab25b416ac75505ab1cfc16ac74905ab247c16ac14105ab33d416ac2ad05ab344416acd0f05ab309412c42cb99fe0b2e18e82cb85da0b2e06782cb829a0b2e16f82cb9a220b2e65b82cb997a0b2e4b682cb93420b2e6f482cb85ce0b2e67e82cb85ae0b2e13c892084db04c4136c11f04db2cdc136cb3504db04ec136cb1b04db3574136ccfb04db2244136ccff04db0cac136ccf704db0bb4136c26d059719a4165c321059733e4165c13d05972c9c165c33505970ca4165c5110597221c165c447059703ec165c0f90597059c165c0cf0597229c165c2d5011b33fc046c2ed011b3404046cb37011b2c6c046c31d011b2cbc046c96d011b2684046c61f011b0b9c046c2cb011b0b5c046cd11011b2484046ccb7011b32f4046c08d066f37a419bccfd066f272c19bc29d066f273c19bccf5066f1a3419bc6c9066f243c19bc79b066f021c0de42d599f60b5645382d586560b5667b82d591220b5667f82d585da0b566ae82d5827a0b5608f82d5964e0b5659a82d5866a0b5619482d5888e0b5607c82d5819e0b560b382d582620b5659b82d58cd20b5668082d582760b5658d82d5863a0b5619082d599f20b5628882d5910e0b5607d82d581d20b5667982d581960b5667a82d58fce0b564b482d593420b5630f82d585ce0b5616582d585ae0b5668882d592420b5665b82d5997a0b566f482d599fa0b564e582d5853e0b564e682d5939e0b5668782d58d160b5634682d5862e0b5650382d5921e0b5668382d5837a0b561a282d585aa0cde0588337837e2962136c8e104db09b467c4335915233ea198cd09066336d452b432d9a220cb665b832d9bd232f2195c99f19f50ca65288d0886433404190c66906433574190cb1b06432cdc190c131064304ec190c26b06430cfc190c31d064333fc190c89119f509b6680826d8cde09b6136831f867e0c76181831d996e) (ReplayFast.packedGroup 6 0x7e48c740d181a23b12081c0d102050a8606882a0875f48841d743e7a43e0eba1bfd21b06fd06068fc818087cb47dc0c04183a3ea060a146d1a905190f8e8d3828c850f451414343e1a2860a1a0ced12703390f7e892819c8403448c10043dda24208020ffd11f03fd0f6e88e81fe83fb446c0fe43d9a23207f20fdd11703f50f5e1eb90ce8293052485b43d7829242ca005d09f00150f5684e800a82ff426c0bf43d3a13205fa0bdd09702f50f4684a817a82f342440bc417787a205da0bad08d02ed05260a4817487a3052484741f7a0ce07da1e7d06503ed07d683181f4879b41840fa41f3a0be07ca1e5d05d03e507c682d81f0879341640f841e78792079a0eed05503cd05260a481dc8793052482b43bfa07e0f621ddd03d07b10ede81d83da876b40e41ed43b3a06e0f721d8d03507b90eb681983f8875740c41fc439187560e420e9d02d072105260a481d2875740bc0a4c14920210e4e80a814982923fe21c7c1491ff904167e88104871b3f4c08241d19f9e07421c5cfcd03a1073e7e581ce87133f240e741cd9f8e07321c3cfc50399072e1c381ca83933f040e54149829207221c3cfc3029305247d343859f5605260a48f8c87073e440a4c1491ee90df67bc814982923d8a1b7c1491ecd07be7a281ee86733d0c0f741ed9e8207b20f4c33903d1066e79e81e8829305240cd433982923cfa0f2cf1d03c90abe78d81e483c33c640f042ab9e2e07820efc2ab03bd065e78981de8293065c0a442ab9e2a065e0cb8ef68327065c77d41038326040a0eac1d50205065e0cb8edc854b3b840cbc1971d850a860cb8ec682a7054c19c4203a47a080a14bd23f0405071670181c4852b38140e2418183020eaa0c1c18306f906060c083ac8307060c1b7428d851a0ed2144c28907c505ce0b98382851b0a341db428985120f920b9c17307090a3614a829685130a341554173851205ca14ad1af07750a368d683e6851346ac1c34287850e0efa137c26f0791097e12f838883f307e41f5428785420a1a137c2950511097e137825e83f307e414642a1854245c214ac29522dd09be137916c83f307e48b542a1871a0a8214ac38b054909be137829483f307e4157438da29a0f2a1c5d14b079909be8a4838a83f3451c1f64175a11605d20fbc3d3076107d61ea83ce83e70f5c1e841f187ea0fc20f3c38f071907761f781dda0a60fca0e9d02b07ed041608283b283a307e41ef41cf83ee0f820e6c1f507f5072e0f983fc839309bc0e4cfbf03e1066e79d81e682933c440ee40d1829203420cbc19703a505260a4819a832f07240e841498292065a0e4c1cf039339f40e4c1cd039339040e541c5839207160e28e1885cb2ae46834205a476081610282e5a46e48ca151c2e5054733fc151c993054733dc151c2f31a0109d613a82a399ea0a8e4af82a399fa0a8e4bd82a39a1e0a8e4bc82a3854633e212dc39319f1019e033825a86eb1c341ba4469904233ea18cc35506310a160b582848497092c68741ab94e206aa06bc0cf01ad01960538064818b000c06242df85be33fa16cc2d919fd0a6614c8cfc88c705744674461918233ea1c0c3811a0d116e65a8d1088b332cc6884457928633f2229cc5d1a1d11366328d0e888f252c67e4445929233f2221c94519f910fe0008a608877055437a4005800a2b5a21cca4f1a1110de0b08816886b000c39a419981c20662219ca531a1110c652b8d08885f001c5af442d910233e2215c5d91a1d093e1278d0e885321ec67c4427910633e2212c87919f1108e43e8cf8883f1aac679416782ce33da093c12719e9106e3cb8cf4882f21fc67c416982d233da1d3c3a71a110fa60b583e882cb059467b44158f3a33d20abc1570e450c1e0988306861b33dc186c45106190f0633483c1878215e2034c069082b1b3467a440f949a3422206cb81081b2ddc0a2440b82d62a3a201cbe708072f9468a4307822e0c1a1ffccf907ff253c1ffc2351101054e0a98e4284df09bc7f443fd84de3faa1fdc26f1fd90e461c8904487f30e4482343f78722410a1c7c38f20d90fd61c7906e87e70e3c835438d871a41f21f8c38d20fd0fbe1c6907a87170e2c8aa43ed8716454a1c4c38923090fae1c49182870f0e1c8da43e7870e46da1c2c38523910f961c291ca87070e0c8e943e3870647521b7c36f24110df61be921286ff0dfc91343e184de3fba1efc26f1fe10f761c8904887b70e4482543d9872241321ebc38f20e10f561c7907287a70e3c83a43d1871a42021e7c38d21050f361c5915687970e2c8ac43c98712461a1dfc38923110eee1c391b8876f0e148e643b58706475a1d9c26f1fe50ec61c69084875f0dfc914401f803e3db21d6c36f24150eae1be92148037006c7c3422799f2089e4b48226875322641d4c88f0289096e02d825b80d6096e12d8cf2874b343c1d2cabb074b257463043a38cfe0e8e33c8d14874333dc1d0c441074304d40b4439f991a24821cec82919e50e6e0c2839b956e33d21ccc2ad1a1d0e5e6138304872b1b4c1cac6c31a290c0e17d830386060e56688839599fa0e566138cb8872721e41c9c88307272dd4183c09b0289076611a8882838f23ec49041a784e6220a0d2c82b034b206c16741a18d4e33ca0cfc307033f271c67e41918322067e3fa8cf6831b3044167418999ea06263cd81898f32))) (q (q (ReplayFast.packedGroup 6 0xf74293c3df0a4f4504293c46d0a4f1234293c3e30a4f42e4293d1a30a4f05e4293c25f0a4f0f24293d13f0a4f0eac293c3db0a4f405c293d1070a4f3ffc293d0ef0a4f0e1c293d0d50a4f3eb4293d0c90a4f431c293ca110971149641084fc8a33467428c405380a606a2291d0c90a47361c8634353a15e0d4e1a990b08a430e440ee451f82020cb2266c3c9099b3eb4266c4cd075514767ff9016899b133480b451b99f2146e41481d88a33137424640ef9d7e03be0778ec08a2f43f428bcd8d21f5144e57f85138fca2cf2287c4cb020114360808b3c8a1342bc284c9f9216106e668481b999e606e650081b883b3076467c450796e6141e5bd81448a0b3dcc282c1ad1ee10d9e864836786ce431a280c94f19f913fe47d814489fb33e427ec94f09fb0ffc27ec235052b36ec21341d9929e07620ccc76f0331071614a81c58d0a071227dc82719f513e610d83a889a7134c2c144f799f213de21384f7884a13de5bd823489eb109c27acdd5084513c680b84f0873b23f41ce44f381c204fa277cab509dd13a680b84e889e30eac1e444ef971206ba275d01709d742e4274c3ab09d30f240bc448b83ce122e878848ba21a122e1ee848b8726122e876848ba212122a272cc2b0609138e17b84e39bce1132270c4ed056d13768c584dd96024632071c90b01c50886110842c89b703c409f44d996ea114a26bc10104a1067e0cf8d1088cf216c26b40e38d0210da040c0e30101117e8c5845fa31a117e22f846788ce04fa26bc855028913561ec913c89a714a4269c521028513463d984d18f5605021cec73f1241087e10f839d81960e72267ccf9099f10b4267cdb10851130e3d284c2899b0e1c7ff44cb88ae132e043844489930d7c1c044c79a22131e57d84c797ba047a262c3f107cd0d1e8578347868e42c2261c7a91a29126e5c4849a86af210c1ab44c199fa130661684c18182115a25fccf7097f0c4c0b4433b8676341a25ecc13097b2b7c25ec9fd081512ee080823e84cb040459f41198232099636c841a807f099401fc03f05a106de06081b689733e9425cc3a91f4512de68384b7877a0b4225ac603096b17ec2c044b39c7a12ce0308e3e894b3fd4252c3711fed121e8f284878352478a1b0d0fd06c343ec1b0c4a906c328b468a41db9ee6076e0ed8f7086bf0d7c1b0423b9a0e08ee1c0823b85a208ee1b1848683d71d240f5c6cb0835040657a823a81ef040407bc0f7027d078e16b84a480ab078c0f5400d8b06003601a800d9a260036006853e80a70584164400d80aa0036029800d8532003600683808963343c258cc1109632dfc17b44af8e0212be5368156895b1bec256c23108c112ae77a84ab826e3bca254d0fd095328e487d436ba1920dae1b590c6847f2cfc11fcdf31675058e0b18d088103020411f41a199e606860d084a99b6a107a253cc2706ed01d63a58074894b323430d44a393e610ba250cbad0289127e8f2849f8592478a15ec2bd19e5120e241841e89370f0c68342bd8d960af224cd1e509332f6c8f14283869a0a0a24bc52b028512561a5813e892343f4248ca3321f5123686d848da1ae12361fe848c891f308c182448da1e61236877848da2161236883848d87ba122e1ed848ba282122e89f848b88da122e12f848ba3460f8a244c6f71a29121e01d813e890b3444242c2cf066d01a660982d480c30184034c06919e5120e02f836881930324241c0d3027d02fe59d80bf817e06da210c42109072af46874481858e11fe1e38d0688fb1bfc68a41fb83f644ea1ebd0e722090eb687390fe872742d486641498292434a0f3d0b521a505d60f3817483bb07740ba42b5a0260eb20e9c2b503a50e4680981d28397072c7fd41c983923fea1c7cf8f1f51077e0ef8fae870b3e3c7d743839eca3dda0cdcf651ef9065e0cb819a86fb0f5c0a4c14902ef05dc0f3c1e706df0e4415ac393056b0e3c0e5c1cb03d30e140efc38302a70df40a9c36f02a7054c0f4419384ea0ad20a9c19303bd03460a980d083ab054c0ea40d582a60352238c15308e10f5e0a983d68293054c0a4417782a605da0f3c15303cd0e460a983908727054c1c9438f82a60e3a0e5c15303950e160a983848707054c1c1437d82a60df21b7c15306dd07a60a981e883bf054c0ef42a182a60a82152c1530549064e0a9819288f32c14505447797d223d223acc3d183911ce63d890e86470c8c2ca435b890a120a06cc48501b1040e2a0835a81ab040c06a447182063bf20eac1d508e10a861508ef8854b0a9477c40d181a23be2238c0d11dfd064e0688192875f0ebc91743e787ce48ba0c0d1ef030111be8f6818087cb47bc1f243f1a3da0f92146c28d23c10f8e1f191e0850f0a1c1f843e187c20fc2236c287233111ae1f09198833b44440ce43dfa2220f7a1fed10f07bd0fee86f90f687f3437487b43d5a1be43e2005c00b21850efe1ea90c283ef0efc0fb43cf877e0f3a1ddc3bb079d0fde8059022871b402c81241059f720412157cfb90719006e00d8fa083cb006c7cf41d783ae079206ac0d5055d0a861508ede81a3034476f42a581a20a921fad2332471071670a81c487e7385c0e242959c2a0a521f6ce1705290a2614491de82e705cc8ee426f84de0fb21f8c26f2335097e137919483f3097c0fc43ef84be46421f6c25f232d07e60fc919287d7) (ReplayFast.packedGroup 6 0x33cc00bc3f3002f005c1f640e19d7e03860708ec083db07b42be44d583f2135688184d48b3b3e942cec8931f4516668a08599850e166612f85988b371d140a044298852166e6e7842286a7343c1a9c29b06a70a9c1a9ccfd06a70e9467a434786a60d1e1a38cf28b33468c1f144679ee6119e2338f708b2f040468841b7883606de0db831a80ff106c03fc07f063512967fa84a59fee12962528597920233fa2cacfa50b2b3e8c10cc8930433086467f41919e7206460c88f3689c7138c687444399fa110e22384439bd2110a2c7c2c908b1146653385188aa70bd42c243a7a3460e9e1f283a7a3420a22044ccf501131d8c044c08905f10c86421832190920c8618882348617208467d405580aa3dc20fcc1f90617122c185d1a306170fc4185c3e506170a24185d1e506174684185cc9b061746341f7418983120c2e4d08cfa83d733d40f5c74303d71fb420d41a7867e069e13981a79ace10920c4ccfb03130bcc0c4c66b0313068c0c4ca67031334240c4c5110313186c0c4c1e3031309ec0c4ccf503132adc0c4c9690313267c0c4c989031334440c4c189034f0c840d3c333034f299c0d3cd09034f14440d3c66b0aa50626538818994ce062668481898a220626234818999ea062655b81898cd606264b4818994e6062636b81898312069e04a81a78126069e67981a783d6069e3a481a79662069e1a181a789f6069e50d81a78b0a069e2e38578831333fc0c4c3090313299c0c4cd09031314440c4c469031333d40c4cab7031319ac0c4c1a303130bcc0c4c969031329cc0c4c6d7031306240d3c167034f0c2c0d3c3a7034f03e40d3c2c3034f0b340d3c039034f033c0d3c33f034f00b40d3c41b034f24840d3c26b034f16140d3c171034f2cc40d3cb21034f2c540d3c087034f286c0d3c4fb034f102c0d3c1a70281162e1b4858b922e0dda2c2c2730b0b09ac21241a7826e069e00281a79476069e2c281a786aa069e20681a7858e069e04e81a68b0b108c2c2c92b0b0b0a7c67e457f9af233f22a9c5c7058d01c603880048a4f08d42114449889203e228cc5111a1113ee68784fb971213ee56082f6836f01fc0dbc1b716750f0628883c089672e24259c49b05a10f1e50f83c7878e0b42246c05b024d0ba667c82e992ee0ba20f5c1eb19e9122e27d848b8966154a1f5c4b307d713ec245437d89f60df6259851886df12cc1b7c4fb091909be27d826f8966149a0fcc4fb04dd07be27d81f8838313ec1f5406b838201ae035837c82ef07040bbc06b02ed07a60e081e980d60dba0a9c06b02a707040f4410583820416035815281ab03540f7401b80360412157c01b055d034603580d083ab01ac0ea42a180d60a82152c06b0549077e03581df8382077a0cdc1c103350ce606a833888e301ac23843e189f60f820a4c1c1029301ac0a4428789f60a1a236c4fb08d90a36259828c870707041c143e389660f8a144c4b3051105ce259817288d713ec235425f89f6097a1f7c4fb07dd074e0e081d380d6074a0bac06b02eb07040ba41cb80d6072e0e081ca8afb07047b4457783823daa00fc01f1f09018600f8f8280bb0174030c06119f115d616b8575990215d618486208ae725ac2b9ccfd0ae7309c106457194ce2d022b7cd0f0adf2aa42b7c95d0adf30b4105456d812615b622880f88ad706142b5c18f0ad733d42b5cabb0ad71d3c132455f9462157e5148d1480eb33cc03acaed00eb2bd403ac0750abf107c2afc3430abf1e8c2afc9fd0abf0214080445b9a22116e613845a8abb2f04217455ba1fa156e51b90fa81bf2d0406fc32901bf030406fc0df028115660608559812e15660a0855995d63452141c4df0505083e67a820f8d92083a28bc9f1081508ae1ec822b83fa079628483ac83af0c240ebcc850c3d068e228822a8037007c00dc1e500373e2c00dcf890037006c0d1cf71034735947b940d580d6035606a81a39e1e068e78681a38346075a284d1130a13145c88a44fba2ce13ee27d85099a0e1426210916889f7459c27dcab922d112ce8ed84b38a2a476200fc01f038313ec0e0ccf3038312cc0e0ccf903833d840e0c1c11ebd13ee67d84fb9ec213ee41b8f5e89673d7c259c4fb1ec101ae71f806b80d612ce68384b38966142667c85098dba38f2035ce3f00d71424035ccf500d701ac71e45099c7e142671e85098966142636c8cf880373e0c00d41d788e2075a1a3c3470a13142468345578dae106a2aacc2508a50e9661383a48aa709bc2a9c28d0aa746942a9c4dd07dd154675f855181ee3b022a6c3090c450ef65df83bd978215320b1c3bd02c5153e5d8854f976615362a28d0882c7058c68444b7a15e12de1a790b0868b341c1a2c6d9068b1b241a2c4b7068b0d1467941638126058a2a4c3c30a930f1c59c454781f2151e00e816889a70ee4269454588a2186a2a0c21519fd14fe4e18d1485a74144169c2d3209d14f620f853d868614f6042853d8176040229dc38f039106b60d6842c8a73309c688453789ce14de1e185788a6715f4299cd890b011206240857889af344426bc4cb09ad14c616a83688a5f256c0d7448189022ce2295cd0f0a57256c295cc2b08a50a5667c8295852a10b2280c9ff085d08de280823689d73ffc27542b789ce0ada292c52519f114a68f2852980a6478a293d0db0a4f43cc293d10b0a4f)) (q (ReplayFast.packedGroup 6 0x3dec306cf930c1b3ecc306c1d10c1b401c306d01f0c1b0abc306c3f70c1b409c306c3b50c1b07dc306c3bf0c1b1b5c306c5110c1b3424306d1130c1b33ec306cfbb0c1b2624306c3890c1b33fc306d0510c1b400c306c4ab0c1b0f34306d01b0c1b0344306cd110c1b0fd4306c3d30c1b0ec4306c1970c1b0f9c306d0bf0c1b0f2c306c3830c1b0f44306c3850c1b42ec306c3870c1b436c306cfff0c1b0f54306d0170c1b0eac306c53b0c1b05e4306d0b90c1b14942fbc0fd0bef18342114525a1b6149686b8525a1ea14961ef8525963214968c68525966e14968ce8525894a1496813852599fa14967c4852599f214961bd85258b6a149629285f7846e17de46885f7992e17de1b085f7a3ca17da2dac6010b6b03ec2dac0f50b6b127c2dac4b90b6b0fc42dac38f0b6b07242dac3910b6b07742dac1e70b6b43c42dac5b70b6b44342dad1090b6b0f742da430b88d2248208eccf9023b33d408ec6d7023b2adc20d410784ea041e15681078552041e67c810799ea041e36b81078c16041e6be8107853e041e308810799f2041e67a81078dae041e083811d956e0da2083ccf9020f0c2c083ccf5020f1b5c083ccfd020f184c083c107023b0bcc08ecab7023b106c08ecb19023b0cfc08ec19f023b33f408eccf9023b185408ec93b023b047411a461599f2185636b8615884e18564588cfa8c2733e4309c30b0c272484309c8fb0c2724ac309c9270c2724c4309c4230c271034309cd110c2737ec08e46118552184667c861186161846156861199ea184636b8611853e184667e86119afa184613a861184e6184619786118b0a184614a861199f618465c086118a4a18462a7861185ae184655b86118be2184649583688c1f0aa4307c2ad0c1f33d4307c60919f5145e67a8517956e145e3fb841a80e33424038ccf500e32adc038c41b00e32c8c038cb1900e3145c038c35100e301c416a45f78c0217de86d85f7a1ae17de87a85f7a21617de1ee85f787fa17de62585f7963217de90c85f7a31a17de1f385f787e217de2fb836e8bfb13d42cfc85d0bf90dfe12f837f87de0dfe8d1859e836f06540db4205840a0dfe0c1837f86fe48b21cdc19507370e6c18d460d9a1218363b1860d8216183660b860d8862183616a860d946218365148356836f063c0dbc39b036d182e0ca860b8736106a0f5ccf503d72adc0f5460999f218265c3860991be182641082268c0b140c302c50b02850a1e300828783ce0a1e8a08287a1e20a1e2db8287a20e0a1e881828787b60a1e1ec82868c0344e4300c47f226d0b9e13982e78aee0b9a2ffc34b19e517f64958920848b2e24122452f8a5e343a260c4c10bfb132c0a045fb99ee17ee17085fb82fa17ee09581668bf30a6c2fcc2a90bf306c467e45f7a1c217de2cc85f78a4617de89f85f5a1a217d61ed85f5a1e2441a0d6c1ad19f117ce67b85f3819617ce17980f8899b33fc266d04f099b167426645f19ba22482270c26b09c3144427045ef830a17be55d8cf4872f33141cb45ed998e12ea2f5cabb05ed139668784e596ea139228ccb8506090b1e28c82c6862b0c542f5ccfd0bd7271c68845e98e9e145a23fca7308fd17462e885e98b96186a20ec419083b10742f4cd070bd31b5c67a447d8df211f22f3c18f09391156688845584a211566ff8458823b046c08ec11d08b109fe13f845588aa33da2f0ccf50bc30b5420a42dd85ba178602682de8bbf438c2efc52321c1177628885448bb714542edcbbb0a89176628a85d998fe1532121c575048736442a64195832a090e1218cf48bab34442eaccfd0bab129c2eacc270bab0204128431d863a0d0a2e9c12104a115de0cf833e84d3144413442e798860b9e4328444851319bc173405980b20a2602e842482e705cc2bb426f86f609ba0c0c28903010f9614483e48aef0a248f5401f803e3e7219cc01f1f3501860308f9a81ab03542bb4199867215da077cebf01df3b04077c0ef0333066467e4195832a3402121c2431a01170e4ad85c2895b12b467d43c786aa0f1a259c355096516ae2d58d0e86a70aa41a9456d8ada33da1a2c6d70689153e5da854e877b2f0c1de44bd955a12f2226c44d1a1d075e15181d683c70a8c0f141c5838a33ca2e6c4530b9b24ec21145c99826102a2e2c37105b9170e60985c39566170e66285c3970a170e6138c668b8324ac27ac4f519f116d61ed85b48b7f2e1412744a1976e12822dec3f30b7b004c1f645b7a1d616de87685b78b6e438a2ddcd0f0b77485c2ddcc0f0b7748ac1f344eb870e13ae275836e8a6f19c429b425595e209521bdc34706f70dec68445b98af209ce1398d00874b0fbc8d241eb99ea07ae36b81eb92d207aa120c3a51a1d030e06182418482111a214c42919f116de87085b78a460e4a2dad13f0b3116ce10085b38b3216ce89f85b187b616c60ff85b18a12440a2d7c4ed19f1086e10a821a8b5b010419d45ab984a16ae55482588b5302740a244a7894e33f22d3c2a91a1d030e22280c38186111a2d2c2a719e9168e67a85a392ee106a226c44d0b47378c229428f88820a3a2d0ccf70b4303e42d0c16d0b43113c189448b84e6122e2c2848b884e122e04e8232850f44fc143d13d050f0a1c245421b8972086e2ca821a8a770f2429dc1f10a77414429dc3910a77167429d459fa34215f614491e8802f) (ReplayFast.packedGroup 6 0x1d0c061cf0f01870aac061c0d501873dfc061cf9701870644061c1ed01873dec061cf9301873ecc061cfbb01870e24061d0030187406c061c3b1018712ac061c0d10187065c061c38301870e14061c38701873ffc061d01701870eac061c1f3018733ec061c53b018705ec061d0bb01874224061c179018742e4061d0d70187244c061c06101873edc061c1d10187401c061d01f01870abc061c3f701870ed4061c1f7018707d4061c00b018705fc061d0bf0187436c061c3d50187148c061c73b01871d3c061c10701870bcc061c749018733cc061c0cf01871b5c061c56d01873424061d11301870474061c0c303df02540f7c8af03df22a40f7c5a103df03e40f7c22703df0a540f7c31703df3e940f7c17103df09fc0f7c44b03df2e040f7c83f03df48640f7c38f03df05040f7d19d03df02240f7c1c903df12440f7ca2f03df0e440f7d10b03df10c40f7c1dd03df0f740f7ca1d03df28640f7c1e703df45040f7d0e103df43240f7d0f103df16dc0f7c26f03df0e4c0f7d10703df440c0f7c3ad03df0f6c0f7c3d903df07ec0f7d13f03df44f40f7c1ef040b0704102c25f040b4694102d1a1040b467c102c3e5040b05cc102c3e70409030e68480c399f6030e67a80c3956e030e3a780c399f2030e36b80c399fa030e12a80c38946030e07680c3907e030e0ec80c384e6030e46e80c391a2030e2bb80c381860b0622382c195b20b063b182c18eca0b062af832884ab342412accf504ab1d3c12ac73b04ab33f412ac0e904ab0954160c0df05830c6c160c7e705831fdc160cb2305830ca4160ca2f058304f4160c3210583030c160c261058309cc2bb40df9a12037e3b380df8efa037e05c80de84ab342412accf504ab2c9412acb3704ab0ca412ac31b04ab28bc16a411d97660476458811d9782076200cc3f3003300641f64107a316041e12a918c811f15642b8408999f20226206852680e30aa4038c2ad00e3183c038c29f00e333f4038cd7d00e309d4038c10700e301c4044c32f011333ec044c9a101130bd4044c27301130a54044ccf9011333d4044c6d70113154c044cb81011308d4044c31701132124044c84301132ddc044ccfb01130624044c07b01133424044c4ad01130224047c2d7011f2adc047c369011f106c047c763011f145c047cb23011f2c64047c311011f0d5c047c431011f27c4047ca19011f070c047c43f011f11d4047cbdd011f33bc675408999ea022636b80898be202264958089956e0da203dccf500f72adc03dc5dd00f70da403dc2d700f724ac2f84071820e01c613a8071855a01c6154807199f201c667a80718dae01c630580718c1e01c614f807199fa01c66be8071823a01c6160807191f201c647d807199fe01c617080718aee01c668880718a6201c6234807180e201ee55b807b88a201ee288807b8bba01ee1b4807b84f601ee0eb807b8b8e01ee495807b926201ee25a807b884601ee58c807b9702163a038c27500e30aa4038c2ad00e30a7c038cd7d00e3183c038c10700e30474038ccf900e311a4038ccfd00e30624038ccf500e31b5c038c60b00e30b04038c8f900e333fc038c2e100e315dc038c91500e323ec038c8fd00e33424038c4a300e301c403dca2f00f70c3c03dc30b00f72c8c2f4407191f601c667c807199ea01c636b80719a1201c6251807191f201c647e807180e201ee187807b861601ee1b4807b93e201ee495807b886601ee213807b915e33ea038cb2300e30d44038c07b00e333e4038ccf500e31b5c038cd1100e331b4038c08900e31f2c038ccff00e32adc038cb1900e30da4038c00500e324ac038c93100e301c4047c137011f1efc047c427011f1164047c7c1011f22bc047cbdf011f11dc47940898112023e0478004894733e4251c40d0947108c251c4a304690c7e13f831f81ba0c7e310831f85860c7a298ccc31a2114961c48fba8a47436c291d0f30a4743d4291d0e10a47148c86a430b99ea0c2e187853085830474160d00f058333e4160ccfd058333d4160c6d70583182c160cf3705830624160d1f105833b64160c35d0583080c160c2a3058315dc160c33f05832adc160c36905831d8c160c76505830c2c160c2d70583313c160cde505832474160d2190583145c160cb2305831834160c545058317dc160ccfb05830a8c160c5450583444c160cd090583188c160d22b05834224160c37b05831294160cf89058333e4160ccfd05830d64160c06105830664160cf7f05833e5c160cfb705830754160c7cb05833c3c160c2ab058307b4160cf7b05833e4c160cfb305830744160d0070583407c160c2af05830fdc160d02705830ed4160c1f705830efc160c20305832624160ccff05834144160c4ab05830b04292c3cd0a4b0344292cd110a4b0fd4292cfa30a4b0f4c292c1970a4b0f9c292cfad0a4b42fc292c3830a4b073c292c38f0a4b400c292c1cd0a4b406c292cfff0a4b0ec4292d0170a4b0f2c292c3ab0a4b0f44292c3c90a4b42ec292c1790a4b436c292d0b90a4b0f54292c5251f7517de2fb8cf88c1b2c8c306cde50c1b48ac306cc4f0c1b4864306c91d0c1b33f4306c7650c1b1d8c306d0890c1b0dec306c4a50c1b3e24306ccf90c1b0d64306c0610c1b0664306cf7f0c1b3e5c306cfb70c1b0d74306c1d50c1b1f2c306cf0f0c1b0aac306c1ed0c1b)))) (q (q (q (ReplayFast.packedGroup 6 0x2267bd80899f26022606a80899efe02267cb80899f6602262928089a006022680d8089876202264c48089a0a202261e5808987a2022685d8089895602260688089832e02261c18089870a02268f880899f7602261c380899ffe022680b8089875602261e4808982f2022685c8089a1ae022603080899f6e02260e88089a00e022680f8089855e02261fb8089876a02260fb808983ea0226005808987a6022685f8089a1b602261ea80898a4602262348089a45602261018089867e0226688808987ea022604480b3889602ce05980b79a1202de88980b7823a02de1ef80b7816e06463108191858606460b3819182d2064604a81919a4e0c7205bc4a5016f403c05bcf89016f09d405bc37b016f0b5c05bc5cf016f248405bd219016f23ec05bc3e7016f128c05bc0e9016f03d405bc55b016f127c05bc4b9016f442c05bc3f1016f0e3c05bc3dd016f0a1c05bc1c90a4102ce2ee80b38b8e0f02044c27501130ab4044c2a9011333e4044ccf501131b5c044c07101130624044c1b701130a8c044cd7d01130cfc044cd110113067c044c60f01130a7c044ccfd01130814044c46901132adc044c36901130224059c5dd016701ec059c45101671444059c2d70167171c059c5870167108c059c1d701671604059c92101672e04059c05303210226156808999ea022614f808999fa0226154808999f2022636b808984ea022655b808986d202263af80899afa0226101808980e202260c48089836e02261518089867e02261fa80899a2202263078089a04e0226102808988d202268f880899a1202268898089823a02261ef80898166022604480b793e202de18580b795b207ba059cd09016733d4059ccf901671b5c059cab701670da4059c75f0167145c059c0ed016703a4059c4a301670b5c059c0b30bed022667c808999ea022636b80899a12022608e808984ea022655b808986d202263af8089931202268288089a11202260618089854602262528089a01e02267c48089844e022604480b789fa02de47d80b7915e02de49080b7881e02de16b80b3816e02ca113d113044f3424113ccf5044f09d4113cab7044f0da4113c765044f1d8c113c75f044f1374113c517044f4674113d22b044f0dec113c5b5044f0c44113c3e7044f10c4113d219044f2b7c113c5cf016508164d08cfa827332042a6412d827204b6096833683df33d40f7cab703dd02ce059820586160816129831e83df2d0c2cb40b3815e02ce059830a832324c419b4071855201c667c8071855a01c6038819183d633da06fd1e501bf127c06fcc9701bf327410640dd8c02037606a80dd9efe03767cb80dd9f6203761c480dda006037680d80dd876203761e580dda11203761e880dda176037603080dd9f6e03761c580dda00e037680f80dd855e03761fb80dd876a03760fb80dd879a037600580dd82fe037685f80dd87f6037610180dd9e6e03760f680dd9ef603761fa80dd9f2603761f380dd9f5a037627583f0811f23ec221407199f601c6038808f931233fa038c071011f247c04740c399f2030e42180c391a2109a047c275011f33ec047c60f011f0aa4047ccf9011f3224047c469011f0a7c047ccfd011f2624047d051011f0dec047d00f011f1294047cf89011f0d64047c061011f0ab4047ced9011f33d4047c35d011f0754047c071011f1d0c047cf0f011f0aac047c0d5011f3dfc047cf97011f3edc047c191011f07b4047cf7b011f3e4c047cfb3011f0744047d007011f407c047c2af011f0fdc047d027011f0ed4047c1f7011f3eec047c389011f400c047d01b011f0ec4047c1f5011f002c047c4ab011f0344047c197011f0e0c047c385011f0e1c047cfff011f405c047c3ab011f07cc047c17f011f42fc047c53b011f05ec047d0bb011f436c047c3d5011f148c047c73b011f1d3c047c107011f2adc047d22b011f1d24047ccf3011f033c047c189011f47c4047c6d7011f35f4047c203011f4224047c179011f42e4047d0d7011f030c047c195011f0ccc047c18f011f0e6c047c2d5011f023c06ec0dd01bf342406fc11d01bd037630080dda33a037615480dd99f2037614f80dd99fa03761ac80dd8322037678780dd855a037667a80dd86ba037676c80dd8956037606880dd832e03761c180dd85e6037691580dda3e2037625280dd9afa037610180dda01e037681380dd9f1203762ee80dd8126037622880dd8a22037613d80dd8b9e03760b280dd856e037616680dda432037687080dd9f46037668880dd87ea037687780dd871e037616280dd87ce037688680dd8392037656c80dd81ba07be0ce81ef872207be88a81efa1fa07be0ee81ef87ba07be88381ef83ce07be8a081ef87b607be2db81ef88da07be89f84d4811f1d94047c767011f4674047cfbb011f33ec047c73b011f1d3c047c107011f2adc047ccf9011f11a4047d22b011f1294047c6d7011f3e24047c37b011f22bc047c8a9011f089c047c295011f0c5c047cfa5011f2e04047c843011f20fc047d219011f0e3c047c089011f0724047c391011f0774047c1e7011f43c4047d10d011f0674047c08f03df44540f7cd1103df0fd40f7c5b507cd023e05c808f8df6023e380808e81871804061c37b0187409c061c4a501873e24061ccf9018733f4061c35901873b64061ccf501870d74061c1d50187) (ReplayFast.packedGroup 6 0x9560ce825583ba09560f38255a1d6094e88485b280ff2c6c03fc07f0201089e1a48cf8840b0d74102c55119f904260848cfc8037007c00dc01b1f75007e0cc801f803e08167bf8205840a089e67e82278672089e0ed8f88840b0664102c01f040b3dfc102c33903df0d647c5419186f606466838191868e06460c88d08833306640f5cf3903d7065479b41d783aa075e15581d783c2075e78681d7895603420e7c601039f12940e7d00f039f3eb40e7c1cf03af400c0ebd01b03af0ec40ebc3cb03af0f440ebd0bb03af0dbc0ebd0b903af05e40ebc3c903af0e3c0ebc3ab03af073428e41b799ea06de0a081b785aa06de552831a83230cc40c8c4b719e504a61b38129865604a6094813e831317041b440d59262105205bc18f067d01ee03d80b799ea02de03080b79a1e02de56080b784ea02de68880b7849e02de5c480b799f202de14d80b799fa02de613824a8113349c0b4407b80c201ee153807b99f201ee13a807b9a1e01ee5c4807b9a2201ee55a824e80e3037c038c007090d01861548061855a018667c806183d6018613a80618552018615680619afa018614f806199fa018681380618c1e01860388061840a01869158061854601868f880619f12018667c806186b20186030807b9db201ee67a807b86ba01ee0ea807b894a01ee36b807b840601ee807807b86f601ee67b807b9e1e01ee0c4807b88d201ee155807b836e01ee06a807b9e6e01ee7bf807b83da01ee7cb807b9ef601ee7db807b9f2601ee157807b9f6601ee1fb807b83a201ee803807ba03e01ee1da807b83ee01ee03d8089819e02263a4808999e602262b680899a1202268898089811202de13980b78aa602de18b80b7884e02de67d80b79f7602de5c080b796ee02de84480b7a43202de41f80b7846a02de4c480b7871202de25c80b7877e02de2ad80b799fe02de82880b7a00602de7d680b7895602de1e680b7a03602de1c380b781a202de1e980b7876202de7ff80b7832e02de85f80b7879602de80b80b7870602de1e880b7875602de1c780b7a17602de1e480b7839202de86d80b78a4602de0bc80b7872202de1ea80b787be02de88580b7a17202de0ee80b787ba02de86b80b79a2202de1fa80b7893e02de14384c4816709cc059cd090167033c059ccf701671884059c0f9016705a4059c58901670254059c31301671184059c171016704f4059c0b906510226151808984ea02261548089855a02266be8089853e022667e8089a04e0226307808980e20226102808999f2022667a80898dae022667b8089831202260db808980f6022606780898e92022667980898ada022688980899a12022648f80898e9e022639d8089a01e022625280899f1202261ac808980c2022676c808986ba02260ea80899e1e0226155808981aa02267bf80899f2e02267db80899e6e02260f680899ef602267c980899f6602260e88089a00e022680f8089855e02261fb8089876a02260fb808988d202269158089a3e20226101808986f60226059808999f602264c48089a112022619f808999fe02268288089877e022625580898a4a02261e680899a2202261fa808981a20226801808987a602260cb8089a036022685f8089870602261d88089870a02261e5808987a2022685d8089a1b60226291808987aa02261ef8089811202de31080b782d202de7dd80b78b9e02de2c380b78b1202de15f80b7862602de1c380b7a43202de7d180b782e202de7ff80b787ce02de1c780b7828202de80b80b7839202de24880b7875602de1c880b7a21602de1e480b783ba02de1ee80b782f202de85c80b7a1ae02de14380b787e202de8f280b7a3c602de02980b7970202de4f9855c816733d4059c74f01671cec059c0cf016733ec059ccf701670a8c059c98901670cfc059ccff01670b0c059c169011309fc044c44b03dd01ee03d808999fe02264c48cfa80f7403c03dc4a500f70aa403dcf8900f733e403dc29f00f733f403dc35900f7018403dc2ad00f73b6403dccf500f70d7403dc1d500f73c3c03dc2ab00f7035403dcf7f00f73e5c03dcfb700f709d403dc6d700f733dc03dc07100f7062403dc1b700f73cdc03dc1ed00f73dec03dcf9300f73ecc03dc1d100f7401c03dd01f00f70abc03dc3f700f7409c03dc3b500f707dc03dc60f00f735f403dc20500f711a403dc2a300f747c403dc37b00f712ac03dc52500f7034403dd00300f7065c03dd01b00f70e0c03dc3b100f70e1403dc1f500f7002c03dccfb00f7262403dd08900f7414403dc3d300f70f2c03dd0bf00f70f4403dd0bb00f7436c03dc52300f70f5403dcfbb00f70e1c03dcfff00f7405c03dc3ab00f70f2403dc17900f742e403dd0d700f7022403dc27300f7154c03dc31700f7109c03dcb8100f72ddc03dd21900f720fc03dc07b016708d4059c4b901673424059d1130167156c059c38f01670f7c059d10b01670724059c3dd01670e44059c1dd01673444059d22b0167080c059c49f01670a1c059c3f101670f9c1fa408986f6022613a8089855a02266be80898552022667c8089853e022667e80898c1e02260388089854602268138089840a022667b80898312022667d8089a11202268078089894a02267c4808986b2022676c808999ea02261ae808983aa022678780898556022636b8089836e022679b808983da)) (q (ReplayFast.packedGroup 6 0x82e219820b9f5a082e1c3820b892a082e80b820b8756082e0f9820b87a2082e21f820ba1b6082e879820b8036082e0fb820b877e082e1fd820b99e6082e068820b832e082e1c1820b88d6082e0bc820b88ee082e86b820ba1de082e886820b833a082e129820ba1d6082e868820b83ce082e195820b8b7a05d20e7c38f0391069e1548cf881670a8c05940e58282039616a81a6816702cc072cdbf01cb244c072c91f01cb3404072c19f01cb33ec072c98901cb33fc072c2fb01cb3444072c0e5039f0d940e7ccfd039f343c0e7c4a7039f309c0e7c781041503963a480e599e6039606780e58e8603960e780e58e7603963a780e59b7e039605980e59236039648f80e59a0203960c780e58896039607c80e599f603964c480e599fe039617d80e582d2039667e80e58cde03964d080e58586039631080e585c2039668880e5977a039604a80e58ada039648980e599f2039630480e591be039613080e59a0e039613680e594d6039666580e581ca0a063c683c081cb0504072c0b901cb0a04072c0e50651073e0e7831f999634420e7ca6b039f02cc0e7cdbf039f1d3c0e7c73b039f244c0e7ccfb039f26240e7cd01039f33fc0e7c19f039f0bec0e7ccfd039f34440e7c31f039f0d1c0e7c0b9039f1df40d3cc3306ed02ce05981a79a1e069e66d81a7834e073e05981cf9a1e073e6df81cf923e073e1bd81cf9a02073e33781cf867e073e6b381cf99f2073e5c281cf95760bda0c8c191039d03760c880dd894a037225bc4a5099907b60c885b683d707ac0f644a38c021662235c4a50a750fae0c883eb8c020faa1bec60106f90dbe300836e80d71294035c1eb00d706440354177894a05de0f5817683d312940f4c1eb03d1054e0f58152820b07ac08241df83d6077a0fdc60103f5065e0f5819680170644005439383220e4a1f0c60107c10526252814983d605220f3c19103cd0fde300846a83a707ac0e9c4a503a505d6252817583d605d21dfc191077d072e0f581cb894a072a0e4c4a50391006e00d83f7894a0fda1c6c4a5071b006c1c64495894a3ffa23bc191217111d6300913c803f007c7da419983323e02236c01f1f6d11662529002888f1294803443f832242ea219c191217d104e300913e881b18048a0439b83323dfa059c0b30737332c68840b3834e02ce6df80b3873602ce04a80b399f602ce5de80b386f602ce33280b3816610363c6840d9a02103619f840d8552103614f840d84e6103667c840d99fa1036130840d90420f0604684f6816736fc059c749016733cc059c0b3078333ec1e0cbbd0783069c1e0c37b078319941e0c44b078329ac1e0c0cf07831d0c1e0c16907830c241e0c74f07831cec1e0cd0107830cfc1e0c2a90783183c1e0c29f078309cc1e0ccf90783341c1e0c821078310641e0c9130783247c1e0c9a1078326241e0ccff05033444140c12f050333f4140ccf90503033c140c10105030cb4140cbcd050313dc140c77f05031e4c140c44305032d14140c869050308d4140c0b9050310bc140c17105030b84140c34f05010e6e0d3839b819e0e6e3a1839b88960e6e07c837b831e34020d3c37b034f343c0d3ccdb034d0dee059837b9b7e0dee3a7837b8e760dee67d837b9a020dee154837b853e0dee67c837b99fa0dee46f837b90420dee184837b9a220dee665837b868e0dee080837b8f1a0dee196837b979a13da1bcd0ef06f34344143d10d050d0ce624a828084fb104c13e431b931233ea059c0b30637332c68841c385ae070a059cd01016736fc059c0b30637063c18dc3790637343c18dc66f06370cfc18dc2730637359c18dccf906372e1418dccfb06370c6c19cc91f06710de6680837981660de60c783799afa0de619f837999f60de64d0837988960de62b4861e816702cc0d3435185ae18820d3cd11034f1cec0d3c74f034f29ac0d3cdbf034f0c7c0d3c0b9034f247c2d540b394d602ce68080b38e9202ce67980b39b7e02ce3a180b38e9e02ce39d80b39afa02ce15480b3853e02ce67c80b399fa02ce1a880b3812a02ce04980b399f602ce5de80b391be02ce41080b388c202ce6ec80b3934202ce67f80b386f202ce0ca80b38fce02ce3c680b38fee02ce19f80b3834e02ce27a80b389ee02ce5bd80b3864202ce19480b384fe02ca1bcc3471a210d463a183518e9e0d4639d835186a20de60ca8379868e344213ec34b04f90d465358351819e0d4607c835184fe0d4618f8d10868f29ac1a3c34705810d2655280b8868f02e41a3caa509750ce63c982f686633afc068431f82020c7e160831d8f1e2d0a18dc37919f10c3e310830f80a2187a185c5870c450b860b882e18ade0b862c483128583332c28642af8c020abe86d82afa1ae0abe87a82afa2160abe1ee82af833a0abe2cc82af86de0abe89f82af8bbe17d214ad19d052b1374129405580aa3dca143d0eb04a71804129422b87ae08aa137c4b919f509560cc825583d6095625282558322095630082559efe09567cb82559f6209561c48255a006095680d8255876209560ea8255855609560f682559ef609567c982559f5a09561c382559ffe095680b8255875609560f9825587a2095685d825599fe09568288255895609561e4825581a209560bc8255832e095685c82558706095686b8255871e095687782558392095688682558722) (ReplayFast.packedGroup 6 0xf6419cc41305c311d416dc25f05b70fbc1d341df832a077e663856a805f0b64017c02f05b500c66808031816600c6335803199fa00c668380318a6600c668880318062077e27381df8af2077e1e281df8772077e1ac81df9db2077e81381dfa456077e22881dfa226077e22081df889e077e10281df8e9e077e39d81df8066077e08381dfa33a077e10181dfa3e2077e3a481df8e86077e17f81df8242077e00881dfa432077e0ef82e1931241420efcf0f03bf438c0efc4ab03bf0fd40efc3e703bf341c0efcfbb039b0e6c0e6cf97039b11b40e6c1d5039b0aac0e6c1eb039b3dec0e6cf93039b3ecc0e6c1d1039b111c0e6d01f039b0ed40e6c525039b11640e6d01b039b0ec40e6c1f5039b0f4c0e6c433039b077c0e6c153039b0734170c49505c3405c170c3ab05c307cc170c3d105c310fc170d0db05c343cc170c3c905c305e4170c47705c3435c170d0ef05c34434170c3dd05c31034170c01b05c307dc170c3bf05c30fec170c3df05c30724170c39105c30774170c28705c3079c170c1ed05c34424170c3db05c3104c170c25f05c3468c170c3e505c34684170c3ef05c311d4170c22b05c30e4c170c06b05c34324170d0c705c30db417041218e76048601981218e9e0486080812199fa04866808121833e04866df81219576048666381218ae60486613812188b6048618181218976048609083398f1a0ce63be833984660ce62c58c668493438c124c39b04933e5c124c46d04930754124c2ab049307ac124cf7b04933e4c124cfb304930744124c4470493407c124c3b504933eec124c38904931164124d01b04930ec4124c1f504930f4c124c43304930344124c19704930e0c124c38504930e1c124c4950493405c124c3ab049307cc124c3d1049310fc124d0db049343cc124d0d7049343bc124d10d04930f74124c40d0493006c124c1f704930efc124c3fb04930f7c124d19d04930c74124c0190493054c124c1c904930e44124c1dd04930a1c124c1e7049307b4124d10904930f6c124c4130493097c124d1a304930f94124d1a1049309241f7431d8a160c76871831d9a0e0c76302831d890e0c761b5831d87e20c76868824da1d60a520fcc39b03f33e5c0fcc46d03f307540fcc2ab03f307ac0fccf7b03f33e4c0fccfb303f307440fcc44703f3407c0fcc3b503f30e240fcc45903f3406c0fcc3b103f307d40fcc3d303f310cc0fcc0d103f3065c0fcc38303f30e140fcc38703f312540fcd01703f30eac0fcc1f303f30f440fcc43f03f3436c0fcd0f303f3435c0fcd0ef03f344340fcc3dd03f310340fcc01903f3054c0fcc1c903f30e440fcc1dd03f3079c0fcc1ed03f344240fcc3db03f3104c0fcc1f9049311d4124c22b049301ac124cfa5049308547d14211998608461a4821182020c72019cd01006719ac019c2f300671d24019ccf3006736fc019c74300671d3c019c0cf0067112c019c18f006703e4019c169006733ec019c365006733e4019c46900670844019cd0f00672aec019c91f00672684019c989006733fc019c3a100670924019c2730067095c019c3170067341c019c3c3006709b4019c5e7006700cc126c355049b093c68840339a0e00ce0958033825e00ce19d803380660936020824d849a0ce618983398672145e00a851780720b42124c66b04930bcc124c33f049335e4124ccfd0493343c124c2c304931884124cd1104930b5c124cc270495084667c821188d20846225821185e608460c7821199f608460b482118cd608464d082119312084667f8211825e08461d082118422092628b824984e609261148249849214762b2851d8bce1476030851d825e1476683851d86761476020851d862614762c483388493092428ec3130a3b018428ecd070a3b0f0c28ec5ad0bcd145e0c785178896145e335851785e6145e19f851780c2145e16185179a0e145e31085178786145e27385178b12145e2f385178676145e020831286cb34041b2cdbf06cb0d9428bcd0f0a2f0a6c28bcabb0a2f33f428bc5170a3b247c28ec53904b1145e1b285179a1e145e6638d108a1b05e4286c4770a1b435c278434982020d2625d834986922cf227ecab70ae113de24a84f7870e3eea1f9c55f0871004e15783f0802333cc008c3ed00230fcc008c0110027004c68944f183ce13c687884f183da13ae88684ea8033006467944eb833a094a072c0e519f913562d78d06899b0f6423a40e7a3e2039e1d580e78792039e0bc80e788ee039e86880e7a1d6039e88480e78b62039e12980e78402039e20980e787e2039e20680e784be039e8f280e7a3c6039e8d180e781ce13361f284cd897213368d084cd871e13361f784cd8392133623a84cd8722133611584cd83ba0e4a262c3b1098b0ecc262d029098b405c262c359098b1254262c383098b0e141c344a587a210fa1f5c47707d70e1c1f5c17907d71254278428787d60a1e0f382878bbe0a1e878828685c33e94170cfa305c3085c17043e9870e12521e0c0d1032d086e7d2821b84363e8a1bdcebf06f71dac760434787920c7e0bc847685c3084c689416582da05966ac816485030d2c1f4420b8736082e7cb820b88da082e1c5820b888e082e80f820b876a082e0ea820b8556082e0f5820b9ef6082e7c9820b9f66082e1c4820b88b2082e80d820b8762082e0fa820b87a6))) (q (q (ReplayFast.packedGroup 6 0x732038c10700e34144038c01b00e33e24038ccff00e312ac038c47100e30aac038c1eb00e30664038cf9700e311b4038c38b00e3111c038d01f00e30f3c038c3bf00e3409c038c3b500e30f34038c3d300e310cc038c3fb00e30344038c19700e333e4038ccfd00e30d64038cf7b00e33e4c038cfb300e30e24038c45900e3406c038c4c500e30f2c038c3d100e310fc038d0db00e343cc038c3df00e30e0c038c38500e30e1c038c49500e3405c038c3ab00e30f24038c17900e311dc038d0d700e343bc038d10d00e30f74038c40d00e30fdc038d19d00e30b14038c4bb00e3298c038ca6d00e307e4038c07102430fc4090c25502430df4090cfa502433e8c090c4a902431244090c8890243089c090c9c501c900c608080319f7600c613580319f1200c6255803188e200c6155803183d600c667c803186b200c67bd80319f2600c60688031832e00c61c18031870a00c61c38031892a00c680b8031875600c61e4803182f200c623b803199f600c61398031820e00c628a8031849200c61f38031a43200c655d8031998e00c66138031834e00c65a1803198ce00c63c680318fce00c63fb803194c600c6123803196ea00c60618031895a089a017c84b005f33ec017c16d005f0b64017c095005f0984017c897005f0ea4017c357005f03fc017ca63081d004e009802f931233ea009c73b00273404009c033002709fc009c03100271d24009c0b30027052c009c66b00271d3c009c195002733fc009c0610027341c009c4e700273444009c1df00274864009d0890027403c009c01b00274144009c29f0027409c009c3bb00270efc009d0e300271d0c009cf0f00271104009c44f00270814009c18500273b64009c1d500270aac009c1eb00270664009cef300270344009c1970027066c009cf99002711b4009c20700273e24009cf9300273ecc009c1d10027111c009d01f00270ed4009c3cd00270f4c009c43300270fec009c4510027444c009c52500271164009d01b00270ec4009c3cb00270f44009c43f0027436c009d0f300270f7c009ccf9002733f4009c35900270e0c009c3850027041c009d19d0027080c009d1f1002736fc009ccfb00273eec009c9a100270e1c009d22b00271254009d01700270eac009c3c9002705e4009c4770027435c009d0ef00274434009c3dd00271034009c3f700270fd4009c02f00270f9c009c579002711fc009c2c500270d24009c793002707e4009c1b7002701c4009c491002500c60188121931233ea018c0b300633404018c66b00630bcc018c73b00631d3c018c749006300cc018c74300630184018ccff00630cfc018c29f00630ab4018c2a9006333e4018cd1100630484018d2190063080c018c3f500634224018cf89006333f4018c35900633c3c018c4410063113c018c20500633b64018c1d500630aac018c1eb00633dec018cf93006312ac018c0d10063065c018c38300630e14018d0510063409c018d00f00631144018d1130063041c018d1f1006333ec018cfbb00632684018c031050f0e1c143d22b050f1254143c3e7050f405c143c249050f0eac1a3424d887e09360bc824da1aa093623b824da1de0936868824da21a0932108d21904230e6c108cf97042311b4108c38b0423111c108d01f0423006c108c3b5042307dc108c3bf0423438c108cf0f04231104108c44f04230814108c1d504230aac108c1eb04233dec108cf9304233ecc108c38904231164108d01b04230ec4108c1f504230f4c108c43304230fec108cd0704231144108d113042309fc108c10704234674108c0cf042333fc108d051042312ac108c5a104230f2c108c0d1042305c4108c40704230d9c108c3d10423065c108c14104234364108c43f04230e0c108c491042343cc108d0d504230e14108c3fd0423442c108d0ef04230e1c108c3dd0423441c108c49504231034108c3db0423405c108c41304230eac108c25f0423128c108c3c90423468c108c179042311dc108d0d1042343ac108d10304230f64108c47504230fbc108d1a104230f94108c211050f0f9c143c6172455084690c8211885608461f38211808e084691582118676084623f82108043436c010d0f30043435c010d0ef00434434010c3df00430abc010c253004343ec010d0eb00430084143c12921a1069e55d85ec805f0654017c27f005f0404017c4fd005f438c017d219005f4224017c441005f113c017c205005f0614017ced9005f0754017c2ab005f07ac017c199005f052c017cef3005f0344017c197005f066c017cf99005f11b4017c451005f444c017c107005f4674017c2f3005f47c4017c619005f181c017d22b005f33ec017cfbb005f0f9c017c38b005f111c017c38d005f069c017c2a9005f0a7c017c327005f3e24017d00f005f33f4017d027005f3e4c017d01f005f0d64017c2f1005f0ed4017cfb3005f0e0c017c1f7005f0e24017c385005f0efc017c459005f0e1c017d01b005f1254017c4c5005f405c017c1f5005f0eac017c3d3005f07cc017c46b005f10cc017c3d1005f05e4017c3fb005f10fc017c477005f436c017d0d7005f43cc017d0ef005f0f7c017d10d005f0f74017c31d005f1034017c019005f00bc143c59d050f26f4143c175050f0394143c28706cb079c1b2c1ed06cb124419cd1090673440c19cc3db0673) (ReplayFast.packedGroup 6 0x1e61da8079892a01e61d88079879a01e680b8079879601e61e98079875601e61e88079886601e61e48079887e01e686c807982f201e686a8079a1e601e623b8079a1de01e68858079a1a201e61578079a20e01e61ee8079a1d601e61ed8079881a01e68818079882601e61ec807984be01e623a8079a34601e61f78079a34201e61f28079934201e6915807987ce0fd2025c04b21f501c64c48cfa805f33ec017c989005f1cec017c74f005f00cc017c02f00e30654038cd1100e3022c038d21900e302cc038cd0100e30184038cd0700e3139c038c2a900e333e4038c29f00e333f4038c35900e30d74038d08900e3438c038d02700e3403c038cf8900e30614038ced900e3062c038c17d00e3004c038c10700e34674038c66b00e3080c038c2f300e347c4038c74300e33c3c038c74900e333fc038d05100e301e4038c4ab00e30fd4038c5e300e32684038d22b00e30f9c038c07101bb161c06ec4b501bb180c06ec57901bb0adc06ec3b901bb444c06ecfbb01bb073406ec01901bb125c008407183aa01c6155807183d601c67bd80719f2601c667f8071895601c60688071832e01c61c18071870a01c682880718c3601c62ee807081172aec2f64079816601e668080798cd601e6101807987ea01e615480799f1201e667c8079853e01e667e807986b201e63a180799e1e01e60178079830a01e676c807986ba01e60ea8079855601e60f580799ef601e67c9807999fe01e6255807981a201e60cb8079870601e61c28079a0a201e68448079a04e01e6807807980c201e66888079802601e63a780798e7601e60198079820e01e61798079a3e201e63a48079934201e691580798c4201e630f807984f601e62e78079a22601e690c80799f7601e61f38079870e01e61248079892a01e6274847680e3444c038c24900e33eec1f5402f99f600be4c4802f8e9200be679802f819e00be3a1802f802600be680802f85e600be07c802f811600be7dd802f99f600be2b6802fa22600be0b4802f8e9e00be39d802f806600be083802fa33a00be059802f8cd600be101802fa3e200be787802f9b7e00be67f802fa0a200be255802f853e00be095802f88e200be67e802fa04e00be155802f86ba00be688802f87ea00be19f802f833e00be15f802f858600be7d1802f922600be4d0802fa01e00be072802f855200be030802f855a00be844802fa45600be187802f8c4200be248802f99f200be7c4802f9a0e00be871802f9db200be2e7802f86b200be90c802f87ce00be06e802fa3ca00be8f1802f890e00be29a802f80320732009cd010027004c017c333005f3404017c013005f0c94017c0b3005f3404017c013005f33ec017d089005f2624017d051005f403c017c01b005f3eec017c26b005f3e24017c743005f3c3c017ccff005f12ac017c471005f0aac017c1eb005f0664017cf97005f11b4017c38b005f111c017d01f005f0f3c017c3bf005f2684017d22b005f33e4017cdbf005f246c017c273005f08a4017c91f005f1144017d113005f1104017c44f005f0814017c27f005f1d3c017c73b005f00cc017c107005f4674017c66b005f080c017c2f3005f47c4017c749005f33cc017c0cf005f0a7c017c061005f0ab4017ccfd005f409c017d0e3005f3b64017c359005f0ed4017c0d1005f3dec017c3cd005f065c017cf93005f0f4c017c383005f3ecc017c433005f0e14017c389005f0fec017c387005f1164017c495005f406c017d017005f1314017c3ab005f0f2c017c3c9005f0f44017c179005f10fc017c477005f3444017c101005f0fd4017c031005f01c4017c78d005f1f9c017c7f7005f1614017c427005f0474017c0c3005f2124017c361005f0abc017c02f00f3054403cc31300f304dc03cc21100f305c403cc5cf00f3091c03cc14100f3153403cc321000900be424802f907e00be139802f82da00be0178079812a01e6184807984c201e603c812187e204861f38121a43204866638121984e04861238121860e047a03cd1e500f3478c03cc49f00f3100c03cc0ff00f301e421c4071816601c668080718cd601c6101807187ea01c63a480718e8601c67878071a3e201c60198071a33a01c63a780718e7601c60838071888201c62278071840a01c62288071a22601c68078071802601c667d8071934201c64c48071a11201c617980719a2201c68288071853e01c681380719f7601c613580719f1201c667f8071895601c62388071855601c60f5807199f201c667e807186b201c67bd80719f2601c615680719db201c60688071832e01c61c18071870a01c61c38071892a01c680b8071875601c61e4807182f201c623b8071833201c67cb80719f6601c61c4807188b201c680d8071898a01c61e5807187a201c621f8071803601c62368071871601c62238071a03e01c61e78071877e01c60308071a1c601c61da8071879a01c61e98071886601c61fd80719a0e01c691580719b7e01c648d807184e601c6114807184e201c6489807184fe01c66798071834e01c690c8071842201c61f38071812a01c603881218f2604862c28121884e04862578121823a04860618121836e048641f8121909204862488121855e04861f88121a3ca04868f18121893e048629a8121800e048607f8121890e048621c8121803204862af812182b2)) (q (ReplayFast.packedGroup 6 0x5ce157817387e205ce8f2817387e205ce8f18173893e05ce5f08173838a05ce282817383a605ce0ba817383e205ce0bc817388ee05ce86b817383ce05ce8778173a1d60ce20b1c41302c708ac17040b3832e02ca0acc3dd02b308040acc509220d04861098121842e048619581208287179409f4137855607aa094c3c1070504861c28121870e048624a8121a02e04861d5812183e60486235812187a20932072d10d0529037610a8142817f0e1c05fc495017f405c07340b984fe02e62258b4281670e0c059c1cf0721022e1ed841280f3065c1c1401380f2004e6878013819e004e3a180138026022e684808b8e92022e679808b8126022e151808b9a02022e04580b3957602ce48f80b39b7e02ce39d80b3816602e612c80b985ee02e61aa80b988a202e62b680b98cd602e628880b9806202e60ca80b99a0e02e605f80b9848a0b1a059ccc71a21027e2e28cfe8117063c22440799a0201e63a4807999e601e600980799a1201e622880798a2201e6018807980c2341a038d02900e324f4813403384e60cfa018c1631a1100be20e834480273404009c013005f00bc018c77d006300c4019c19f006735e4019cd11006733f4019cd0f006736fc019ccc70067129c019c917048100c6680803185e600c606780318e8600c63a4803199e600c60178031832a00c62b68031a22600c60198031a11200c63be80319d8200c63c880319db200c63c68031802600c66878031816600c63358031840600c68f880319b7e00c619f803184e600c617a803184d600c618b8031884a00c6213803199f600c67dd803199f200c67c48031a1c600c65bf803196ea00c64c48031897200c667f8031a0a200c625580319a2200c61fa80319a1e00c66638031a42e00c63a780318e7600c608380318e8600c678780319b7e00c63a48031923e00c64d080318b5600c69158031828200c61f38031892200c6120803183aa00c6155803183d600c60cc80319f2e00c62368031871600c62238031871a00c67d88031871200c622c8031a04200c61e78031877e00c60688031832e00c60cd80319f2600c67d68031870e00c624a8031a03a00c61db8031879a00c61e98031886600c61fd8031a33a00c68148031876200c68078031879600c680b803187a200c61d58031887e00c61e48031a1b600c60bc8031a1e600c623b8031a1ae00c68778031a21a00c61ee8031881a00c61be8031a20e00c61f8803187b600c68f28031a3c600c624f8031882600c65f08031813e00c612f80318a0a00c61f68031a34600c60bb803180d600c60a4803187ca00c60f68031845600c68d0803188ea0fba017c73b005f1d3c017c033005f004c017cd0f005f022c68840138e9e004e39d80138066004e0838013a33a004e05980139a02004e33580138406004e1798013a3e2004e3a180139e1e004e3a4801399e6004e0678013802600be017803184d600c6138803184ae00c667d80319f7600c667c80319f1200c60188071866601c614f807180c201c61568071a01e01c62b680718a8e01c60b48071a11201c667e8071a04e01c603880799a0e01e687180799db201e68898079809a01e6169807986ba01e61ac807999fe01e613e807983ae01e61cd8079895601e625f8079859a01e60958079825201e60f580799f2e01e6068807987ea01e60b880799f4601e67bd807988da01e67d88079832e01e60a08079841601e67c98079871601e61c48079870601e624880799f5a01e6223807988b201e61c78079870e01e680f8079a03601e60e48079892a01e61da8079876201e680c8079856a01e61c88079879a01e61e58079879201e60ee807987a601e61e8807982f201e61c98079886601e621f807988ee01e61d68079a1b201e686a8079a1a201e60fd8079a1e601e68778079a1d601e68858079a20e01e62d88079845601e61ee8079882601e623a8079881a01e612f807987de01e60e08079a34601e68d08079a33e01e61f2807982e601e60c18079875e01e64d0922a80633444018c0b3006336fc018c02f00633404018c2f5006333ec018c013006300cc018c66b0063080c018c2f3006347c4018c74300633c3c018c749006333cc018c74f00631cec018c0cf006301e4018c19500631e44018c77d006315b4018ced900633b04018d0890063444c018c91f00632684018c9890063403c018d22b0063187c018c621006333fc018d05100631624018c4bf006305c4018c0b900630a7c018c061006333f4018d027006300c41fa40799a0201e61798079816601e63358079802601e6017807999f601e6688807984d601e67c4807999f201e67dd807984ae01e613880798e9e01e639d8079806601e60838079a33a01e61018079a3e201e63a180799e1e01e63a4807999e601e60678079811601e690c8079866601e614f807980c201e61568079a01e01e62b680798a8e01e60b48079a11201e667e8079a04e01e66838079a1c601e676c8079803601e6889807980e201e61ae807986b201e613e807999fe01e6828807983ae01e61cd8079895601e61d08079897e01e61dd807983d601e67cb807981a201e6094807982e201e61df80799ef601e62368079832e01e61fc8079828201e67c98079871601e61c18079892201e67d980798a4a01e62238079870a01e622c8079a03e01e61c38079a036) (ReplayFast.packedGroup 6 0x94e00f8253871a094e1dd8253877e094e80f8253876a094e1e68253854a094e1fd825388e2094e09b825387a6094e7d8825383d6094e80d82538762094e1e58253894a094e86d8253a1e6094e0ce82539ef6094e88982539a12094e76c825399ea094e86a8253a1de094e8868253857e094e12983f5868e0fd687583f5a3460fd686883f584be0fd618f83f581160fd61e483f5a20e0fd61d583f589220fd680b83f584920fd61f483f581a20fae7d683eb80f23e5213ec0d304f90cd619a8cf287c7298c59e425999ea096655b855682cb0c4c0b2c16902cb349c0b24229875608a615a8229a05208a60e4822986b208a207bccfd01ef03dc3ba40d581aa0962059c01f0167407c059c3b501670f34059c34901673ec4059c1eb0167406c059c3b101670f2c059c17f0167006c059c3bb0167002c059c4a50167436c059c3d50167065c059cf9301673eb4059c3e90167405c059c3ab01670f24059c31f0167435c059c2af016743d4059c4f10167156c059c1dd0167119c059416582ce05960b283e3887a032215eccf3057b20c415ec70905790f860018100847308e467e437186e233fa1efcaed1a2105d600b817487b71df41ed43dd83820f9a1edc78508150a5e41a850084070fd4101c203052f19b414b43d99f6207421e9cf7b03310f465d983d1978208d206ecfa501bb3e8c06ec59501b900c668480318a2200c21d3c5db074f2ef4684404d8bca013602683a799fe0e9e1d3816687830c0c19f43bd8aea0c0a1d6c27f075b2b8430d43a9877a0ea62a78144874f02541c540e19d7e038676080e181c2136a1c5c38b19f50e962468d06873709fc1cdc45106510e2e6ec846083db04ec19b41e783ce07b21c4c6c907131b5c1c4ccf3071300c4683406f8d9201be1ca806f87da01be037807780ee0ca21c3c86918190e0e687838392ee17aa110ccf9044308d4110437f938a0dfe4e1839483fb343c0fecb750a55079626681e583ca07f21b7cd0906df444c1b7c36106dd0dee787812085cb10841724379a33a0952025ccf30097012c1bcc7390bd90dbe045836fa2060a3612f828d899a0a361d2828d87ee0a321b6c3e107c50d1e1fb83e283fb07f423a41d188da074200fc01f068d0d962368346833306647cc434983323e5a0cdc39b1f2d065e0cb819a8403080420641ff83fe104a0bfc17f086505ee0bd843e83a3074422343478716111a0f5c38908b107860f081ea85cf314c1734339891633e20dbc1b71a1d0cc6491859e823b22e408e430f861e33d2113c2271a1d085e10b8cf484171c0c10542ab8536340208cc195023108ae1158cf482cb059467b424385ae090a103c755097906ee16b81ba82f30b5c2ec40efa0a203be67f80ef895603be23880ef855603be0f580ef9ef603be7c980ef9f5a03be1c380ef892a03be80b80ef875603be1e480ef82f203be23b80ef873603be7cb80ef88da03be7d880ef83a203be22380efa03e03be1da80ef879a03be1e980ef886603be1c480ef88b203be80d80ef876203be1e580ef87a203be21f80efa1b603be87980ef803603be1dd80ef877e03be1fd80ee82e7341c0b9d0e302e70d9c1bc415986ce04fa03ad01700eb3e4c103405fa1b6017e879805fa1ae017e877805fa21a017e0ac805f881a05ca025cabb00bd00861b780218096008202fccf300bf1e8c02fc1a100bf08fc02fc05f00eb2bfc03acafb00eb122403a430d92b20c32187cabb0b450c3667a830d84560c3620d830d955e0b52126c24d04090be687982f98a46438a17ac0f109e50bc608082e081e333d4078c40901e10b8668882e1984e0b862e9845a85b3065416cc1850b450ace5c282b395760aca163cc2309b1070624f81c1828a07060e083f0857f0f7420642a587a610ca150d0d705434344150d0d9054343d4150d0ef03af43ac2754121a0a2048667f812183ae04860f58121833204867cb812188da04861c58121888e04861c68121877604861df8121a1c604867bd81219f2604867d981218712048622c8121a04204861da8121879a04861e98121886604861fd8121a03604861d88121879604861e88121887e048686d8121a1e604860ce81218956048606881219a0e048626e8121a33a04860cb812184aa04861c181219f4a04860908fa285231c24148c9ff081d08ae1b4822b9b8a0be2051ccf3014733ec051c1a101471c2405141f98b6207e611581f8850f3eec143ccfb050f12dc143c46b050f12ac094427ba31609ee8c6827b960609ee57e8d14849b05ac124cebf04933b04124c37b04931d840a04247832a091e0c28414815733e4055cb8505d102a657f80a995f602a668a80a9815202aa122c8730b45028e0518460845301e41c740238542008e01182a4844f25dc2df42178fce085e3b18414808b254c02242138cd63402108c479184106761ef819d833a0846284910a84170254105c70904170c3468441638b62058e0358162840f3eb41f441fb83ce07ee0f681fba1e207ee88481fba20607ee2d881fb87b207e620981f988ea0dfa078c0f1024d03be12a80ef855e03be24880ee817f3eec05fccfb017f0e1405f41df95b2077e56f8140839f343c0e7caa90aa9071623881c5855607160f581c59ef607160cd81c59ee207160cb81c585220cc20e0c55b055d06de0a281b78466123a0d3c47f1685))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c605882bb91fa0aee3af82bb84560aee22182bb90c60aee43482bb907e0aee42582bb89420aee60682bb995e0aee6538238816b29ac05acccb016b33d405ac013016b33f405ac2c1016b2cf405acb39016b02d415dc8fd05771d7c15dc2e505772aec15dc2db0577084415dc443057710ac15dc863057721a415dc83f0577212c15dc3010577128415dc377057732bc60640779a1201de5358077999601de67a8077802601de67e80778fda01de57180778a2601de1608077861a01de05a807791fa01de3af807785b601de22180778d8601de3698077908601de41f8077909601de1ab8077898601de23e8077894201de03b8434834b088c0d2c061034b341c0d2c3c3034b10640d2cd09034b29ac0d2c4e7034b0aa40d2ccf9034b0ab40d2ccf5034b199c0d2c1a505771b2415dc063057733cc15dc2d105770e0415dc34b05770d3c15dccfb05772ef415dc16505772b8c210416585c6059667b8165889605960c781658bce05960208164834b01840d2cd07034b0f0c0d2c419034b199c0d2cd11034b0aa40d2ccf9034b0ab40d2c29f034b33f40d2c275034b069415dc4f50577208467d41a594d6069666581a5907e069642581a58942069612881a5834a0aee42e82bb90c23032128ccf504a3004c128c22b04a324ec128c93704a324ac128c92104a3094415dccf70577267c67d425185c6094622582518bce09462ba825196020942121ccf50487004c121c22b048724ac121c92104870844121c93b048724dc121c2e30487332c121c2bb0487090c23cc3d508f301fc128447799ee11de171847782e211de552847782de032223aca6b08eb1e0c23ac76708eb1d7c236c1df058109f64108cfa82ef05dc13ec06b04f9105e20b842688d707ac7dd44679a02119e0098467853a33d2232c4ef1a1d118e0ca846384fe118e23f84638926118e55d82c484fb079c13e445f9f26117e7ca845f9f16117e1ac807884b333d412cc01304b325a412c441393f6104a22ac99f19ed104e60b840a87ab25a41eac01307ab24ac1eac83f07ab24ec1eac93707ab24841eacc1708b907a619681e997da07a60ff81e9927607a649b8454816742240594105803e04162388105826e04160688105832e04160cc81059f6204160f58105a042041608281e99f2a07a67d681e987d207a680e81e9876e07a61e681e9854a07a61c681e9879e07a61df81e9871e07a60e481e9a03207a61d981e9879607a625281e9a1b607a61ea81e985f207a603a81e9882607a608281e9871e07a60e481e9872207a60f4845f86b240a21b8c90106e11176184848488b333e422cc39508b3345422cc42708b301b43d14449884a11262138449821e16a2218ccc71a210fd66638d1085db143c17041b5982206d213ed10903c9088e67f8223931233ea108c2d7124105be0c2816f99ea05be009816f92a205be0c7816f832a05be123816f843a05be1fa8b3881b7178406dcb3901b7036c59d416d812a05b60b7816d82da084622882228387113c13e41bf81d206fe67a81bf9a1206fe11581bf8ebe06fe3b181bf8ece06fe0ef81bf862206fe17681bf886206fe05d81bf837e070e10881c2888f07740f3443f854e3402219cabb0b4903b6076843381f6076a20ed0d708650f8e0ca83e38bde106a1cbc2f5024d0bae22882ea844b2b9411242e787c633da13cc3971a1d06f667e81bd99fe06f613c81bc837f33cc0dfcd07037f0d3c0df404d85ce3402024c049009902a60548d1085eb0bd467a43e388ba107219cc26b067103260648cf687a70f8c6874187830e33da03fcb1300fd0e5e663843e86e70e5c68742d98bde0b62163c2c71a1d01160228d0e857b004c15e429797820a5a09cc2d702710cf6153833d855a0cf20f7c34903df07bc1e9420b84160dca0e3c013038d10f64c48cfe851b0754146c137051b0784146c28d1e1d004e3a18013802633da21dc9a119f5071e4a881c6882f24ac11543eb87620fae1d983eba0520fae80b83eb86b20fae1f583e885830b0416240c98b42032606980c98192105e18984178882059a160caaf05810f8e1aa83e389c60f8e18283e3956a0f8e4ad84d4861b2bec1f142299a1e08a6613843c80eb065c03ac07504510a3621d80d0828f33d40a3c2db028f051c146caa505190b6e1868cf483ff33e40ffc41703ff36dc21641e587ae07960ff81e583ca0b6a185c50b061510fe609843f955a011221ecd0f087b256c28c443b9dea10ee2688ef283af43640ebd0d103af43cc0eb4433a1e210ce87784338bbe4342112c27f044b0894219cd7f0c491086386840e88270774209c1f10a1906061f281818302104e8f88413893215f2146c7370b35086620982188403441c100c08b04030804146c295051b440c146c45f0519076e23381db8a0a076e67e81db83b633e210cc21909f10316062813e8827224c2a042f9a1b60be2060c8d308c502f605e80c181821052208ccf908233044208c23307fd10161f38202830f061c202c411080b1014209441d830e1076095841d88ca107606381688827031c25f440d810a10ea031c6c900c7018c6794403853633e21fec2d70be10f861f0813e856b112c15a43f79036071a1fac76703bd0ad613f82b588a20ad61758b3c82533b64094ccf502530eac094c2b5025340a4094c1c902530d74094c129071d) (ReplayFast.packedGroup 6 0x2484058c83f01630a24058cc55016303f4058d19d016348641ee408999fa022667a808999f602264c48089a0a202268138089a01e022667c808986b202267c480898336022676c808986ba02260ea808981a202260f080899ef602267c980899f6602262358089a03602261d8808980f202261c2808989ee022680b8089875602260f98089894a022620e8089818602267dd808983a202268108089803602261da808983ee02261df808983ea0226152808987f602260098089845602263b380899a1202263af808983be02263b280898ec602268898089a3e2022627380898a6e02262c080898af2022623f8089877202261e28089811202c60ca80b19b8a02c63fb80b1867e02c61b080b185fe02c617e80b186fa02c608e80b1a33a02c681380b199fa02c667c80b186b202c67c480b1833602c60ea80b181a202c60f080b19ef602c67c980b19f6602c60e880b188d602c681080b1876a02c680780b1a03602c61d880b183ea02c615280b180f202c61c280b189ee02c680b80b1875602c60f980b1894a02c617c80b1a21a02c667d80b1818602c67dd80b1803602c60fb80b1877e02c61fd80b1833a02c668480b1a3e202c626e80b1816202d65a180b595f602d608080b59a2a02d620980b582aa02d637d80b5865602d619480b5881e02d605f80b5864202d618880b5817602d61f380b5884602d61fb80b584664862058d11301633424058c4dd016333f4058c3590163409c058ccc701634864058c3e701630734058c3f101630044058c29101bd02268ce808985f2022620e8089a21a022615f808999fa022667a80898026022611580898ece02263af808983be022626e8089a04e0226187808985b6022690c808989220226576808987ce0226883808986fa022659e8089811602261f8808984be02268f2808981be02268d180898a5a0226003808987ca022606e8089a34202261c7808987de02260e48089899a02261c88089888e440a03bc99f19f501be22a8cfa808f00bc023c061008f341c023c2ad008f33d4023c013008f0aa4023ccf9008f0a7c023ccfd008f09d4023c667008f1444023c27d008f0adc023c273008f0cbc023ccfb008f011c037c41700df0844037c39f00df267c037c5dd19ed011e683804789ce011e67a8047868a011e21d80478b96011e2ee8047933e33da017c061005f341c017c4e7005f3444017c2ad005f33d4017c013005f0aa4017ccf9005f0a7c017ccfd005f09d4017c667005f10ec017cccb005f011c017c511005f09f4017c06f005f33dc017c7ed005f262c017ccff005f0b8c017c077005f0d14017c02f01130b94044c5cb01130874044c22f01131054044c2250113188c044c2c101131784044cc050113302c044c3d503fd01de67c807784fa01de67a8077802601de4c5807799fe01de17180778fda01de2888077999601de115807789ea01de0a380778ebe01de4958077848601de56d807795da01de1088077858201de2a68077981607a2037c2a900df33e4037c27d00df1444037c66700df10ec037c06100df341c037c4e700df0ab4037ccf500df004c037c29f00df33f4037c27500df0bcc037c54500df1144037c5d100df0b5c037c21100df0d14037c41700df17f411540479a22011e66580478cce011e21d804780c2011e683804789ce011e156804799ea011e00980478552011e67c8047853e011e67e804784ea011e684804794d6011e0d280478446011e03b804799ee011e234804780de011e13f804795b2011e56f804785aa011e1158047811e011e364804780c6011e67980478386011e044804783be011e001804791fa011e10880479242011e221804783c6011e147804790c6011e43480478ace011e09f8047880e011e1c08047808e02c628a80b1981a02c60c6842a811333dc044c2e3011305c4044caa5011311dc044c313011305bc044406f99f201be03b806f99ee01be234806f99ea01be684806f844601be255806f9e1e01be535806fa45601be665806f802601be7c4806fa1c601be76c806f99fa01be05a806f9b8a01be3f3806f8fee01be5a1806f816201be080806f8b8601be209806fa43201be060806f80de0626115818989ea06260c481918eca06464218191846a06460df892080df2bec037cd0900df4674037ca6b00df332c037c4dd00df33f4037c47500df023c03740c197fa030660080c1975a0ffa047ccfd011f20fc047406f80de030646f8cfa80df444c037d02700df33f4037c35900df066c037c35d00df0754037c13700df3dec037c0d100df117c037cfb300df0744037c46b00df4084037c3b500df403c037d01b00df0ec4037c1f500df0a94037c07900df0e14037c4f700df405c037c3ab00df07cc037c4a500df0be4037c2cf00df0aec037c44300df23e4037d05100df0f24037c31f00df1074037d10d00df0afc037d0d700df006c037c1f700df0efc037c3fb00df3424037cc0d00df2dcc037c50700df09bc037c55b00df0644037c06f01830dfc256406f99fa01be1ac806f86ba01be068806f80f201be1c7806f9a1201be2ad806fa22601be24c806fa04e01be101806f87ce01be237806f83f601be0ee806f872201be0e4806f839601be7de806f80de030644380c08577218c1c340b195da02c657a80b194d602c666580b199ea02c600980b199fa)) (q (ReplayFast.packedGroup 6 0x13e7bd804f9f26013e7d9804f83a2013e235804fa042013e1da804fa036013e1d8804f83ea013e152804fa0a2013e1e5804f894a013e17c804f80f2013e1c2804f89ee013e80b804f8756013e1e4804f863e013e20e804fa21a013e871804f8036013e0fb804f877e013e1fd804f833a013e18e804f809e042e00c810b81ba042e12a817681ff018407fc2a901ff33e407fc2ad01ff33d407fc06f01ff1b2407fccf301ff0a7c07fc0bb01ff088c07fcd0701ff070c07fc0c101ff03f407fc04701ff444c07fd02701ff33f407fc35901ff3e2407fc19b01ff3b6407fc35d01ff075407fc4ab01ff034407fc1e101ff3dec07fcf9301ff3ecc07fc1d101ff11ac07fd02101ff0ed407fd00f01ff406c07fc3b101ff07d407fc2a501ff33ec07fc98901ff414407fc3cb01ff129407fc2f901ff3c3c07fc07901ff0e1407fc4f701ff405c07fc3ab01ff0f2407fc31f01ff107407fd10d01ff0afc07fcfbb01ff10ec07fd22b01ff342407fc02f01ff47c407fcd1101ff137407fcabb01ff2abc07fcaa501ff486407fc0ff02170504085c4910217042c086c3e70405042e8ce810b8336042e0ea810b81a2042e0f0810b9ef6042e7c9810b9f66042e0e8810b88d6042e810810b876a042e80d810b8762042e0fa810b854a042e1e5810b894a042e17c810b80f2042e1c2810b89ee042e80b810b8756042e1e4810b863e042e20e810ba21a042e15f810ba20e042e045810b84be042e8d1810ba1c6042e00d810b83ee042e1df810b87f6042e157810b8a16042e0ce810b863a042e1f2810b809e042e00c810ba342042e06e810b87de042e0a4810b80d6042e266810ba1d60f5a07fd21901ff467407fc29f01ff409c07fccfd01ff0aa407fccf901ff0d6407fcf8901ff066c07fc2ad01ff3b6407fccf501ff0d7407fc1d501ff088c07fc4ab01ff034407fc1e101ff3dec07fcf9301ff3ecc07fc1d101ff11ac07fd02101ff0ed407fd00f01ff406c07fc3b101ff07d407fc2a501ff11a407fc98901ff414407fc3cb01ff129407fc2f901ff01e407fc38501ff13dc07fd01701ff0eac07fc3c901ff0c7c07fc41d01ff443407fd0d701ff018407fd0e301ff006c07fc1f701ff0efc07fc3fb01ff067407fcd0701ff33cc07fc1c301ff48ac07fcd1101ff004c07fc27501ff199c07fc00301ff23f407fc21101ff0a3c07fc13f01ff0d9c07fc17301ff080c07fc3e701ff438c07fd0d101ff43ac07fd10901ff142c07fd19d01ff079407fc31d01ff0e4c07fc04f01ff006407fc1dd01ff03740e940fd9a0e03f627380fd8cce03f620c80fd8786037e0b2833a81930bcc064c2d501930504064c247019305c406440c1933e33ea05dccf70177267c67d406f887601be154806f99f201be03780bb904233ea044c41d0113127c044c1c101130fc4044c10d011343240eb406f840601be67d806f808e01be156806f99ea01be009806f853e01be67e806f855201be13a806f811201be28a806f80de02ee05d80c1884a030620b80c181fa248205dccf5017733e405dcd09017702c405dc0c30177004c05dc22b01771d9c05dc75f0177077c05dc76501771d8c05dc0bb0183030406fc0fd01bf22bc06fc43901bf157c06fc2db01bf0f6c16a40c18026030605d80c1818603063b280c18ec6030668480c1885e030660b80c185aa030645783f2817733e405dc10b017703fc05dc331085101de6138077998e01de608807796fe319a037c08900df142c037c04700df3424037c27500df0a7c037ccfd00df0aa4037ccfb00df030c037c2ad00df33d4037c01300df08ac037c76300df1d94037ccf900df02c4037c36100df2624037d05100df444c037d02700df0d64037cf8900df066c037ced900df0d74037c1d500df48ac037c06f00ef088c03bc4ab00ef034403bc1e100ef3dec03bcf9300ef3ecc03bc1d100ef11ac03bd02100ef0ed403bd00f00ef406c03bc3b100ef07d403bc2a500ef01dc05dcf0f017701e405dc385017713dc05dd01701770eac05dc1f30177129405dc2f901770a1c05dc31f0177107405dd10d01770afc05dd0d701773eec05dc0610177438c05dc01b017707dc05dc3bf01770fec05dc19d01770bcc05dc02f017747c405dcd110177137405dcd070177199c05dc5290177086c05dc38f0177072405dc3910177077405dc1e70177442405dc36f01770fc405dc3e701770ebc05dd2190177060c05dc5d70177173c05dccc701770c3c05dc1fb0177467405dc3c30177112c05dc25101772c6c05dc6210177109c05dc309017709cc05ac303016d02c653680b18e0202c63fb80b191ba055a044c2a901133e24044c29f0113409c044d00f011333f4044ccf901130d64044c2ad01133b64044ccf501130d74044c1d5011348ac044c06f0113088c044c4ab01130344044c1e101133dec044cf93011301dc044cf0f011301e4044c385011313dc044d01701130eac044c28701130c7c044c19b01133ecc044c46b0113406c044c3b1011307cc044c4a501130184044d0e301130744044d0210113006c044c3b5011307dc044c3bf011307d4044c2a501130fec044c2f30113011c044d11301133424044c02f011347c4044cd1101131374044c0130113341c044c2750113199c044c089016309cc058c5530163105c058c4270163043c058c2110163) (ReplayFast.packedGroup 6 0x1e8848007852a001e0548007871e001e0e480078722001e0ee80078032001e0038077861601de2c38077869a01de2f28077875a01de101807780ee03fe90c80ff87ce03fe0f280ff81ce03fe07f806a80ef33d403bccf900ef341c03bc06300ef1b4c03bc6c300ef139c03bc4dd00ef004c03bccfd00ef09d403bc5d700ef331c03bcabb00ef0b4403bc21700ef152403bc78300ef023c03bc49f00ef0fc403bc3af00ef060c03bc1fb00ef156c03bc36100ef08cc1584019853e006667e8019855a006667a80198552006667c80198176006667d8019931200668288019a01e006681380199f7600661ac801986ba006676c801984460066255801981a2006606080199e1e006603c80199f1200660548019871e00660e48019872200660ee801980c200668718019833600660ea801983c200667bd80199f2600667d9801983a200662358019a042006600d8019876a00660fb8019877e006680d8019876200660fa8019854a00661fd801987960066252801985f200660ce8019870a006627b8019a02e00661d580198792006618f8019883a0066886801980de0066364801999e6006668380198386006607e80199a220066333801988760066179801981ba006614a8019a21200668ce8019808e00668898019857e00669158019805e00668f8801989ba006613a8019803201de90c80778b9e01de03b810b851e042e294810b8406042e1f8810b875e042e0c1810b83f2042e035810b872603fe00b815880330a7c00cccfd00330ab400cccf500330aa400cccf9003302ec00cccfb0033262400cd0510033403c00cd02700333eec00cc35900330d7400cced90033088c00cc4ab0033034400cc0c100333c3c00cc07900333e2400cc0a90033018400cc06f00331b2400cccf30033341c00cc1c3003303f400cd19d0033344400cc4dd0033011c00cd1130033066c00cc1d50033078400ccf7b00333e4c00ccfb30033074400cc46b0033408400cc3b50033406c00cc3b1003307d400cc2a500330f2c00cc4a500330be400cc385003313dc00cd01700330eac00cc3c900330c7c00cc41d0033443400cc2bf0033199c00cd0e3003310ec00cc2f30033037400cd1090033006c00cc1f700330efc00cc3fb0033067400cc295003348ac00cc02f003347c400cc01901ff0fc407fc3e70405006624380198406006600c80ff82c60f9a054c0610153438c054c29f015333f4054c2a9015333e4054c35901533e24054c19b01530ab4054ced9015333d4054c35d01530754054c0bb0153088c054c4ab01530344054c1e101533dec054cf9301533ecc054c1d1015311ac054d0210153403c054c01b0153409c054c3b5015307dc054c3bf0153406c054c3b1015307d4054c2a501530fec054ccfb01532624054d05101530f2c054c4a501530be4054c19d01530304054cf0f015301e4054c385015313dc054d01701530eac054c3c901530c7c054c41d01534434054c06f01531b24054ccf30153341c054c1c3015303f4054cd110153199c054c43b01530bcc054cfbb01530374054c2950153013c054d22b0153018c054c6d301531b0c054c04701533424054c02f015347c4054c27501533e94054cfa30153225c054c88f01530854054c0a901ff086c07fc48701ff0fc407fc07701ff486407fc3e7040501de55d807681533e94054d22b0153341c054c4e70153001c054c30b0153161c054c34d0153127c054c26f01530c24054c3ad01530fc4054cc310153080c054c3e701534864054c5d70153331c054cabb01530b44054c0a9034d03760ea80dd81a203760f080dd9ef603767c980dd80f203761c280dd89ee037680b80dd875603761e480dd863e03760f380dda1d603760ee80dda1a203761c880dd86d603761b380dd839203761c780dd82a6037606e80ff802e03fe0a1830a809f0184027c2a9009f33e4027c2ad009f33d4027c06f009f1b24027ccf3009f0a7c027c0bb009f088c027cd07009f070c027c0c1009f03f4027d19d009f011c027d113009f409c027ccfd009f0d64027cf89009f066c027ced9009f0d74027c1d5009f12ac027c0d1009f0784027cf7b009f3e4c027cfb3009f0744027c46b009f4084027c3b5009f403c027d01b009f0ec4027c1f5009f0a94027ccfb009f2624027d051009f0f2c027c4a5009f0be4027cf0f009f01e4027c385009f13dc027d017009f0eac027c3c9009f0c7c027c41d009f4434027c2bf009f3eec027d0e3009f10ec027d22b009f00bc027d1f1009f3444027c4dd009f09d4027c50b009f03fc027c04f0217042c086d219021b01dc086c529021b086c086c38f021b0724086c391021b0774086c1e7021b409c086cf89021b33f4086c35d021b33e4086c359021b1b24086c223021b12ac086d051021b0434087c19b021f0754087c0d1021f0784087cf7b021f3e4c087cfb3021f0744087c46b021f4084087c3b5021f406c087c3b1021f07d4087c2a5021f0f2c087c4a5021f0be4087c079021f0e14087c4f7021f405c087c3ab021f0f24087c31f021f1074087d10d021f0afc087d109021f07e4087c183021f0ebc101410d81a2043603c810d871e04360e4810d872204360ee810d87260436035810d86d6043600c860482170f9c101404f8a16013e8ce804f8336013e0ea804f8956013e068804f83c2))) (q (q (ReplayFast.packedGroup 6 0x4224006c61f001b02bc006ccff001b080c006cd11001b12ac006c471001b1794006c5e3001b4144006c61b001b403c006c01b001b099c006c96b001b48ac006c02d001b0bec006c29d001b119c006c2ab001b0cfc006ccf5001b3b64006c211001b3e24006c5cf001b01ec006c273001b09c4006c257001b2aec006c371001b485c006cd07001b438c006ccfb001b3eec006c227001b093c006c319001b0f9c006c99f001b2dfc006cb75001b3c3c006c4b9001b0714006c137001b007c006c199001b3e4c006d01f001b3ec4006c46b001b3eb4006c3cf001b406c006c3e9001b0efc006c3b7001b405c006c3cd001b0ecc006c2a5001b0f2c006c3fb001b1294006c2f9001b0674006c061001b40a4006c3ab001b0f24006c31f001b1074006d10d001b331c006c4dd001b08b4006c5ab001b02d4006c133001b04ac006c32b001b4344006d0eb001b0034007c0fb001f03b4007c09d001f0294007c449001f0974007c3ed001f018c007ccf3001f008c007c079001f039c007d19d001f126c007c26d001f0e04007c4b3001f00e40b2400d82560036099800d96fe00368f8800d9a0e0036688800d8466003624f800d87e20036072800d89360036136800d8b06003624e800d806a00365f0800d96020036689800d801a003e2a1800f86b6003e23d800f8086003e020800f801e0e0205ac469016b25ac05ac211016b33d405ac169016b059c05ac03d016b025405acd27016b33cc05ac20f016b1b2405ac7e7016b08ac05ac339016b120c05ac087016b03dc05ac0fb016b1de405ac47303790186688806184ce01864b58061984e092a016c43b005b3404016c469005b4224016c61b005b099c016c0b5005b09cc016c26b005b09c4016c257005b3e24016c325005b173c016c07b005b341c016d0e3005b02bc016d051005b409c016c43b005b186c016d00f005b3eec016ccfd005b0d64016c19b005b0d94016d01f005b0ed4016c3cd005b0a94016c01b005b0eec016c3bf005b0fec016d22b005b187c016ccff005b080c016d217005b0f9c016cd11005b309c016c4ab005b11c4016c309005b099c016c96b005b331c016c3d3005b0904016c279005b08a4016c4e5005b0c14016c1b5005b0114016ccf5005b09bc016c2e5005b3ec4016c1eb005b406c016c3b1005b0f2c016c4a5005b0be4016c19d005b0184016c2cd005b04cc016c12b005b0cac016d0d5005b43bc016c0bb005b3c3c016c137005b3dec016cf93005b3eb4016c3e9005b405c016c3ab005b0f24016c31f005b4344016d0eb005b0304016c161005b20fc016c3f7005b023c016c067005b033c016c0f1005b049c016c02d01b703ac06dc58d01b7134c68940c1a3e2030668880c1998e030624f80c187e2030607280c19626030624d80c1865a030616485828177267c67d406199f6018603080bb933e05a2030c43b00c333ec030c0610177187c05dc0af0177344405dc3090177099c05dc96b0177033c05dc21f01770fdc05dc371017723f405dc23301770b7c05dc1010177226405dc32d0177046c23040b5887602d630f80b5815e02d667f80b59a2202d667e80b5984e02d668080b5861202d630d80b584ce02d64b580b5867e02d62e780b580f602d60cf80b5815602d668380b58ae602d629980b5816a02ee6638304816b2dfc05ac2c9016b331c1a040af931233ea055c19f0157001c055cd0f015725ac055ccc501570bcc055c43b01570bec055ccfd015715cc055cc27015708a4055c1b5015711741a84059800e016668780598bde0166179805980b202ae6b3833e80b333ec02cc2f300b3001c02ccd0f00b317bc02ccb8500b325ac02cccc500b3208402cc42d00b302bc02cc059015702ac05accf5016b0a7405accfd016b08a405ac267016b15a419f4059800e01666878059970a01664b5805985ca0166662805985e6016667980599576016667a8059853a016602c80b599fa02d661380b5845202d641f80b5836a02d613380b5859e02d62b180b583563032057cbb9015f2ebc057c3ff015f2aec057ccfd015f0a7467a40a9977a02a65c280a9998a02a613380a9815202be5358c0c81533314054cca7015308fc054c569016d01de1d38cfa80df33d4037c96f00df0a6c037ccfd00df0874037c21300df088c037c01300df0bcc037c35300df304c037c0db00df15d4037c101016900be665802f805e01be05784ba80c3082c0b6404f85d6013e15a804f9b8a02e2023c2b31a1d00be535846c8033377c1084007a112001e0308007a1c6001e14f800799fa001e154800799f2001e1ac80079f12001e0cd8007855a001e76c800799ea001e1ae800783aa001e05d80078446001e255800781a2001e0f080079ef6001e7c980079f66001e0e8800788d6001e8108007a01e001e00d8007a04e001e1da800783ee001e1df8007a036001e1d8800783ea001e152800787f6001e683800780de001e364800799e6001e0e1800788d2001e17980078876001e9158007808e001e88980079a12001e0178007a3e2001e688800789ba001e333800799f6001e7dd80079312001e82880078796001e252800785f2001e0ce80078182001e787800780f2001e1c2800789ee001e80b80078756001e1e48007863e001e20e8007a1ae001e8868007857e001e07e8007a33a001e027800781ba) (ReplayFast.packedGroup 6 0x462388011826e00461a480119f6200460f58011a04200461e78011877e00460688011832e00467c980119f5a00461f48011a03a00461db8011879a0046152801187f60046082801180ea00461f58011802200961e4802587960096012803b863e00ee252803b86560a8201cc469007317bc01cccc7007325ac01cc5150073001c01bc2c7006f12c4256402f9f7600be67d802f887600be285802fa3e200be0c2802f99ea00be4b5802f802600be1f1802f832a00be0c7802f84b200be2f7802fa11200be76c802f831600be0be802fa45600be122802f90e200be431802f9f1200be7b9802f9a2200be101802f998e00be11f802f95da00be0178037800e00de90b8037835e00de1278037896200de1f38037a05200de60980378a5200de4cf803787e200de1248037a01e0dea017c98919f500ae015802f91be33ea015ccfb00572e14015c007005725ac015c5ef0057336c015c45300570bdc015c19500570614015c2590057341c015c20f005733cc015c32700573444015c0a900610086110802198220dca000c43b00030064000ccfb00031884000c001004309cc010c33f0043088c010c2c30043267c0b34001800e000690b80018876000600c800199f6000623480018c42000600680018a2a00064b58001a45600060178001933e0006787800181f200060b380018092000616980019312000667f8001a112000616180018bf6000616680019a2200061018001867e00067d18001998e00061f380018ad200062b2800184d6000613880018ac2000612b80018a9600068f880019f1200068f1800187e2000600a8001957600062588000802b403c00acfbb002b33ec00accf5002b3b6c00ac29d002b031c00ac0cd002b044c00ac111002b33f400ad027002b038400ac359002b119400ac121002b0e0400ac0410939000680780019f76000600f8001a03e000667d8001933e00067878001895600062388001826e00067c48001869200067d8800183d6000680d8001876e00061e68001854a000600d8001879e00061df800189ba000666380018266000601580018a22000688980019a12000628a800192d6000655d8001822a000618b8001858e000676c80019a0e00068718001865600061fd8001800200561898015840a005601a801581a200562ad8015832e005603a801587d600560a28015879200561e5801582c2005618f8015894a00563028015804200561b18015a33a005613680158676005611d801580c6028a000ccfb0003034c000c03b000300dc000ccf300030b44000c2090003083c000c6c900030054000c7e700031fdc000c42700030684000cd130003000401cc709007301941304035803e00d680f803588e200d609b8035869200d67d8803583d600d680d8035876e00d61e68035854a00d686c8035a1e600d68858035803600d61e78035877e00d61fd8035833a00d6102803581a200d60cb803580ea00d61f58035879200d61e58035863e00d62528035a1a200d620e8035a1d6080200cc019006b331c6884019801a006601a80198072006628880198a0600668f8801999f6006641080199f76006684480199a0200660288019a01e006616b801992d600662e7801980b2006619f80198aca0066135801984e200662b080198a9600660178019a3c600664cf8019803200f607c803d807a01860dd80618b2201862c9806186460186081806181b2018615c806199fe01860b38061825601861898061826a018607c8061805601867c48061a42e018621d8061a45601866888061840601861f3806187e20186030808799fa021e0c9808788ca021e08980878be6021e088808783720b42030ccff00c33c3c030c29d00c30154030c55100c333d4030ced900c3035c030c4fb00c30904030cd0700c340a4030c12100c3100406f40598b9e016600680598072016667d80599a02016616b8059833e01666bc80439a22010e00680438a22010e68480438a2a010e4b5804399fa010e2b98043984e010e0228043860a010e55d80438466010e67a804385c2010e096804386ea010e5868043960e0ca201cc5110073342401cccfb0073208401ccd010073180c01cc05100730b5c01cc515007325ac01cc1950073061401cc5ef0073063c01cccf50073004c01cc30f00730ff401cc0190073105401cc087007300e4021cb7f008721c4021c04300b308fc02cc0bd00b3077c02ccb3900b3173c02cccf500b3004c02cc41500b3021c02cc0bd00b3077c02cccff00b333ec02cc0d500b333f402cc2fb00b30f7c02cc09f00b3050402cc21900b3102c02cca4508c1010e6638d10807325ac01ccd01007317bc01cc0390087331c688403985ae00e62e782f6806b340401ac2d7006b25ac01acb85006b001c01ac035007317bc01cccdb05ed00d667d803591be00d66808035800e00d65c28035904200d616b803592d600d601780359a2200d600c8035849e00d667f803581560162017ccfb005f033c017c99f01f100b6172802d84c6008e00185ec801f081c007c39d02010036680800d88760036688800d8c3600364b5800d88d20036006800f832a003e0c2800f8bde003e0c7800f99ea003e18c800f8026003e663800f861e003e108800f848e003e1c4800f810e003e25d800f805e003e56f800f86661202006c43b001b3404006c469001b)) (q (ReplayFast.packedGroup 6 0xee095803b879200ee195803b86be00ee18f803ba1a200ee302803b883a00ee875803b82c200ee886803b852a00ee0a2803b893a00ee098803b9602047a018c2f900630674018cf89006311c4018c13700630d64018cf7b00633e4c018cfad00630fa4018d01700631444018d11300633424018cabb0063309c018ccc700631374018c217006304a4018c3c900630c7c018c41d006300c401dd10d007708cc01dc25b00770afc01dc16100771b0c01dc6d30077181401dc36100770dac01dd1070077434401dd0eb06dd0076004801d801a0076000801d812a00767dd801d99f60076410801d805600764cf801d9e1e007628a801d8716007667f801d89560076238801d826e0076008801d9a02007601c801d867e00766b3801d9f1200761a4801d86ca00761c6801d88760076915801d84060076003801da42e00761f3801d80520076663801d89ba0076828801d84c20076844801d92d6007667e801da052007614e801d88ce00761dd801d99ea007676c801d87fa0076807801d8be200761df801d9576007618b801d838a0076147801da03e0076608801d982600762ba801d858e0076683801da1c600767c9801d876a0076118801d897200767d9801d88d600767d6801d879a007680d801d87d20076152801d8762007680b801d87f600761e5801d87560076252801d8792007617c801d863e00760ce801d883a0076886801d803a00ee1aa803b970a00ee00c803b988600ee8f8803b8a2200ee285803b8aca00ee12b803b9a1200ee889803b8a5200ee1f8803b806200ee119803b84b600ee0b0803b8d9200ee031803b8c0a00ee18e803b99e600ee041803b9a4e00ee0b4803b825600ee13684c8806333d4018c1310063131c018c55b00630cdc018c11f00630df4018c09900630e5403f401d92d6007618b801da1c60076683801d9f120076014801d89560076787801d885a0076174801d81360076679801d893e00760a2801d81260076041801d9a4e00762b4801d84ae0076018801da22600760b4801da3e200762ad801d83820076097801d825600761f8801da33a0076195801d84da0076140803480133404004c0070013331c004c96b00132454004c009003b2dfc00ec1b5003b0e0c00ecc27003b33d400ec29d19f900260008009801a002604a800999f6002641080098056002680780098a2a002613080098142002648a800986e2002621d8009a456002610180099a0200260088009807200260038009a42e00261f38009867e00266b380099f1200260148009998e002626e80098716002667f8009895600264cf80099e1e002682880099f760026844800992d6002624f8009836e002607a80098012007644c801d82760076098801d827a007625c801d85ba007616f801d813e007687e801d803a00ee0a6803b825e00ee095803b8c0600ee03d803b8a2200ee285803b8ad200ee12b803b9a0e00ee871803ba22600ee8f8803b865600ee1f8803b807600f667e803da05200f614e803d80aa00f667a803d9db200f655d803d806a00f60b5803d84a600f68ce803d811a00f6136803d841e00f62ff8284807709e401dc8fd0a3d00e66638039800200e604a8039801a00e667d8039904200e628a8039805600e61c5803999fe00e61308039802200e6680803992d600e60cf803985f600e667e8039984e00e601b8039805e00e648a8039800e010a01bcc27006f331c01bc96b006f001c0da402f888a00be084802f860e07b2015c01100570034015c00100570254015ccfb00573404015c96b005709cc015c8dd00572344015c33f0057001c015c19f005735e4015c51100573444015ccfd0057088c015cd090057331c015cc27005709e4015c043005706d4015c57500570d04015c3030057135c015c0ad00572bfc015c10100572124015c30700573454015c321005723f4015c377005717542064011802200ae6638d1080230034008c51500230004008c095002333ec008cd01002317bc008c195002325ac008c1850023083c008ccf30023024c008cd09002333d4008c01300230f8c008c6d300231b0c008c2470023063c008c821002308fc008c09700230044015cb7f00572dd4015c871005712b4015c26100570064015cd1500572bec6884019910e0066442823280230034008c00100230254008cd01002317bc008c96b00230614008ccf50023004c008c24700230654008c20f002333cc008c09300233424008c18f002308fc008c097002300ac008c515002333ec008c3e300231b4c008c821002300bc008c26100233444008c007002300dc008c02500232bec008c42d0023029c22c40019a0200066888001801a000600c80018002004601580118876004667d80118c4200462f78011830a00464b58011832a0046107801199e600460c7801184b200466838011806200460178011933e004678780119f7600462858011a3e20046871801199ea00460098011882a00461f18011a11200468ce80119db200460c5801182fa0046915801189ba00466638011847e00465768011812e004657d80118636004667f8011a0a2004625580118bca00461018011807200461ca801182ba00460038011a42e00461638011896200461f3801189720046294801187e200461268011804a00467c48011a01e0042012c8770bf1004600f8011871a) (ReplayFast.packedGroup 6 0xa61538428803b403c00ec01b003b000400ec14f003b3bcc00ec471003b057c00ecf0f003b04dc00ec441003b031c00ec171003b20a400ec44f003b038400ec451003b342400ec2a3003b1b2400ec6cf003b1b1c00ec6c1003b3b6c00ecd07003b438c00ec0d1003b0d9c00ec197003b066400ec275003b001c00ec2a7003b0a7400ecd0f003b485c00ecf89003b33f400ed027003b088c00ec207003b3e4c00ec359003b3ecc00ec46b003b01e400ec1d1003b408400ed01b003b0e1400ec3b5003b0ec400ec4f7003b07dc00ec1f5003b405c00ec00b003b0eac00ec3f9003b07cc00ec17f003b436400ed0f3003b067400ec01d00530fd4014c8fb005323f4014c00d00530504014cd1100532ecc014cbc100532bb4014c1b700531044014c179005309cc1e0401da04e0076807801d870a007627b801da02e00761d5801d843e00764c4801da1120076828801d894a00761e4801da1aa007618f801da1de0076868801da1d600766888015800200562288015a22600568848015811600568868015857e00566878015982200560ce801599fa00566848015889600568ce801589ba00566138015852a005612f8015a34600560088015a2060056266801587de00568d08015830200562dd8202802333f4008d0fd002343ec008c55b002312a4008ca2d002308dc008c9c50a7d003621d800d88820036063800d82e20036228800da2260036684800d889600368ce800da456003647c800d87ea003647d800d91fa0036828800d82820036083800d9a220036101800d87920036248800d806e00361f3800d82f60036885800d893e003686a800d857e0036877800da20e0036045800d84be00368d1800d86da00361f8800da3e200365c2800d91be0036175800d859e3032000c2a300030004006cd0f001b001c680400999ea0026560800999ea00265c48009862e002636b800984e600261b48009867e002600380098b9a15fa000cd110003331c000c4dd00030034000c00100130254004ccfb00132084004c02b0013267c004cf0f00131454004c38b001333fc004c26100130044004cfbb00134224004cd01001325ac004c43b001348ac004c203001300e4004c33f0013001c004cd67001300a4004d21700133e24004c3e70013002400ac01d002b0d6400acc27002b119400ac1b5002b341c00ad0e3002b0054017c229005f0904017c045005f1394017c305005f47c4017ccf5005f3b6c017c2e5005f12e4017c355005f1444017c50b005f1594017c257005f0a74017c21f005f3424017d113005f14a4017d00f005f409c017c547005f0e84017c169005f0fc4017c12b005f03bc017d19d005f2cac017cb1f005f0ca4017c13d005f08cc017c2350075005600680158002005604a8015a112005667d80159042005628a8015805600561c58015a0a200567dd8015933e0056787801599fe0056255801588e2005609b80158022005668080158072005619f80159ace00567c48015869200561b28015871a005600e801586b200567bd80159f2600567d9801588d600568108015879e00561df801588760056003801592d600562328015a1c600566638015984e00560da80158012005691580158406005690b801587ce005626e801584c200562ba8015a01e005680d8015876e00561e68015854a00561fd80158062005667a80159db6005614e8015a04e00560178015876200561e58015894a005617c8015802a00f6297803d885a00f604d803d909600f6183803d926e00f62b4803d893e00f625c803d823e00f6760803da3e200f61f8803d96260de200ac00d002b000400ac095002b33ec00acd01002b208400ac02b002b004400ac031002b33d400ac29d002b409c00acedb002b403c00ac515002b0e2c00accff002b10ec00ac2d7002b0a3c00ac575002b00e400ac007002b25ac00ac01d002b119400ad0e3002b341c00accc7002b309c00ac1b5002b0d6400ad22b002b080c00ad217002b0f9c00ac33f002b359c00acf89002b00a400ac4dd002b267c00acf0f002b098400acfbb002b422400ac355002b2e1400acb75002b47c400ac4b9002b144400ac50b002b159400ac257002b342400ad113002b14a400ac3f1002b03bc00ad19d002b061c00ac49d002b2c0400ac2e7002b047c00ac015007b04c401ec307007b151c01ec2330077058401dc067007713243024031801a00c60008031812a00c66808031887600c60088031807200c6003803192d600c600e803188ca00c68718031a11200c667d8031904200c628a8031805600c61c58031a0a200c67dd8031933e00c6787803199fe00c6255803188e200c609b8031867e00c66b380319f1200c61a4803186ca00c61c6803186b200c67bd80319f2600c67d9803188d600c68108031879e00c61df8031a01e00c680d8031876e00c61e68031854a00c61fd8031923e00c62ba80319a0e00c66638031984e00c60da803184f200c69158031840600c690b803187ce00c6014803184c200c655d8031836200c60238031858e00c61aa8031803200c68f88031846200c625c80318a1600c62b2803184ae00c67d680318a5200c61f4803187e200c680b8031876600c61e58031894a00c617c8031833a00c6018803b853a00ee08a803b824a00ee091803ba04e00ee2a3803b82d200ee1c0803b8756)))) (q (q (q (ReplayFast.packedGroup 6 0x4674008d22b00234224008c4a5002300dc008c8ab002310dc008c0e300231a3c008c10700230fdc008c9890023267c008cc4300234144008cf0f00233eec008cd110023080c008c3c90023004401cc3e700730c7c02f403799fa00de47d8037a3e200de67980378d9e00de87180378d8200de3638037887600de22880379a1200de2258037a01e00de81380378e1200de4148037a22600de8ce8037a45600de2308037911600de4428037911a00de828803784f600de1e48037863e00de7dd8037933e00de68880379e1e00de6138037802200de02f8404806321c4018ccf300630004018c45100633424018c709006320a4018cbb3006300c401bc13d08c100c622880319a1200c65d980319a1e00c65bf803196ea00c6434803190e200c61aa803199e600c636780318d8200c6363803199fa00c64a780318e1200c6414803184fe00c61cd8031887200c623f803194c600c6500803185a200c6256803184c200c61728031803200c668a80319a2200c66638031984e00c60228031938a00c648a844480530004014c45100533424014ccf30053343c014c03100531b3c014cd07005333f4014c94f0053113c014c44100530a8c014c029006f08d401bc23d006f0cfc01bc19f006f344401bcc27006f14bc01bc457006f0b941cb403198220a5a014ccf3005320a4014ccfd0053253c014c2b100531b04014c00100531144014cd090053343c014c207005303a4014c0f500532ecc014c0290063133c018cd110063331c01d402f9a1e00be0cf802f9a2200be663802f984e00be017852e805333f4014c94f00530a8c014c2730053218c014c33f0053067c014cd110053331c014cc2705d9003e000800f800e003e687800f854e003e151800f853a003e67e800f929e003e228800f9a12003e679800f8e12003e018800f801e00a62a98029805200de19f8037833e00de6888037998e00de61380378a5e00de01b8039846a00be096802f85c200be586839a801f0004007c007001f343c007cb7f001f2dd4007ccf3001f0a8c007c29d001f0a9c007c031001f33f4007c94f001f1144007cd09001f1c24007c829001f00e4007c00f005f310c017cc4d005f0104017c273005f2194017c04d005f0cfc017c917005f067c017c457005f00bc6884041929e01066798041905201060618041800201062138041909200ea01ec4ad1a2900ee228803b99e600ee684803b8e1200ee256803b84c200ee09d803b827a00ee183803b873600ee531803b94da00ee688803b9a2a00ee57f803c801f33cc007c29d001f0a9c007c001001f001c007cd0f001f00e4007cb7f001f2dd4007c451001f00c4007ccfd001f253c007c829001f030c007cd09001f081c007c709001f00ec007c427001f2124007c4ad001f0984007c13b001f04f4007c307001f0e6c007ca63001f29b4007cd11001f3454007ccc7001f003c01ec9c5059500ee67e803b929e00ee151803b84e600ee432803b867e00ee0cf803b8a7200ee265803b9a2200ee66382f080732dfc01cccfd0073253c01cc2a30073146c01cc233007309cc01cc33f0073067c01cc539041900c667e8031800200c62288031823a3422015c0070057343c015c2a700570a74015ccfd0057253c015ccf3005720a4015c1250057048c015c6c9005710c4015c0c300573444015c0010057112c015cd0f00572aec015ccfd005707f4015c45100573424015ccf30057004c015c82900571c24015c33500572804015c6c9005702c4015c2bd0057341c015c41f0057081c015c94f005709fc015c2a30057309c015c24b005714bc015c04b00570b5c015c3c700571e1c015c7e700572d0c015c08f00570404015c23300570ea4015c67700570c441cd401d931233fa006ccf3001b0004006c451001b3424006ccfb001b1c24006cd11001b0004006c441001b031c006ccf3001b1144006cd09001b033c006c829001b0074006c343001b27d4006cd07001b0d9c006d0e3001b403c006c01b001b053c006cef3001b11c4006c15f001b3c3c006c137001b113c006c0e1001b0a74006ccfd001b409c006c359001b07bc006c007001b0a9c006c115001b3dec006cf89001b3b6c006cf93001b0344006cfb3001b11ac006c079001b0744006d021001b406c006c385001b0ed4006c3b1001b13dc006c1f7001b07d4006d017001b002c006c3ab001b0fe4006c1f3001b05fc006d0d9001b485c006d0f3001b0674006c001001b1104006c0c7001b33cc006c451001b3424006c0cf001b20a4006c01d001b0d0c006c9f5001b341c006c409001b0d9c006d0e3001b2804006c9fd001b27fc006c14f001b3bcc006c471001b057c006cf0f001b04dc006d00f001b113c006c0e1001b0a8c006ccfd001b409c006c94f001b0d64006c1ef001b3dec006c02b001b0e64006c2a7001b0444006c115001b3e24006cedb001b3e4c006c0d1001b3ecc006c46b001b01e4006c1d1001b4084006d01b001b0e14006c3b5001b0ec4006c4f7001b07d4006d017001b0eac006c1f3001b05fc006d0d9001b43cc006c00d0063087c018c03100730cfc01cc2730073161401cc1d90073098401cc3c7007304f41cd403199fa00c66138031998e00c64a7803199e600c64148031833e00c611b8031894e00be29e82e080570004015c45100573424015c2a70239) (ReplayFast.packedGroup 6 0x4613b801185d200460d6801184e2004600b80118532004607981cc80133e24004c00b00133b64004ccf5001333e4004c00f001319ac004c00100131104004c44f00130814004cc1300130a34004c34900130034004cabb00131144004d11300133424004c27f001311a4004d1f100133444004c4dd00134674004d089001325a4004c01300130a8c004cb39001302e4004c19500131fb4004cca700130404004cf0f0013403c004d1e50013000c004ccfb00133eec004c01b00130fc4004c13f001312e4004c0090023007c008cfb10023341c008d0e30023407c008c1eb00230d9c008c3b50023406c008c1f700230ec4008c3bf002307d4008c3f900230a94008d0d9002343cc008c43d002312ac008c01d00234144008c255002300ac01a400f801e004667f8011931233ea007ccf9001f001c007c00b001f33d4007cd11001f011c007ccfd001f0bec007c66b001f001c007cd0f001f2e14007cabb001f1134007c383001f0b5c007cd11001f0a8c007c001001f0bac007c2ef001f013c007c195001f329c007c033001f303403b400d8cde00362258000801719ac005c00b001b001c687400b800e002e688800b853a002e67e800b984e002e111800b99f2002e0c2800b99f6002e005800d801a003e4b5800f8002003e227800f8882003e151800f89de003e0da800f9a0e003e02d800f8022003e139800f867e003e18a800f8ae6003e00a800f846a003e0a2800f88ae003e0fe800f801e008655d82f4802b088c00ac315002b344400accfd002b09e400acc27002b25ac00ac451002b342400acbb3002b0b8400acaed002b130400ac865002b22bc017401199f20046010801199f6004614e801199fa004621d80118002004622580119a2200464b58011a45600461018011a42e00461f38011984e00460da801184460046255801188e2004681380119f7600468f8801189ba00462208011889e0046070801188a2004688980119a1200468ce80119f12004601b80119db60046068801183c20046008801581f6005607a8015893e0056137801587e200564c48015a01e005605d8015a0a2005678780b2802333e4008cfbb00233e24008c29d002333f4008c3590023066c008c3650023088c008c4ab002311c4008c00100231104008c44f00230384008c03700233b6c008c0d100230784008cf7b00233e4c008cfb3002311ac008d02100230e34008d02700230ed4008c1f700230614008ccfb0023002c008c44b00233444008c96b002313bc008cd070023016c008d0e30023309c008c1b5002309e4008c00d002311a4008c45100233424008c27f00230ffc008c23500230764008cb75002308cc008c26f0023023c008c20d002323ec008cfad0023015c008c2f5002303c4008c091002326f4008c9c300230fa4008c011002b049c00ac13f002b414400ad089002b407400ac045002b00b400ac003002b403c00ac3cd002b0efc00ac3b1002b01f400ac101002b405c00ac2a5002b0f2c00acb43002b0eac00ac3fb002b129400aca63002b0f2400ac2f9002b345400ac31f002b08c400ac41d002b10dc00ac0150073267c01cc6930073079c01ccf0f02e900de14e803799fa00de21d803799f200de0008037889600de688803792d600de2778037a1c600de6838037a45600de1018037a42e00de1f38037984e00de0da803784f200de1118037895600de238803786b200de8138037804200de7dd803788d200de8f8803788a200de88980379a1200de2278037888200de7c48037957600de0d88037849600de0fe8037a11200de1378037806e00e64de8039a0a200e68078039804600e6119803983b200e63c5808e8047066c011c36500473ec4011c1eb00474084011c38d00470ed4011c1f700470efc011c3cd00470a94011c3fb0047406c011c3b100470f2c011c4a500470be4011c19d00471374011d19d004703ec011c55b0047127c011c1c10047442c011c3f100470c7c011c2bf00470f24011c34700470eac011d1a30047405c011c25f00470fa4011c08b00473eb4011d10700473e4c011d0ef00473dec011d0d5004704dc011c36700473c3c011c13f00471fb401140379a2200de67e8037984e00de67c803792d600de2b98037882200de170803195ea00c65768238804333e4010c96b00430004010c45100433424010cd110043001c010c2eb00432e14010ccfb0043237c010c82100432ef4010c42d00433034010c11700432f34010c02100630a7467e402b8ab6076a014c01700d500764c48cfa8023032c007c2e5001f2ad4007cabb07490036065800c80170034005c0010017113c005c44100170384005c01d00170a74005c00700170a9c005cf89001700ac005cedb0017003c005c05d001700a4005c33d001700c4005ccf300171b3c005d0e3001733f4005c3590017066c005c4ab001711c4005c0d100170784005cf7b00173e4c005cfb300170744005c46b00174084005d00f0017006c005d02700170ed4005c1f70017406c005c3b1001707d4005c00b0023343c008cb7f00232dd4008c4b900233eb4008c233002313dc008d01700230eac008c1f3002305fc008c3fb002323ec008d1f1002321a4008c87100231b04008c6c7002310ec008c00100231144008cd090023112c008c2070023485c008c94f002320a4008d1130023)) (q (ReplayFast.packedGroup 6 0x2dfc002c00d000b002c002ccf5000b2aec002ccfb000b2624002ccff000b12ac002d051000b000c002ca63000b1fb4002cf0f000b1f9c002c7f7000b3eec002c4b9000b2e24002d0e3000b341c002ced9000b1104002c44f000b0814002c1d5000b444c002c27f000b47c4002cd11000b1374002d19d000b4224002c969000b004c002cf89000b080c002d22b000b1724002c005003b21a400ec369003b01b400ec071003b001c00ed217003b0f9c00ec01b003b403c00ec01d0043008c010c01100430514010c1b300430e8c010c7090d5900767b8801d83b60076423801d976600f200dc35700370f4425640058876001667c8005801e001623480058cd60016000800588a200166848005801200165bf8005801a0016005800599ea001667d80059312001667f8005895600160018005962a001653180058fda001678780058fce00163fb8005897200165c48005a1c60016683800586aa00162208005889e00161028005a2260016688800589ba00168ce800592d2001676c80059f1200161018005a45600167b98005884e001636480058d8600163c18005802e0016002801b8022006e1f3801b800e485a002c6c9000b33cc002c66b000b0004002c451000b3424002ca63000b2aec002ccfb000b25a4002cd11000b309c002c00500370dfc00dc2e1003713fc4a6400588d2001633580058002001622880059a1200164c4800599fe001623f8005889e0016220800584fe00164b480058026001668880058546001625680058a2a001651e8005976600162c18005828a00160b08005811e00160e3800591f6001621b800585ae00160bc80058d0e001603980058d12001614580058526001608f8005800a006e0d4801b8282006e064801b8506006e0b8801b804e006e0a880c4802f2dfc00bc019002f08c468a4011a11200467dd8011803e00460ea8011826e00461a480119f6200460f58011a04200461c680119ef600467c980119f5a00461f48011a03a00461db801183ee00461df801181a2004603c8011871e00460e48011a03200461d9801183ea0046152801187f600468148011875600460f98011894a004617c8011833a00468f88011a0a200461e48011a01e004618f80118722004612a8011883a00460ee8011a21a004605f801183ce004615f801186ce00468848011827e004601481e4800710ec001c00f000719ac001ccf900073eec001c00900072dfc001c00d0007002c001ccf500072aec001ccfb000712e4001cb890007341c001c35500070004001c45100073424001c44f00071104001c27f000711a4001d1f100074224001c9690007004c001ced900073e24001c20300073444001d22b0007106c001c4150007083c001cb3f00072ce4001c30d00071524001c871000721a4001c6d30007018c001caff00073dcc001c01100071724001c08100073bd4001c0070007485c001c3e70007000c00bc99f1e1d005667c8015801200565bf8015801e005600680158016005667a80159576005667d8015897200565c4801586aa005621d80158cd60056000801588a200566848015889e0056220801584fe00562348015a3e20056844801592d2005600980159db200567c48015840600566888015a45600560ca8015848e005616c801582b600560a5801588c6005608c8015841e005659f801596720056186801590e2005643480158da6005678780159de6005657f80159ee600567dd8015802200562e48015800600561f38015800e485a001d0e30007007c001c19b00073ec4001c1eb00074084001c38d00070814001c1d5000704dc001cf7b00073e4c001c0d1000701e4001c38500070fa4001d01d00070edc001c1f700070efc001c38f00070724001d01900070ecc001c1f500070a94001c3fb00072cfc001caed000733cc001cd0700071374001d19d00070994001c2d50007000c00ac085002b40a400ac13f002b0fb400ac3ab002b0d9c00ac03f002b074c00ac1f3002b0d3400ac1f1002b129400ac529002b0c7c00ac2a107e1004667c801196fe00465218011948a0046256801188c2004600c84588013001c004c009002333fc008c98919f5002667d80098016002667a800999f200264b480098876002600780098cd600260008009888200262278009957600261c180099a2200260d88009889a00261808009a01e00262588009839e002691580098406002690b800987ce002681480098012004676c8011840a00466098011851a00468448011933e004678780119312004667c80118cd6004600080118346004623f80119f76004687180119f1200461a4801184de00461ec8011871a00468148011a0a200461dd8011877e00467d8801199f200463358011800200462208011889e00461028011895600460688011832e00467c9801188d600468108011876a00461e68011854a00461fd8011a03600461d8801187960046252801185f200460ce80119f5a004667e801185f60046683801188a2004688980119a1200462348011a3e200466888011801a004626e8011a33a00464b4801180ea00461f480118792004680b8011863e004620e801183820046886801181f600460b0801181da004618e801184aa004603c801187e200460738011a3ca00468f180118a5200461b380118a6a004626f8011827e00462dc80118af2) (ReplayFast.packedGroup 5 0x600580019db2000667a80018876000667c8001801e000633580018002000e2208003889e000e102800383aa000e2288003a226000e6848003a3e2000e6888003801a000e26e8003a33a000e84480039f12000e1018003a456000e55d80038012000e5bf80039712000e6838003a1c6000e67d80038972000e7dd8003803e000e1c68003800600163f680059e1e001609b8005869200167d8800583d600168108005800a004605c80119312004667f8011a0a200462558011879e00460688011877e00460cb80119f2600467d6801187d2004680e8011876e00461e68011854a00461fd8011802a00468148011876200460038011a01e00461e58011a42e004603a8011894a00461f380118792004617c8011863e00460ce80118112004620e801181da0046886801180f200460088017817e005e103801786ce0f8200accf9002b002400acb89002b438c00ac00b002b422400acb7f002b003c00ac00d002b33d400acabb002b33ec00ac4b9002b10ec00ac66b002b005400bcfbb002f007c00bcf89002f3b6400bc001002f110400bc44f002f081400bc1d5002f000c00bc7ed002f3c3c00bc137002f0d2400bcfb1002f07ac00bd021002f0e3400bc469002f114400bcd09002f344400bc005002f02e400bcaed002f006400bc989002f414400bc3cf002f0efc00bccff002f12ac00bc0d1002f065c00bcf93002f3eb400bc3e9002f407400bc3b7002f0f3400bc2a5002f0fec00bcafb002f1f9c00bc7f7002f444c00bd1f1002f137400bd19d002f25a400bc203002f48ac00bc359002f309c00bc01b002f01e400bc427002f0e3c00bc6c3002f1e0c00bc1c9002f005c00ed019003b0ecc00ec3cb003b129400ec007003b403c00ed217003b09e400ec045003b01d400ec3e7003b040400ec915003b0f2400ec94d003b0c7c00ec37f003b022400ec687086d006667a801992d2006600980199a220066151801984e600664388019867e0066003801986d200666bc801999fa006613c82d4800b000c002c015000b33e4002c00f000b0024002cb7f000b0d54002c66b000b3444002c2a3000b11fc002cb15000b001400cc273003316e400cc57b00330cfc00cc50b003335e400cc19f0033014c00cc45b19f9001667c80058cd60016000800588a20016684800594c60016005800599ea001600180058fce00163fb80059576001667d8005801200165bf800588d200164b48005802600160028019948600665228019895a006623080198032007600b801d872a00761b4801d80da109a002c43b000b33e4002c00f000b11a4002c66b000b0004002c451000b3424002c009000b))) (q (q (ReplayFast.packedGroup 4 0x2c002ccc5000b0114002c29b19f9000e0038003801a000e00280038002000e276800384d6000e335800384ea000e15180038006003e0ca800f867e002668880098002002614d800999fa00266138009844600260cf800984d60026335800985460026663800986a6002613c8009835e002660880098012003e181800f88b6003e2ba800f8272003e5f8800f8172003e285800f88fe003e029857a801300c46884003801a000e00480038002000e13580039a22000e001800f801e00461628011998e004613f806e801f000c007c00d001f0024007c001001f09ac007cd11001f112c007ccc700dd000e00280038012000e00680038cd6000e00780038006004600080118446004622580119a22004615180119666004658b8011877a0d4a007c275001f004c007c415001f0004007cd11001f331c007c23f001f2bb4007c00f0023100c008c353002301a467e400f9a22003e663800f84ea003e009800f8836003e0128000801b001c687400b8cd6002e27080008013000421f4005800200161538cf480070004001c2a30007359c05b40019a2200060008003998e000e6808003800e343a000cd01000333e4000cd110003002c000ccf5000325a4000c0010007000c002c007058d000e67a80039576000e0038d0e80030004001c0071a1d) (ReplayFast.packedGroup 2 0x33f4004c26b00133444004c2a30013299c004ccc7001306bc004c16f00130d54004c009067d002e16b800b8002002e688800b800e002e1a9800b998e343a002c001000b0a9c67a40038006001600080058866169a001c00100073444001c2a300070034001c0070007000c002cd09000b1144002c269000b)) (q (ReplayFast.packedGroup 1 0x10ec000c2a3000309d4000c66b0003000c000cd0700030014000c00b00031774000cd0900030004003c66b000f001c004cd0f001310cc004c29b0013) (ReplayFast.packedGroup 0 0x33ec000c99f000333dc000cd010003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000001202000000000000060020000000000000210100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000001202000000000000060020000000000000210100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000001202000000000000060020000000000000210100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 57, 113, 125, 126, 181, 189, 192, 225] 0x200000001202000000000000060020000000000000210100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
