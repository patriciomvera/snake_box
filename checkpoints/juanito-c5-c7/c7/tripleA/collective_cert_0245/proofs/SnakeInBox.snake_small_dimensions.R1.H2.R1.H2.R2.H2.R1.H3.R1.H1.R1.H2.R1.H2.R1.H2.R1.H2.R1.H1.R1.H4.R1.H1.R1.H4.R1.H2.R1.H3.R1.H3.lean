import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x9a11406805)) (.fork (leaf 0x1a625c4a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf0dda256)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1021fc3e879) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdb5af24a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x106605262)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1fa1f43d875) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xa213424845)) (.fork (leaf 0x1b22644b895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217428821) (leaf 0xfa5ed25c)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x2023e4788e1)) (.fork (leaf 0x12e23c44887) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1288a0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xb956b2d4)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x110e1a268)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x121812)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x820e410819)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf55e33c4)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x10e21441803) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11a884)) (.fork (leaf 0x1c230450899) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1338b6)) (leaf 0x20238468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x18210418821) (leaf 0x124818)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xffdf825e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x6604c)) (.fork (leaf 0x1922a44c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xeadce252)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe57523a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x11662526c)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc34839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x120810)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x15e23c1780f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf35df258)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1021f438861) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b324a)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb0559232)) (.fork (leaf 0x1c22844e899) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10960b414)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xd4da2246)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ca38c32863)) (.fork (leaf 0x13e2744d893) (leaf 0x16fed85ae))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfc5f13e0)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x4c018)) (.fork (leaf 0x1922a444887) (leaf 0x144858))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe7dc8250)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbbd702de)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x113e2043e)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b474871)) (.fork (leaf 0x1f61f43d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x122814)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x15229c14827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x2023fc788e1)) (.fork (leaf 0x12a23444885) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb6d662ca)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10de14266)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd8daa352)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1035ff260)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x19a2744888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xeddd4254)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x11e88c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x119e2c26e)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8630a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1a625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf1ddc256)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1021fc3c871) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdc5b124a)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x2023e4788e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x108609264)) (leaf 0x1c237c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021f43a85d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x10ca17) (leaf 0x123896)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xe21b42884d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x2023e460881)) (.fork (leaf 0x14e23c43883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe218428849) (leaf 0xe65c5250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x11c888)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x112e1e26a)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 12 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225442815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10315d) (leaf 0x12d8aa)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x12621441803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe05b9370)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb4d622c2)) (.fork (leaf 0x1c62cc528a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10ce12266)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xfe1ec3785f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd7da834e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1d232454889)) (.fork (leaf 0x1422744d88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1015fb260)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xec5d1254)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc057923a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c)) (leaf 0x1f23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 17 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1f21e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xca58d240)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1322540c815)) (.fork (leaf 0x16a2744a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e13c0)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1021e438861) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xde5b524c)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xb255d2b8)) (.fork (leaf 0x1c23045089d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10a60d418)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x820e418821) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1021f43886d)) (.fork (leaf 0x13a26c4981b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfddf425e)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x60040)) (.fork (leaf 0x1922a444885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe8dca252)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xbd5732e4)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x114e22442)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 19 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1e23a458871)) (.fork (leaf 0x1021f43d85d) (leaf 0x127e48276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd159b244)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e25c49817) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xf8dea25a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3105209411821441004) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe35bf24e)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1348b8)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422805) (leaf 0xd9dac356)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1a2334648c5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x104e02262)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x9211404805)) (.fork (leaf 0x13a2344280d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b8a6)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc357f2fc)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x108175) (leaf 0x11be3026e)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc5d84306)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x720a40c809)) (.fork (leaf 0x1a625449883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf15db256)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1021fc3e861) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdbdb024a)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x107607262)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd2d9e33a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe21a428849)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xfadee3da)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023e4708c1)) (.fork (leaf 0x18e23c44887) (leaf 0x143856))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe5dc4250)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xba56d2d8)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x108a0f) (leaf 0x111e1c268)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1f21e434839) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xccd92242)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf21641c819)) (.fork (leaf 0x16a2644a885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf5de43c6)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x14622c42883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdfdb836e)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb4561234)) (.fork (leaf 0x1c230450891) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x10c611266)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd75a7248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x19a31446885)) (.fork (leaf 0x11519b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf3)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12a824)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xbf57723a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11762726c)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 19 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1da394668ad)) (.fork (leaf 0x1f21e43b839) (leaf 0x139842))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc958b240)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a624c29813)) (.fork (leaf 0x13225449885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf3de03be)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x2022043e871) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12681c)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xb155b2b4)) (.fork (leaf 0x1822844e891) (leaf 0x158900))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x109e0c416)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d638c35863)) (.fork (leaf 0x13a26c4988b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12f82e)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x5a034)) (.fork (leaf 0x15226444885) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x129822)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xbc5712e0)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x114621440)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1e23a4688b1)) (.fork (leaf 0x104a07) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd0599244)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xf85e925a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x18a2944a885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x11b886)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x10e615266)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd95ab354)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x131832)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1201c02803)) (.fork (leaf 0x15a27446885) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0xc257d23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 11 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3c47686d)) (.fork (leaf 0xf21dc3a869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12223c0880f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf25dd3b8)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1021f43c871) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xdcdb224a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x119802)) (.fork (leaf 0x1c23045089f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a412)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae34c2b853)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xfbdf03de)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x20238460881)) (.fork (leaf 0x15222443885) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xe75c7250)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbb56f238)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11361f43c)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 18 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 12 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3bc6786f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xced96242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a885) (leaf 0x14c868))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf75e725a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x12a22442883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba372)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb5d642c6)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd85a9350)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1422744c895)) (.fork (leaf 0x1422744a81d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19a2744688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xecdd23a2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xc157b2f4)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13783e)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1f21e43a859) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcb58f240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x720dc0c817)) (.fork (leaf 0x13a2644a885) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de23c2)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x12621c42883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdedb636a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb355f2bc)) (.fork (leaf 0x1c22844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e41a)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xd65a5246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1021f43c875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfedf625e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc3)) (.fork (leaf 0x15226448889) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe9dcc252)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11d80a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x115623444)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1021e420839)) (.fork (leaf 0x1422644b895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf95eb3d4)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x2023f4788c1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe45c124e)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb85692d0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x10fe18268)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x2023f47687d)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13e84c))) (.fork (.fork (leaf 0x107145) (leaf 0x12589a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x105603404)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3a05406805)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf05d9256)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x138840)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1dc33857) (leaf 0x11de34466))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc4d82302)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11e21c07807)) (.fork (leaf 0x1a626c4a893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf0dda3b2)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1021fc3e871) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdb5af35c)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x2023e4708d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x106e06262)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd2d9e244)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x19231c24847)) (.fork (leaf 0x1b22844c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xfadee25c)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x2023e4788c1)) (.fork (leaf 0x14e23c44887) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe55c3250)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb9d6c2d6)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x11161b268)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1f22043c839) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x121892)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14226410819)) (.fork (leaf 0x13a2644a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf5de4258)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x12622c42883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xdfdb824c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb3d60234)) (.fork (leaf 0x1822844c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x10be10266)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x15229444885)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f925e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x73)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xeb5cf252)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbed7623a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x116e2626c)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 26 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1f21e43b859) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120890)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a2644a893) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1021f438841) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd216424845) (leaf 0xdd5b3364)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1422744c821) (leaf 0x158880))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x109e0c264)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1181f7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd4da2342)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce38c33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x4e01c)) (.fork (leaf 0x15224444885) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe7dc838e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xbc571238)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x11462126a)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 21 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 3 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1e23b458871)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x122894)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf7de83ce)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023fc708c1)) (.fork (leaf 0x18a25444885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe1dbc24e)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11b806)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x10de14426)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x18a19424845) (leaf 0xd95ab248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1e23a4588a9)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x103e00260)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x19a2b44888d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0xc1d7c23c)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11a62d26e)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xee19c2b837) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758730c)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf1ddc3b6)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1021fc38841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xdc5b1360)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1c22844f899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x108e0a264)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1fa2043e875) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0xd3da0246)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf025c)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x2023c4708c1)) (.fork (leaf 0x18e23c43883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214424811) (leaf 0xe6dc6250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xbad6e238)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x11361f26a)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 18 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3bc7386f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x124e42482))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xce595242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc21741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf6de625a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x14621441803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe0dba24c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb55632c4)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12422)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153876))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x101dfc260)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x19a23445885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xc0d7a2f2)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x118e2a26c)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xf21d42c839) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xcad8e240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x13a2540e815)) (.fork (leaf 0x16a25449885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1021e438841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdedb624c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822844e821) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e264)) (leaf 0x1c2364688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1021fc3886f)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfe5f525e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x43)) (.fork (leaf 0x15222442809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe95cb252)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbdd742e6)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x11562326a)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e234458871)) (.fork (leaf 0x1fa2043e87b) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c244)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x820fc1c837)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf8dea3d2)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x2023f4788e1)) (.fork (leaf 0x3105209411021441004) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe3dc024e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x10f617268)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12581a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c2364688c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x105603262)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11221404805)) (.fork (leaf 0x19a2b446885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xefdd8256)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc3d8023c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x10c175) (leaf 0x11c63126e)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc6585308)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1322240c809)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf15db3b4)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1021fc3e841) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae12423807) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x2023fc708df)) (.fork (leaf 0x1822844f89d) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x132834)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x19a32c2684b)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xfb5ef25c)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x2023e470881)) (.fork (leaf 0x12e23c43883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe5dc4386)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x11c808)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1358ba)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 15 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfe1f43d86b) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xcd593242)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2644a885) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x12d82a)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x11621441803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb45612c0)) (.fork (leaf 0x1c629c528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x10c611420)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x16a2944a885)) (.fork (leaf 0x1422744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1308b0)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7f07e)) (.fork (leaf 0x13623c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xbfd7823a)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x117e2826c)) (leaf 0x1f23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 4 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d434839) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x420740c815)) (.fork (leaf 0x16a2644a893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf45e1258)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1021f430841) (leaf 0x13666527e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12689c)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x10a60d264)) (leaf 0x1c237c6c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1fa1f43685d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1821041e839) (leaf 0xd55a3344)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23a43c869)) (.fork (leaf 0x1762744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f8ae)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5b036)) (.fork (leaf 0x19226444885) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1298a2)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xbcd722e2)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x114e2226a)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1e23a468871)) (.fork (leaf 0x1021f43d875) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd0d9a244)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe21b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf85e93d0)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3105209411822042804) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe2dbe24e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xb7567236)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd9dac248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc608bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1318b2)) (leaf 0x1c23744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10a20c02803)) (.fork (leaf 0x19a27446885) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215424819) (leaf 0x12b826)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc2d7e23c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x11b62f26e)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc3a839) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc8589310)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12c828)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1021f43c841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xdcdb2362)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x119882)) (.fork (leaf 0x1822844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10960b264)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1fa2043e85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd45a1340)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1b634c2d853)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f125c)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x42004)) (.fork (leaf 0x15226444887) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c738c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbbd70238)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x113e2026a)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1fe3bc5786f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcf597242)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1c628c31823)) (.fork (leaf 0x13a25442815) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf75e73cc)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x18a25442883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb65652c8)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x10d613424)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xd8daa248)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c236450899)) (.fork (leaf 0x1422744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x102dfe260)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x19a24446885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x11e80c)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1378be)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1f21e43a839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcbd90240)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x14621c42883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdf5b724c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x11a804)) (.fork (leaf 0x1c22844c891) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x133836)) (leaf 0x1c236450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18220420839) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x64048)) (.fork (leaf 0x1922a448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea5cd252)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d88a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1e220438851) (leaf 0x1368bc)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd259d244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12e8ac)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023f4708c1)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x128820)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8d6a2d2)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x110619268)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdadae24a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1c2374688cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219424829) (leaf 0x105e04262)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x5a09406805)) (.fork (leaf 0x340580a012223044010) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf05d93b0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc458123c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11d633270)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c53d8a7d14de295c79889f7141228645148a39146228cc077856711a53cc653e8a7b15822afc4f789f101e215a44694f2d9e523cb455e4f29955e3bd45584f2d9e5a3c9c7958aab155a2a5454b8f291476296c6d88a8d1e5f29ec4948a7c9b6336c45394f29952e2a54518891b14653cae7938f2b14813c9e7938f1d14553c9e7938db714353c9e7918f2714153cb678f8f2c9e473c7c79189f89e3f3c7c77889e49e3f3c7c7928f1b139e27444e389c9137226944cf88fb13413cb67968f231e4e3cac78e8db7152636c45398a9114fa29ec4fc8a0b143628ac5208a5b147628f45188a331452286450489f713de27c407b856b11a536c67958f1f1de23c8c7938db71e3a395c6d88f21147e273c52c89e514ea27e452a8a0b1476286c5154f2b9e563c745164f2b9e5636dc50e4f2b9e4e3cac5064f279e463c9c4fe4f239e463bc44f34f239e3e3c8c4ea4f1f9e4a3c7c4dd4f2593663bbc4da4f2194c63c845304f2d9e5a3c746db8f2b1e4e3bc47918a7714f229845318e5714b236c451f8a2d143a28344fe89e713a63c864e38907139136c65318a61146224645194e5794c62984523891f14913cb67968f271e563c746db8ef11e3e297452f8a471492395c4f389fd141a28745168a3f148228c45198a2b1436282c4fc89e51b6226ec4e789c7139202dc29f88d09b6326cc6d889b49caf3c8c78f89d313aa27244dd8e5713693cb67968f1d1b6e3cac7938ef11e463c7c78d8a43148a28c45168a1d141a27ec4fe89ef13ce274c4ea89c7137a00644cf89a49e4f3bc479389e89de3277477889de9e5b3c747968a2e9e3b288477d8a229e5b36dc7968a1e9b6f28447798a129e5b3cac7968a0e9e573cac79389ff140227bc4f489dd1b6e277a796cf2d1e56280a796cf2d1e3a27b2796cf2d1e42276a796cf2d1e4a2712796cf2d1e5226c2796cda71b4a2672795cf1d1e4e27aa78ecf211e3a2762790cf251e42270a792cf291e4a26ba794cda51b46266a793cf1d1e46275a78ecf211e3a2702790cf251e4226b2792cda31b422662791cf1d1e3e26fa78ecf211e3a26aa790cda11b3e265a78fcf1d1e3626a278ecd9f1b3a265278dcd9d1b36264a78bcf171ac53c666b08f1791c6357a785cf0b18413c567858c1e9e273c2c60e4f119e16306a787cf0b18313c3660b8f0b91b63052784c00912aa002a783c00912a6002a782c00912a2002a781c005129e001a780c005129a001a77fc0051296001a77ec009125e002a77dc005122a001a77cc0011226000a77bc0011222000a77ac001121e000a779c001121a000a778c0011212000a777c0011206000a776c8e511ba23ca775c8e311b623c2774c8dd11ca23ba773c8db11c623b2772c7f500153b8e3f9800a9dc31fc40054edf8fde002a76ec7ed00153b6e3f5800a9db31f440054ed78f9e002a76ac7cd00153b4e3e5800a9da31f240054ecf8f8e002a766c7c500153b2e3e1800a9d931efc0054ec78f7a002a762c00b0f760022761c00b0f720022760c00b0f6e002275fc00b0f6a002275ec00b0f66002275dc00b0f62002275cc759000d3ade3ab80069d6b1d540034eb38ea6001a758c751000d3abe3a780069d5b1d340034eab8e96001a754c729000d3a9e39380069d4b1c940034ea38e46001a750c721000d3a7e38f80069d3b1c740034e9b8e32001a74cc717000d3a5e38a80069d2b1c4c0034e93800e1c440024e91800e1c3c0024e8f800e1c340024e8d800e1c2c0024e8b800e1c240024e898de2000a743c61900053a1630b80029d0716c40054e818b5e002a73fc5ad001539f62d5800a9cf716a40054e798b4e002a73bc585000539d628780069ce714340034e718a16001a737c509000d39b628380069cd714140034e698a06001a733c501000d399627480029cc7139c0014e618996000a72fc4c90005397626380029cb713140014e598986000a72bc4c1000539561ca80089ca70e4c0044e5187220022727c38f001139361c680089c970e2c0044e4986d60022723c369001139161b380089c870d940044e4186c6002271fc361001138f61ae80089c770d6c0044e3986b2002271bc357001138d61aa80089c6700241a9800a9c6300241a8800a9c5f00241a7800a9c5b00241a6800a9c5700241a5800a9c5300241a4800a9c4f0c340024e2586160012711c3090009388618380049c3f0bb40024e1d85d6001270dc2e90009386617380049c2f0b940024e1585c60012709c2e10009384616f80049c1f0b740024e0d85b20012705c2d70009382616a80049c0f001416980069c0b001416880069c07001416780069c030af40004dff857600026fec2b9000137ee15b80009bf306dc0004df7836a00026fac1b3000137ce0af80089be305740044def82b600226f6c159001137ae0ab80089bd305540044de782a600226f2c1510011378e0a780089bc3048c0004ddf824200026eec11f0001376e08e80009bb3046c0004dd7810e00126eac0850009374e04180049ba302040024dcf80fe00126e6c07d0001372e03d80009b93000403c80029b8f000403b80029b8b000403a80029b87000403980029b83000403880029b7f000403780029b7b01540004dbb80a600026dcc051000136de02780009b6b01340004db3806600026d8c031000136be01780009b5b00b40004dab8056) (ReplayFast.packedGroup 6 0x42be13482aca15b1cd43958ee8a1571f8442c50a9821a234a853c3a90349429647087fd1dc61bba851c09101163b9a850cec31d760efc84c88e6a13f0a5c46f509d91a615f44b58580a137207c40d8eeca13320a44158eec9fd317447f450978e061c141f1509591b2232c310869aa1271e8c4c387aaa1231aac25b5053918a414a847c821103a3bb2846c2c507c5422e0e083a509260f8a844c16502d2233c843c52d0c79421682783eaa10722dc42c50818a5a1704322507f844a070483ec3a5034941ee18288dea0f322b47a3507791be1aac26c87e50dea1afa83ac8d30ee216642bb5069a0d2332a839d0691991419e8338d26a0e3419c694506fa0d23332836d069199d41ae8338d2aa0d333147808cc6a0cf348c7838d24a0cb18b4322501ba036338a831d01b19c1418680d8ce4a0bf406c673505d867a11c41f3505b99ea0cac67b50599a960efc6a6505787c60f9c71a904ea0ab10a422e505391b222b447381c1045a098a828cf0506bd413e1da83af1dd540fe10f83a5207d413633c86a0a09714642988ee8a0931df419188e0a08f3bfc1f982daa08b124c821c3a308b940e63f287e92072237a820c8d90b1e1a6a81fc8b9115e2324473903d8856117281dc8d90b32231434d5039858a40de14e88dea06b1664462877120671bd43d1503191be0a6c4a2829ea05f0a6c46f502d85ee0bc4773502b8cea1a82814cfab10b23b2c3ed8eeca04f236445790258cfe1a82811c8e71c1e384c23c50219172216280fc5db02f6235a80ec75f0ed63ba280dccdd1e06337a80cc5b70c05405e2d0869aa02b0df41af50138ee21ddc1d182aca0231e14774500f8eca1de4774500d913a239a805c629045a3d52804c8d5200f18a432150059e7a149428f9003821a400603188ce9fff21744c588589ffb18a43214ffb915a1d1442f4fe39e0a201c7f14fef91ce2264758889e9d7b08b4115822f1d7a3fba7fcce491dd53fb639d87311dd13a8602084db119d3f963968fe49fc71ad43e04ebd91ce229446b88431d7a1f744324ebd9d7a239c45288d710861d147f188d09fdf08bc115822d049e239c45288d710863fbc1258ea112ae1f8c7f68867113e3b6c41483eb07ca2524470876f11013a8647388d710863ed445288651d423bb4433889d113e3b6c3c888809d43239c45288d7108621942ec8ea10cbe18b47f2c8e7114a1cdc7f24ea191ce235c7508e9d0cb23b5444c4ff7827e164c4694ff59d4e399c7744ff391ae197c32c862d1d4e3ba27f7c24f11ce229446b884310c23fbc0e088e7114a235c421889f0fc61fa47f68829074a0faa7f8c77f1dd13fbe46b8843114a21844338fed9f6a1f5c7764feb9dd218b429a865c9fd317647764fe78a7219727f2cee90efe21a444e4fe383de21847da8fe18fae1f747764fdf845608fc7ac4fdd874a06fc1f14fdb8efe1d843d44fd99096211446b840911cd3f5e19283210f463f5637a88e09fa70e0c1c284e10bf53f46191877308b13f3e18d831711a63f3627e88e09f97172c2dc8eec9f9305b40d24fc7811e04327e2c1ad1f8706340c88eea9f833cf431f4fbf80d623827dec8d10a6a145c2a54fbb88f6239a7dcc5250a893ede23c88e69f6b235c2e8862b0cbd3ece46a85c10a4a18f27d8c8d91eb61a6a7d7c13d02823eb634d88d89f57217c4c4885c9f530a8446f4fa783da23627d2cd991b513e8e6cb8da89df33be464f4fa19df232727cfcef919353e7677c8c989f373be464b4db19b622d8a7cccdb116c13e5e6d88b5e9f2b36c45ae4f939b622d6a7c8cdb116b13cb67968af49e633cc45704f8f9e622b7a7c6cf3115b93e2e7988ada9f133cc456c4f299e522aea7c3cf2915713e167948ab69f073ca455a4f819e522aca795cf2b15513dfe7958aa69e4f3c9c5454f7d9e4e2a22791cf2314a53dee7918a509e7f3cfc51b4f799e7e28d278ecf1d144d3dde78e8a249b6f36dc50b4f759b6e285278fcf1f140d3ce679c89f49ee73ce44f94ef19de2278a7b8cef113c13c9679289b89edf3c944db4f1b9e36269a7b6cf1b13493dae6cd89909ed323944284f6791ca18e27b2c8e307ed3d8e46d827a9ec3239c1da840308f53a6674c875d1dd13d7e3d187a51d3226147744f5d919e007c47a80209eb7168c09b88d09eb31a8446c4f578052233a7aac42b031a07541094f5387023d327a8c8d51e9f16f431e4f4d85920e940e083e29e973bac216839708bd3d263ee88609e8f210c42d4f458ba6177c7764f4384d20a5a7a0c3b307723baa77ccc931df232526d8cb551dee2d5a795cf27151e3cac6d84f3b815602b446b8ee70a763bfc7744f279e463c9c79d4f2b9e4e3cac52d4f239e7e3c8c51c4f279e463c9c51e4f3f946228cc79ecf3d11a6148c29788d1012a233a79ec0990126233c29488d09e77295c5378a711cae2942791cf231e3a28a2791cf231b6e2862791cf1f1e46282278fcf391e3e27da79cc9ef13e23cce03688d309f201a44674f2d9e623cb45714f3195aa3bf456b4f2d9e5a3cac7938ad1157e2b0479b8f3114e6296452d8a47149228ec5188a33016a14f44684f319e523cb478f8f231b6e3c9c78e8ad11e6e2b4c55d8f35154e2a3479889f714123ccc50c8a2914793cde5608abf14c2248c5314f3595822afc54a892d152d3cce78f8f231b6e3c745608abf151a)) (q (ReplayFast.packedGroup 6 0x45fe8bf8d3aa41f45fc69e520d9aca359a8bdd17b1add45f68be8d7ca417462c5b75209a3162dc2903cbb9178148165dc8bc2a4072ee45e2520197be2f9a8ffcbdf17d147f65ef8beaa3f746245fb51f9a3122fe28fbd187198147d68c38cc2a3e7461467851f1a30a33ca8f7d1831a4147b68c08d34a3d745fc69f51e9a3162dca8f3d18917f547968be8d7e9e633cc457951e39aca35a28f0d17b1ae13cb67968b0ca3bf182c3028eec9f7f20447df51dd91aa46e431e85331dd1476e21583a50906117a80cc03f0096406446751d98e8a217a8ebc80d10123efc0d351d5901a20247df81a4a3a7129424f88eaa3a301ac1d681a4a39f43d410851cd91a60c4c0728112a343229c8d051cb8b8216f446780631f91472632288d4a38f170446751c58b9e16ec77651c382661d0446851c1a1fa233a8dfc5c50b82400483f51bd8fc618942fd51a98e8a07048d451bb8ca6235a8d4c8d52352234c22388d1088646ec8dc91a911a604cc223843b03c6235c2158ebd11ce098c421867f1fc946ee2e285bd0b8240040d251b991aa190c736863ca36f210c4734e518ef639428a8d08711a93b5676a8e811dd946a68d482c9128a0b14166915111c146d67398ee8a2a31d14468872d116e1dcc21d844312be111c46a8881210e206440481c1119e0fac49081e311ae45440d28f3300c646cc2cc8ebd04c546ce3d391b1a36215da8a8c16b02c63d048279150a36315ec759904aa35f1f8c3f483e29ca3202444050ff845608bc47388d7235b210c44e51a98886257c222844711aa421c467874511a246a43f4837106f20e043b988b710c222048d6881910261ffc87f8e511dd63bf4776884703c6235a8d6c1c121fa394c0c68eeaa357078c46b51a9860a00fc3b988b70e7e220484f82692116202447051a791aa18b428b8644a34b17042de85c5119e018c0d351a39fd2180a8d0c77f0f4d467e46a8645210216f47e488cea33b10ac4734f4f9e9e23528cdc72f2039459e46a862d22cd46667ec84671141465e37e88e100ca43628cac6290c89436637e90d904d223828c9c5570aba3ba28c8c8e100ce42c28c7c5c30b6a426a8c6c4bb119d3dfe79984f509fa42c44674f2b84661a1c46b4f6d91ae3bb47f486370cbd3c6e09f859d11a53cde32288d49e5323442a485471e7a3fdc4b690a89de323442c885452216148488e4f398e021bf48454f3581d23b9a790cf2114d53cb67968f319e623cd47918f3f1e3a36dc78f8f391de23c944e689c9138e3ca427188d09e533cd47918f3f1e3a36dc78f8f391de23c944e689c71e522b3455f8f7b0172291a79acf351e4e3ca45668f3714d53cd67948acf1f0e2b3479a8aa29e433c8472b8f7b14d93c867908f25139a3bc479c8f1f1b6e3c7479f8e5714993c967928f1b1ed6263c4c68f6d133e23dc4d04f299e523cac7be8a7d14f63dfc54a8929152d462e5b2911516cd46268c488d917de08bc5f6518997de439c5f6518799723bfc65d5185a30a234c674832519d54616675904919d1460e68c8f051a35460669791371a5945fe69b8f091a7145f66bd84311af145ee6b58fd91ad9441e3f29106a2f314547745177a09e3eea8a6c06b229945d626c85c10bf545ce01288fd004545c67ec88431f6d45be61186ad184945b62de85faa2d7210c42f5169a262098a8b3c5170c813f4e2de8fd2a2cb197446b516384c623628b0c8d31e6613ec854915f811e233a8aec19322ad456e31781d111ad45660b1816b209d455e1d290fca2ab191446a51539b16363a844d08911a9454647390b5225e23643438262a29f1524468514d875a06a28a5c28b11d1452632084b50c85451e32086431e7a259c801514587563baa8a1c7e5220945060e0913f874a06b2897d12f11cd44f61f38e3f07c544ee57b85db15f144e62eb88eaa1fb43f40d6513787121f9c46f513591c21bac4bc86e8a26712dc4675131845a08ac11788e711ae44be4219128a25b0a6447c8fa8a2573bc479c5129913e239a893c4d5096d449661186b71849448e61a8c3705060a3c4745121885e0832888d111221d447e18d83a508b9447629a85371dd1446e0d38937035d4466799806b221d445e420885ea22b070c31388d8a227071c1d281a8a22323844b286eea21f1bac470510d9136239a885c54711a1439e11f90e6a213163c46951078b7e441626c85faa2070f9c1f18e4b1c7e3baa880c7030f4543fe47082b112020aca87ec8ff035143ee3f487e307d5421e2e09086a1f3018c0b181a4a1ef10647ff4fd387023f4c46f50f581be039477350f38e8a3f6442f4dd5841e375410950f182ee05d47754f5b91b23d6c34f50ef83a21912876c6c90da623aa755c8e11d563abc37750eb8eba1e043d350e9846e091c46c90e78d02235a872c06b0219438e07580ed1dcd3a763d38e9d0f45438633c869ea1bf087410850dd91a6043c48b8110a1b7234c032810ea1b31bf438390d7855a238286acf4f11a9434e0c08eeaa1a3160446950cf91a213843a48544a02b0fc41389014a19b3ccc031806720ea2382865c7e31fb22182864c2af11c1431e7ec840110c1431608b88d2a187153446850c1a136423c7dd50bf8c5218bc10850bd82ca069285dc32506360c843d190b98dfa238285bc4d50bf542d647388af108619fc44f50b380c641fa858c8e10586) (ReplayFast.packedGroup 6 0x47a663d91e89ed731e48f44f71989a318a7b9cc4b18c547f66268c649e173c2c61951e7a3ce30ca901d20323f9417e82f91fca0db480c8364db7a0be41b27bbcb85173547ae5c28b9c9b632cf46d84f2d9e5a2c927c3cf2d16453df67be8f869e4f3c9c8f5512ba256299a78fcf1f14cd478e78f91e29e3b36246c74f6f933e3dba7bcc9a11edd47864cf91e0a45726848f05213a426351a8c1d1831a8947de8fb922a9e7f47dc6814f91a3ee33f28c3d18719f548ae8c38cfea42f485c67c4f1f9e3e2932791cf1f1e4544ae78f912aa3cb35dc8f2517d9aea45f278bcd5d1e2d48a66ad8f169e33356478c51ef9a2247ba905cd0f23dd47d665791f4a41332b48fa4ef999223be28f4cc8f1df13e866468fa0a43b322c7d04f9f99123e7a8c4cc871f3d3e766428f9ca437320c7ce4f9b99023e6a8fdd1fb18a947e68fc8c3ca3f747e461c4f759eea30aa8fccf75184d3c2e6098f0aa3cf30447854f15981e3c52839cc0d1e293c4e6058f12a0d330247894f11980e3c42787cc051e2141be8378f0e9e1b30047874f759eea3c32837cf75180547f65ee91fca0db2f6c8fe51ff97b247fa831cbd723fd48065ea9200a0372f4c900521f97a2487a910cbcf243d41868309220a4332f2c9104f759eea4862830cf751799480e5db9202a0bf2ed490152059766481290acbb12409481e5d79206a30b2eb4903522597564892913cba9244947ce8f99226a4472e949134f759eea488a8f9cba71eeb3dd45c451f1971a3dd67ba8b78a0cf3dd45be4db196a636c27cccb511f3141c65a78f989f2f2d347cb506b96963e5a7cacb491f293e4e5a38f94a30346047c9518b96863e4a7bacf75231546065a28f759eea2caa908cb2f1eeb3dd458851ed962a3dd67ba8afaa2ff2bfc7bacf7515d13e2e7ba8aec9f1f2b2c7c74f8d95923e32907d20f1f153e265628f8a9eeb3dd47c4520f9eea2b1a7c3caa51f0d47ae5518f869f0b2a847c24f83953e3e12906d20d1f053e0654d8f829eeb3dd47c0520d953a3dd67ba8a7e9e433dd45414f239e463c827bdcf7b1e413dd67ba8a64a3c729a47bacf75149544ae7ba8a4e9e4b3c948954fa39b263e8a8bdcd951f453dbe4c68f6ea3c3263c7b74f179e2e478278ccf1922f53c5e78b91e29e333c6490651efa3de47aa909d213241d460e8c1917ea3df47bc8f65213a42648428c1d183230147be8f7906aa427484c8385183a306419a8f7cd1723dd484e68a9212a307344c8c151f5a3ea47c28fbd1f723e5461e8c39184a42f485c90a51f5a3ea417a8fbd1f720c1461e8c3901aa42f485c83151f5a3ea336a8fbd1f719b1461e8c38cd6a42f485c66a51f5a3ea41b28fbd1f720dd461e8c39068a42f485c83951f5996e47d28fbccb523ed461e6599186a42f32c490b4f0d97fe3c328fed1fd23cd47fe8ff91f8a40348048fd521fa43e486a910d2212311486690c8bc92439488e5d192229b6336c48f44f999f3248227cbcf9724153e567ca92289f273e4c915518ba3162d047c84f8995863e227c0ca991f013c7e78f8f3e9eeb3dd47bc4f1f9e3e3c727bacf751eed3c7e78f8db69eeb3dd45028f7313963dc27b7cf6f1ed6268a960c2ff0e86237a7d2cd911f4a36346c58d891f4636544b08d92a28f451c46a51b3a366234a80cc0492031417619f905ca01708948054fd786363f5a8b0c4fd22c146fe2de91bea1ff08b487f51d59016475280acf052029438687088d8a1ef44dc87b5149a2922352843d08711a93d6e09e8f5aa103420446a5017a02e2362829c8c720a53ff67fe88d49e9b125c7a64f53891e3d4a8b9d173119d46662189198a57f3bec04452bd9dde00d295dc1df11ad4ae623a88e6a56f1a7c46c52b58d462362959c69d11b14ac614c88dea55f226447352ad8afa234a955c025119d4aa601088cea54f196446b52a58c7e2352951c66111ad4a8632f88d6a53f196c46b529d8c86235294dc64111a94a662bc88d2a52f1bb447052959e061d6a949c6e911c14a4678487f6a51f3bf42d9528d9df6144279dc0a11e754a2e78387d2a5131b0c46f52879dea0492942cf0105dd4a0e23b88e6a50311cc473527f88fa239a93ec6ef11c149ee78287c0a4f312e44674f699fb23da293bc57b11a549d62bb88d2a4e715fc4695271897e233a937c4bd119d49b608888d2a4d7035446852698a8a2342933c63d11a9499608988d2a4c7045446952618562238277fceff05b5497e08788d2a4bb152c468525b804e233a92cc01f119d3bce77984fea4af1b0446f52558d8a237a929c6bf11bd49462cc857ca49f07041d081a4a49b06a40d28191031a38dc775524b91b22314923524991a60c8486e524791b2166434f52458922490e16383e2a4831f6c430523f8dce238291ec703107948ee3ef87d91dd948e604f80a91dcd48de77f871a9e870b1401f8f42a46b208c41288eaa46720bc41688eaa36b15dc8688e951d5a46d2918c8d50a3e3d42917cf0706e610141b64ef79dee06e2916c60710021852792cf251399462e8c58b68a457462c5b55229a3162db2913cbb9177948965dc8bbea4472ee45dd522197be2f8a90fcbdf17c948765ef8be0a31346245f9521ba3122fd290cd18917e1461e8c38cbea42f461c65e5185a30a33ba90ad18519d9460e8c18d1ca427460c68f5181a30234c2908d1811a65))) (q (q (ReplayFast.packedGroup 6 0x84aa03c199167d501661b89431869500e61182771849500662b8ca918e646229ffca7d0abe29ea9fecb7f171d4ef657c93bd15ed4fee2e091a2a7f333d467b93f786660cb477353f5948e02ac52453f398d2251c63353f18f1616243d353ef9fe21e9a9f6c18f00ba06a29f5d1e109523dba9f4c8e109f64e6a9f3cc230d5e3092817d2b1128240ba7b1c8e1119e1adc7b153e598d2319c15382a511d14f8e57c8f4515ed4f8694388e8a7bf30dc1448c34a7974f2c87a926ca7bb25a430153dba44232a47879189185a31cc61f8c569e7714e479d53d9a3c212ac7b753d79c9e3baa9eace0107d94e269c483eca7a7180c4b985fea7a3016407190c4a79f1dd43b78773279b439447053cb86220c7477353c98b8616d477653838c5a4e0a9e3c0a11dcd382e0528daf1dce382c8185385808e4e129e2c8df057e0fa49c48dff1c7a3ea28e3cea1007e471c2fd53c18e7e4f029e1ca470a7229229ddcb8f2775438e2b090e2a737238437a939aa7831f9483c53bf908621829decf451e124cb29ddd22724423c3a961cf1118ba31dc90e920f18b231cc96151dfa3be083a9dcc5c9119d438e87185591e023ba29dbc7d5276b211c43053b3870e42329d8c05b00c223a29d7ccf50f1a33da9d6c0ad1dcd4eae3eb885aa7533fc480653a78ffe204c77653a58fca237a795cf2b11cd4e762f1939ca74705f495e53a19fd24e029cfc6af24a53da626c88dea5a71a2c9698f689edb239c46b884310be21847f287950fae1f7480688671ed94e669cc8ee8a73b1784776539b8d5648fa9c9c5190a624e4c82553999fe2210480653978dea1cfc3d15395a6a21cb477453938e5a4d3a76cced91dd94e4629688cea71f08b44734db39b6638e4817538d8e7e44029c5c08f238e499a9c4c3b707623baa9c3c5610ab23ba29c2c03b11d14e0e28d92a4a6db4db446c4fc19f82023c8e350038a36400a9c0c60112c617f29bfc18d04254df63fc88051fd14dee1d488e0a6e315449b852a1a54e39c4950537986e2452c95853778aa6156c4755375984609ac61253739652064c59353718aaa23aa9b7c92122c54db60e0848b22c54dae134806724b14c163f29304a2cb235431585b5253939b67369164a6d33acc77451398baa44e28b2ce6722c94d9e89b92dd235d4d9646990f524c9401680293638a3e234a9b0d04f1e8242d29afc60f0c1a3bb29aec5c511a94d6e26a84e1119e4d5c46f4eff84ca3bfa9acc745217544b689688dea6af23841629324a6ab0dc416283e8a6a71da43599236a6a33fc498c534f9fe21ea29a6d0371c22427a9a5c8e721d24ae2753cea71ebd4d2687488e6a68f4b7496f534591be0b1484f5343887a10dc1f5534184c23eb299fc491070e0b247ee50018a3e149480088d2a67b2dd48ad8b76a6770e9499cc491059244f299bcd4d1e82352a98ecc6918ce4c7436588eaa66b2be40bc8af6a66706340e68214a6630fd41369050a2970a048a54ff18f063fc2997c0b3015e3b9a996d01f21a54cae77e9098a6531f9498291aea64f065c10a532591c2019c85753238fba2162990c7d710b63b5c300531f94fa039c53d531d98d21b5c633531b986e0a3461a53198f5225fc3d250afa15e238298bcde321a54c562a78e6f231939e673d8e7925414636467918d12ca49c2974cf3325d145e62939178a62746747ac531189d61adc93c530f86de0ddc775530d8ff63bb2985cd4d2132352a848d091119d4c2642c8ecb10bd4c1e40c8880a60b0b2446f509189ae4242981c37f06ea3baa980cd4d104e352a97fc7d51dd94bf63ed8fe2a5f709c484f52f984e2414297bc46508d64aea97aceef11d14bce63486d118cd4bb66248c451ed64bb2978c83f10c14bbe164838707c54bb662f8c5b18ea31c490e92c3a31232ac65492c31f22342c905519d8cfe4672975c4eb11d54ba630981a4a5cf1a0c8ce52e58856239c84d9128a5c710ac47352e1811a025c77352df8f4a3a947af52dda12e4b6e16688dea5b323843b78701247d4b5e46884e122154b5627888ea9f373e6c65251fba3f631ba78fcc5318dd48366298c6aa41f30a461d4f759eea3102788cc29188141868308f10a43348647884f0da0c23c32911d2191e1948965c59224a3e347c4911517f9716488a8c0d18116f5462e8c58b7aa3db2c4c596521196262cca833caeb15f93e265758b029e433c847c44f819f023e228fdd1fb23f347e47bacf7520df41bc830d06123e747cc8f8d1f120ce46068c092111f1647b28a3d14711a53e2e7c5917ea3673a748d94f8b9f16483c790cf2124193c967928f1e9ef73c947bd4f239e4a3c8a964cf25259147ee79291faa3f33c948fc4f759e4a3dd2837cf2520dd41867929060a3e73c948f951f19e4a47c2833cf2520cd46067929180a4233c9490851ed9e4a47b28bfcf2522fd3e2e7928f8aa41f3c94907520d9e4a4832895cf252255478e79291e29e433c9479052d38d1a214a968c78f0ac94b3e12483faa59b0f140b852cb878a09f2793c43506513c8e7918f26a5933c8c5424f7b9ef64b22895d12b1501478e8f18a809e3f3c7c54052c99e3e2a1a790cf1f1e4147968f28d86a58f47946c24f179aaa3c5a962cd531e2d48a66aa92289e7f354c91451efa3de3522905d20b1a9147d68fa8f3ea58747d46805209a412340277ccc7b1df1) (ReplayFast.packedGroup 6 0xe8c4704db18fca1d2442c5145873645128fcc067119d4da685381a91bca505a753c3a707c5399e7338ea70f493fe66f58ff89cd349dc7349368a697413c9a55245874649129f3c6bd059a427a961c03f24d551d689b841910b151cea39947525854bb6a39947525d947dea3a91f6a42f51d490b5471a8e24f9c8fc506fa8e24f9c83751f3a8e24f9c8f94f8ba8e24f9c7c54f879f0e36c2792d3e71e493dee9f38f7aa2574f9c89551e3a7ce478a7c4d4711f113c869f38f209e473c8c7c752c9a7ce4b228fdd47127ce47ea830d47127ce41827bad47127ce3dd28fad47523e947bea3991eea0cf51c4833520ba8e6482a909d4732425460ea399182a41351d49044f91a8ea3e428c3d475230d47c6a3893e723e13c369f394711e1946069f394712301521ea388aeea90b51c45784f319e622c2aa41c0450bf541de39f90769c8317048de5417a82e0f8a819c76f20654da63d18e9d0f4e1cdc9b45045a1d2239c33f8fdf11ad3f9e7f388d6a8f7235c4218fb4a857237c355942a9d53147c94d519391a6464c9564db98dee1bec1f1547f8dea1eaa7bec065064242a2793c133027a23443a2852b269d39be89b883725b944ce7ec88431f7549c636786c711d545e6467877f0f0645e493891330a9e1acc7378ff09bb33f842fd4dcb86e23baaa3bc8e710864aba9cfc8df09b24e7a7fcce4f1ff13c6e46288ad11b2239c1168f1aa8f316f47e44f1b916e231446c8225115a239c78d91da9c43234428e8e209e3722b4473842b118a236445b8225115a239c24581c122c63c6ca3c83a5130611741a294769c43135493454778382239c2458225074a107ca3b845d1c1a234c49088d11c4223549188fb9119e456483f8dcb00ce3762a3bd0fb28ed3886473848b083e3edc7ec885d11aa234c49088d10a3e49a42fa92669bb3234c8248dd91c42052c1938f27029951f679984fd03494fa69f488cea0a709d435688dea8ef51dc7dd547991aa231446c9479116e414c467947d02720e940b282250382018c0d888ad11ce3df424588c10312422c1f58dfd077a51fc46288d9116e0e9411288ad11ce122c6dc845ea0a7231446c82251306414c78d81331f7151e645688e728f23aa48ac947b119d3aa646288d9115a239c1168ea8a5af31a436a8c669d53231446c81c1115a239c24588c1074a50dc46f90fb07d63aa4a3c935d044a260c8b184251e3604cc46892d709c24112754d479118a236445688e7116e08941d2848b0382260c46088d70462458c0f188d5027a3c6c4688fb9119e05ac0b1904f07d650dc1f390fb11be1c1427090cf24ae442c29585171d523ba472087810f560c94215845c9c83239c95c92831c8252062138eeaa08b17fc32b885c9b7322b421588e69ebb4aa47ae8db911d151e646288d9044a260c46a9479119e41147dc813320a5411646288d9044a3c6c829547b918a236446a898328f623447dc8ff728f951e646288d9116e235445688e728f20eec1de82251efa0e9424581c11306018c0d8904528f651f409c8f1b1f7251fe0c6842b031e413c22e88e91c7203f47ae547d918a23641129052a8f7231446c82250266414a822c8b7118a236411288ad23b6239a97cc37925f13ee646884d51f7151e646288d9044a51e4468813320a551e646288d9115a239c45b822528f20c842159044a8f3231446c81c1074a089445688e709162304a1b898311be0f9c38290fb09c2495c92988e10d4e414c47088e7027a3c6c09992692216399c7548ee91d321eac3c0824d08564a0aa3bcfd910b93df6094823526d93cbe0b081671dd53cb690d8f9d1bff4fcc9064dad9b5a37fc47453579bca3baa7eac3211fa94d8e113936311a94dee9bd93569f0f3cc47c38b0f1e5a2bdc4988af89e474f9c7918a97152a3cbc7be53f398fa4fcc63f547599a21d1c66954739a860e9c6a04f319e6251c6572935d15cd4f9e4e493e711be13944e353e793924f9c468804b138d4f9e4e484e3138d3cb65848f2c9efb4b247be5375a6ea4f9c46f4edb9db64432a37c2bf07d951b62709268a8d7210c8ec532f948e4cbc52454698862117aa31c813102a518aa33c8e1064242be16290aea8cb1ffc4009463a8ae2382857d0af11c1518661182751849517e7268eeaa8bb237c27184d5268a09a446750af80ca42baa2dc78d2509516616482cd0f4536d68548db524c94e2615f9388a8af0c8422c54559e5611ac8975453883a2162a28cdd11dcd45de8bb88e6a89f08245e3544d894e3dbaa25c8cf289309a492c4f459e8a1802a23c31f1dcd511636f86db24dd510e2d087a2a88311642d090baa71f210c9c7543f8b424b72a1ed13d27ae0f9aa1dc38128730b241f1543787ce25141f552dda5ba0f8a9d4c8e725424ea2a1ac06b036150ce430897d10bd50c646f9137281950be19088e0a85b01640c781a89e5743a47954f699ed217faa15c4d924a550a6189831f2471509689b9424a84f0afc9c250e586424392a12d1af26524b7696e87a2a84718cc94d5421873a507e0c881a8a83b452c8174ff39d62220c4448ff2a8371e9c4bd87a8a83344f492653dda7ba1802734d2751cd249daa0bd13d07ce0ddc9eb54158b8e504e35a927aa6ff07349bf5411a2963ea2a07d14b2259503616283a907c542361c0908ca8173cfc995cd4d1a964cac7a054098322)) (q (ReplayFast.packedGroup 6 0x5516469877b2a89563e65192db1941563645788e6ab171e843ce81ef10b244dc3f193052115562632892a4ab0f0e9c43c9468ab0b22dc3d6500391a63cf48014eff85ee0c7477f558383c6212446b5581987e462462e8c70aaff10ac10d845ea0f71d0c83d557daa4e2304abdc6fd0f4555e6099874511a155de1cd842d08b955d64569350aae71cfc46f51b7845608b48db88d6aae33c6cab7c74510b155b679984fd20fd373e6e78210aa2f3fe4a8b556b91ce38cc2139176aa2f0fac6f59516a5533d5c47c92a8aad312449945567857e23a29dac7d7276944fe88a861d227d55963f18860a99f0e94a1b4e259c4a3864a67534990c219543005341aa4e44549a05551aa9e55449a4556391ce10c446b919d108642d4a3d886110523f82ab0c491223d557e07d81a6aabb4454959555b908622bc42f5559847e43a446b868711cd555e4489318aaab16f49d2555382663ec292cc29505264962aa8c8af2a9e1a1c11f88d6a08b094c88a90451eb1553ea938255256d416e799806b00ce234c9c8905aaa9b1ff43b78880aa9723542e09266a9db23443a294ecaa9313ec92c55478c3a3d629f4c03d00924fa2aa2c4fd24e94fa69f488dea5b71c1496d50a780d6429a70bd04f22ee385c94155438842106c22c554185f60c0446f84e111a14b5627692d4aa7f04f41a3553d8382429a824d049064a234aa9dd00f24e954d679995349f1f1e8c7c792dcaa7322fc7d65537a22a06f47d65535a092042c93a553398a2501462754578746515aa98d0c5040a06a27fbc6b7119d549ea938ff711a144be215912eaa5f3b7c806552d8ade42a2a95d51911bd3c5e1d688e0a74b00fc9d2803d1d4217eaa94c8d10e6614dc92e5481a5724a0c2029480a307460ca944e6f9cde1e8a909d2131e2d48a69099228aa53484c6a84f319e622c82a42cf31163d3c8e79194849e77291c52493f51e76235aa93c13711a6166c0a388d89fef168c7fb88d8a98714c4a614e0b813a382a9e5d3cb11a546d68da88d2aa1354244695503aa06234a955d2ab119d4f9e89b93e6a6eb07b49ba4f7d9efa234a754cea911a95176270945ca8cb200ca325463902e518a8e3c049238d439611490e4a6a71cdc9a9522f876a48ba8ebc80b23ad525e2e194969f4f21b47d352e9a6ba4ba297ec5cf25f94f669ec88ceaa4b216c32b85feaa47456c10955218d6249eaa8fc73d11561f8c4218864aa3b08b42158212aa373c6c42c5519a26e1f8c7a655179c863baaa8ac6f51cc2237a9edc59127b54c36403930c9cc30e0479c4e5b9cb639848c6525798ae316492b8c50a7b707bc46854878a764a9a7c6d2c91f063e34a4388d717424fd48c28f2520363e048348f89299a30bc5988c431f26316c5bf8c77171e487491393db294d544e74f8860aa23236445790e0aa1f236445490e0a8771264a1d550baa162362a86c48322b250daa4bc8110d52525a808c7812021542e3128facaa1314b4a83c4f724e954160b288cea4871264921516fa80645bc47055038b1e147c93a55018fca237c98282c5059a2384a7fc5990ee21e8aa7ecc7f0dc631f2a7dc8d30b2249d2a7cc45107c553de46c8675256d53d68c38d0ca9e71f9442c54f19fb210c444294e8a9df23642d08faca9db168493454eb91a21384a4954e991ce43a47db54e791b2539633f92b6a027404c3b888e0a503239c7db895b2501538e1f1895b07d14ee646a8f3d011e4ee493354d9a9b2234aa70cfd90826217a92bcc4f280a483a944d28912f2495a79ac0e11e69537e442885ea9bb3e84a538ca929b746247cf93f318d95366931892721513f2e4378fcaa9af2104399885ea9ab24d430a54d39cfe3bb2a68c4310425533e6e78ee6a99b2c5c58c8b0f266a419a82dc8d30b32416aa65c74511a1532646990a9218a0c7c87a54c79e123baaa62c8d10e82168473354c38a3216649a754c18ee6234a82dc77324e947d67b58c75243a32ac6389189195247d4636921b194e47dc8f78d0b1a1a341482d9186a97f3c64a5ecd092977484c6a754b9948e028452454b79f1a521aa00cc3f2802529a9cfd2cf02e5494e929939f04ee233aa5acb290c122c9aa53ccab23ea3e44a5354b38a423ba2a58c1e322ca235a955c039001a4aaaa57d3f51e4952b62fe89710bfd52ae39687371dd14dd60f081eb11ae51ac4685403a8064dd446754a9a3ea47dca53cd0b24154e7657c939d15ed529646a85c923b93f2e46a8fcb1dd9442e7f888e69ccf49a4733910aa9471dcc2cc87a2a94318ac94e4fcb9f96527e318929ca547235c9518975253d3e3e37a8f8ea93b342c9148d09242543b62ea85d721da3fa2a4dc223239552666ab90591e7d525e3ef927a9f4f1d8ca4ac6cd25293ca69968af6a917058c0c681b0a91f234427088d50e821bd447083a3237e124c7ea8227291e522c9338525119e0194794949503923e9c84b91372105525637a88e1074623548df87410926138494e94950ca2235c0e09097226e079484154958c0617fc0e59137212d524e468851f0b2249a2a47c493291d52460e581c90bf5523e7ea822711a2523c3f287491ffe239c37a88e1074610ac22e548fa91e3f5411384590dea0e8c470548f8e0a1c0c20b908aa91723442d0948aa91b3fa42ff548b84ae235412e88d1219e147c8028fd511a5522618c90a89f1f) (ReplayFast.packedGroup 6 0x2c0458b8b371f3256845cb8f87242a480c8f38bc7263e4dcc8318f2520e63e0476490671ee245ba7bbd2111f26575c5c79227240241a48ae94a72baa3c3c90f917f26e63e368f6918aa5534aa4467558f82d60692aded0f30e8a56f498c54b7a86e0fac46f836f1b61572e334929cab9308a4ae4959b2b92572c46c831b11862364873954f2009572646090012b96147c29585172b92239c874822d11b2168495b53fd8fc655c2ae5c8c12b960c6cacd900511b218947d8516fa2de4ff292bd16f24ad558eab194b6a67b4cf4ab1916f2b1e3e328fad58f23e951ce8b7958f28e551c699e956322de51c2837d33d2ac641ba8f9d33d2ac647ca7c5d5631f153e6eac78f9a9e43558c7904f81aac63e02785d16f1e1547ee8b7933d2ac647ea907d16f241d418699e956320c13dd699e95631ee93c468b78f10a413563c90451f1aac64cf48f84f0da67a558c78651e7a2de479a8c0d563267a46028c5d33d23153e1e7c3933d1eed47ae99e8f8723d5575e99e8b7eabab45bc61655d3ab1e329a798cf3116713c8e7918b06aba33cc459d51dfa67a2e02ad0d33d170545768b78c2e9d9345bc618508fab1e32a2755d58f19554a7e7918b04ab974004ae588c10a3e14ac28b95c90856239aae4c6fd1e7a5704ae490492a4e42a27d5cc5b187e472663b91c8a08f0bd482355cb9182572aae7c3f106fa09c41d5816b20a1572eae588d92b9e04f418d9004ab9f572cae790011f553abe24388e69f571d1437e88d90a3e14ac28b8f3d1f56549c85490492b821eb44739011090e3edc7ec87e310c5531675894c49f571bf496f8faaab9f4004ae588d9127a1bf428f852b0a2e573ca9395c91d5e4a7c87590111dd21cbc3d2529f9f6e103c1d284629d5f145c29585250a3e572c46c893d03ca235cae795272b92096437e88cf20920c8407990bb0f4e3a74ae190bf0a8240447748fb725063abc7ec929f0ba217649868eab211e3b2494e508f8bb217447f4908f25224574ad091dea08f09bc82355cf8dfa3cf48b190a920925704ae785430f5a40441e99282ab9f1bf4ae087a720220f4c94155cbab96573cacd88c30b42542aae7c8c30a2e1bf42d0874525be3eaaae5c8cb2b96566c2d0950aab97572c28f852b0a2e3cf437e85a12b92573cae8825d20025322ae8c5a12a15573e4738f0107fe3ba48758fb6ab931bf4ae493eeab9b1cbc74c55cb919624f42d0950aab933a643979350ab8f291c79255c587e643d29ebc3f107e643d47738211041e074c9eb55c38f4e3a747588ee8ab833fc49f795bf8a861eb2aded0111f6d56ee1f8845eab0337946f38212a7df22c49f750db8642436a989d31311b14bb6ad388d4a94f563c6248c4518c231d490e8ef9294e4bb465495332b0156e646f902d270a40baadbc73f29e540f6241903ca1e34d7487893170c4a1802adacfef1dd156ce87392b2a1571cfc855559d9a0a4ebca6e4f299e522be28e4cc5729bb563ca6e50d980d606a2754c59911961a92796cf1f1e5944967919563267a45bcac78b0516362cd48358b81172646147bd8f83296e2c0458b8b311f262dfc5c79227240241a46178bc7263e48847928f0f1f0230b48338c4523da316c8c58c7722fe3be49118f1118ae537663994dca90b037c10854039fe2225c736502fa05e237a7c3cf3126e63e1a798cf231e622c14a0188d7290a4cd458754039e463cc489d8b04a67b4cf446a516fa2de237ca01912511c13e1e59c8f869f5f04f446c861d1f5d4f6e0d281a91bca50f2791cf232ac72b04a938abea8c323542de8ffca7fb563c46a933d170e2cc47cb8b811726461480d9069185e4bb46168f0f244247b49138f9527f944968929461119d5006ac78c5111be058c0b58eeb266e4c6ca008f3ea4b7496c6e98ee69cc34f7c89180d71dcd4dae9b588ceab4b3c6c0e084450886569446f91a91cc2558c21588e703ca235c0f788d1086223549ed862d1d52234c8e588d51f66499c46790052b3614ac80095271fe243643d24ea991aa56ac9188e5126ba17040d291f911c14f6e9ed8ea911a54f6e46a91cb2539558e3f188589cc3569446f91a9088623540e094371cc2216489b8f4d281a0f8c47092db0ede1e8ca938ebd0856458ca21956311a1398622195a511be0704a1b91a9088a23540f781e51ea6423446888d711c239843b794430f461eb4a9393db200a458c4698f4f08d646fc47391c90efe1e0c3168ee92b3a48dc35988ce9d2b3a5477454bf9b064ebc8be9187297d56c689b87e3281956be824876f26f556b675e88d4aa7b019ca9e551b8e7e546aad5c8d50a3e499aad4c8fd24c9569e316929aab4b459c3f2842b11ce1cfc7ff55a3aa4e16648b1556391ce22bc0f1956311a953aea4c92c6a2cf086c78d81ef03ca235c49e916729d553167528ee8ab43181c8ae51299dc63b84894516791a207048b384e1291e470c46a95a10a564014824831b298a1d048b187ad045a442aad0c8d5237e499aa75c1ef11aa53ac469559f87520b1c9b4559da1fa07e48b1559b844e04f418d9004ab33088c09e83192009565e67a901119ed523691d948cab2b3e5cac9d373166150166248c5f18c2313ca028c42a9370704a4d5589a7a61794ac454bd9f22461c68594bca387549c8e1559187fe3eda819c7412065470e09e91c31ccd53ae468874129d5)))) (q (q (q (ReplayFast.packedGroup 6 0x42c29b4c8c511b1515ea2b93690a4a233ca73851f1e7a436c47083211efa0e8c857948f11bd436e1139368a8af23049b494e711c2126c0e083a9211a459c46f5369a6d2236487394e711c2147c79e94572a9e4392a2bc8c511b14da6a7388e126d208a4246841f28ad4da69b490db116a23642d0950aa6d3087429288cf29ce238428f852b0a2e3cf49b48321074642bc8b388dea6d3233c47088d911724da47be848d1f621874acf5369a22a54e2acfc8e107520194acf90a726d205ac96d874524a64124a2150dba9ce23841118525119e0eb479e851f21ca04cca9390db091e0c84acc80650a56145c8e188bb22ce237c1349047232e4324713919b2b821e8c3d391a92022118c2078fb6a337233c80e919b1e02399c022925aabc744543129162a387126c1d481c1211a459c46f559191ce10acac8548f8266523c27091c2ab7b56f446c50afa15e2382929c8e121b243e42d0806526d242349ad92db11be1d0492995e32b35494e4709137261e494c72a90c8ab37239c4598ff12b3556f62d09094aa7354e446c559ba5b60b143d2874111bd567e24c959ea00b5504a2e54e7a9ce4014acd893b2b7a08b447355bd91ae22b4a35559ba9ce089cacd95270b42124c0e091629beb37d48e7559ba9ce145c295959b2b7a56fc11688e6ab7b145c295959b2b7e239c21594e70a2e14acacd900509263c6cade4f79abaa31147bc55bdab7e56f2802d4e70382401289ad27122694016a739005049a40caae6ce47206d40ce80295272b36539c29585172066545478d95ccab7f1d14aba55c9abae4eee9dd95d4a067539c80290332b92124c1138525119e3cf447381e522ce237c1c095bf2bea518446b55bf8702239c2498227085656fc6f7958101e24aa46f98df12a3956fe47395bf1e4e118a802d03329ce089c8024df5839e3b9a793c3f1210940cea7381c1206556fe473839f072e5792819d04929ce145c81995bf1e4e239aae2cc7318da462490d908f1f5f574ca4ecf91230e5272adfd4e7206603cc11381e511ae09348df842b217e4a72793d527115a3c9a6f7c20f1bde08427e9c8b326a140cea73822720660794249916329ce08b447385170a563fc446b94e71e561d14456947b108651dc87f8edf1fc22192819d0332b365724a738493044e1494467852b0a2e16847e983a52a2a56fc4738faf2b1d3f4ea73825129ce089cae4849303ca235cacd8fd320660c7c2958517074a0f8c96d95bf11ce55fca3095c4ab7f168445995cca0674124acd95c929ce124c113852b0a2e115c819916322ce237c1c083e325b656fc11688e6ab7f229cae68ff12b7d40ce22b90492b365724a7384930b4222fc81988df07021d14a1f559bab36539e295851711b2539c2488df4a9cf539c89b88d90a2e57cc2d088c525120e04ab84ea3a22a3eb2944c8df0e82138437a931925123a8c7af4faf8702237c1bb88e71f5e43e422e845f209e4124206927f202251faaf9d4e72be61494467831b0442447c7ad8063074a116471a95f92aee3bac98783711b62237a7add11f11b218742d08faca23f447c47388af11b1447eaf982210856447aafcc163031a446aa73c5170a56572446c94e71bea08842d08525119e0e94afc8fad222a3d6c1f188e725b65732afcc8c511b150f678795d5188a57daae2c3f111ce10ac2de929d22b6084c8e78f611f8537d62d08483119a239c3a29350ab9b3fc49a895cd0f4d51fe3a0947e9f2b575c7ca937323d9400687a9000a9cf57cc46c8525119e147c79e831b0922539c1d2822108ba16847d688d9222a187487e80630406497aa73c8c511b13d6e88a861d2b1d52de03190bc9ef33184afb522b919e48ac7bc800f002223a2afbcf1118ba495ca6ecc771df2537295ac97725694d3e9858f3ea003473c6f7820eabe7236429585172be6239c45490010ede16843a2934ea003400446c95f311ce22a4ae48525119e0c6c24895f700c608a41d290052682493471f94b6a0032364af988e7115214ac28b90010ede16843a2934ea0032364af988e71152572429288cf0a3e3cf418d84910442400403183a5200a168492f813b02564d047ad94e721fa0694a1c83eb07c6439c46b8dbb1bea07fc101816b11be0b04aef84631ff236c447495c5081602c495d500191b20c6caf988e71152088480055f391b257cc89b943d0b4222fc81988df07021d14810543dabe6572446c8525119e0c6c11490050b4250f445c9340a87b236424195f70452018c1d2831b034a43f487c8e3722b250f4a67833d11be22e46d892b71f5e439c231840d08fd57de89b8fd30e8a4082af9d5c90906236429288cf0b4222fc7d69115044257ccafac3a52b1d57ce46c85a1117e18747d6558f80c6563caf150bd837e42f2af8d21b2ba553aea759152abdf46149038ba1171e44ecaeb906724223e4aaf6d06922b94d7e594935f164d54e62d095389e6b29f479a8a7aa393236445f9016a8e751cc788953318ba4722af5cf932bad57a67878c572baa30faaf3cf251f01527e2da949e9def0ef477b55e5a2ee0ff477555e3a1f24212af0cf0f2ba93ebe87e90f91ca64c3a7e9c61d1fa5497e92f90c4abbf3f0caef81632235497e495925ea003147c79e90011f5e42a2aefcfc31dd60e640d455dd81b24312aedd15b239d57665c38f7b1f06558c7918b1b2ba2) (ReplayFast.packedGroup 6 0x3e0458d8f89299a2cd4aca8b311f32477cad08b9923d63d9c88a86250c3a186c3118d57167e120c2488f931e3a3414aeb92c7172a481490191e71d3244dc3ee85eb0bee2be483391ed23162e4490391ff20e63b247b88df52bde3d6c01f88cf0a3614cc7f8911725e62e1c73591ed23162cc47c995d717224894900906922ba312462f8c75243a3aac7bb95309cd72e84421916528ee403476f8fe0abdf2364b00849517fa2cfc6829373263e4b2454b8f832ac6298c46893f51e4a3e047c494cd16623e4caeb8f3d2b6e237c11091cd1be22c3c83391ed23162e446fa92b70b1a439447083a5239631449d78c7d20f60bdc178902d10be556ca6490f526ca073c4208ba11e66018c21c8449119e2e1c8ee85332bde1dfc979820d2bb239acacd819b1e7e1bcc828930b04e6584a6fad601092a4dcc798931f25922a5c7c195631e463cf4adb88df1be22c3c58d8b351f32568453188d127ea3c947c08f89299a56548ef8b9923d62cc47c995d7172a481490191e718a2481c8ff90731d923dc49d790e518fa2384aac86790cfe37d45e38ba11eb6406c913803f20d24884467915d1e1e146c2998c492baa445c62f92f318ea529c90e8f3f1d5635345c391f09d334dcc98f92c9152e3e0cab18f3d11b256dc46f82211be2298c46893f51e4a3e047c494cd1662187459f8f932bae18946ab90e511c20e9488a91cb0c46186c62893af10b2218474b907b0e5a3f6441f88431eb62e84750803f0bfe233c28d8ff1222e3a64979916f256e16343cd891d253a456c73f96111db63bb478286b51cbe3ccc88990c5032207dcacc4edb90e63b6a8b7d0e518fa2ff49b98f31263e4b2454b8f832ac63c8c6f88b0f16362cd47cc95a114c623449fa8f251f023e24a66959523be2e648f58b95240a480c8f3918523fe41cc7648f7111b219e44478bc71a9a406c79f906922ba529caea8f0f2442489c5c38b8e9ecf580424a93731e624c7c9648a971f06558c7918f3d11b256dc46f8df1161e2c6c59a8f992b4247ac53188d127ea3c947c08f89299a56548ef8b9918a24ebc8728c7d11c235cc5fe917b1f5a409c7ac8fdf0b1a2e8433c8df5242a2f1c7ad920320c63a848e3803f23ce41cc3f187d70fba233c7648d570a3614cc2e08f71090612447f891172b82180c78e8d0525e61d74963929d1cfe4c2c7768f671e7e21cc366863b22de4a549688f8b01ce158c73191e09cd74cac9de8e6a9beb08848e682f705e24d9421c8df4a89b529ca98cf3f23e23532af7d3731e624c7c9648a971f06558c7918f251f023e2458e8b371f325684aca91df17322e4c9028b3f2bde47fc8398ec916623e4caeb8b8f244e4804834915d1892317c7c3920323ce47f468293af1e7a54c403188cf0a363fc47748e9910ea4bcc3d6910d18ea1bcc90e8eab23e23ddc8338f8b15f22bdc8f085dd289a23aa8f8cf3f1a964c2c41493d927c647c4786921f1e1e57546228f1118b6315cae24e6b9cd63cfa88bcee92956445a931d2651216498ab09d1d324dd3ebea6d920f211e3cb47d7560d91a23cf4b06561191c22344b05885910c241ec3cd883f1eb600fc46791110d9a504c776560fa586233a97cc16b25f1583683d873f295649ac46f851b007e233a72fce5f11c1582e7ff91b92955397e94b926f1cbe49c2b04c4b1096648fab03cfc32c0e3baaa0ac7dd10225052aeec1272bb9581e2198212ac0b3a847ad4e6b978e3e1c79890712b422e5c83691e725923e0cab18f2316362cd483591df1726481483190731d92461480d906922ba31248fe8b01162e2cc47c995d7171e489c9108f0f2baa31146308c5b18ee3be4afd91251eea39acacb537d90124df4a2588e0ab3f3e04acf544b8c024e042fe935d119e3a84032944aac073d6c46b5355a6aa3f0aafad01d2b5e57d2affd1650b6a235c94e95ff1eb5580624188e6abff39fc80c52d3a5a61a22afec2c521ad57ee90e8fa127e631c2abbc5330a365312a54cf5b1d4217fa7baceab28e23dd462c8c7329b63cb484795d32951512601f94489eb7234448e926aa23f21ac440547f81e2083a7afc76f0dfa510a981c8e118fe4f94a5350d99f06558a735ce6b23c1375e6eb9484abcf579c833553791be0124190806b21ba039407180df205a54dc1d6806b11be43648e8942126054a2659895eb171d4e4e2ba856d1fb64e4aa0ecdf111ad5146a2891cea60705840b38fc303164c0ca0e5409885a5022af9d52702664ada8a6c22922993c9e11094c8a6d73cf49ae896726d55476824876f29b201ac4704e5591ce3fc472a4df183ce23426f9c8d90cfe4adaafac51b119d40ce7ea959a9cab239c88692af10d22134774559ba0920c6c3d6525b8a3214c42ba8e679fe2506a983c76f260d55ce89b83872ae64082ae0d15b25394ec69d888e901c643728cdc2f305f243d2a61c773298543269fc8efb2b2d55ae715956aa32f08f46fa51c381f60832accc8d711a249ac95d8ea1265a17fa929c0632bf1523ea479222ab3f419ca47cf8d22fd4ffeab18f831f0a2a5c9ff8f24a313462484750db9f02419aa2bd3dd0bb207a446b536383e223429b4c1e911a1539e79e851f29ce238429288cf00ca4da49b19457064242a4abc83a3215e237c78d87e510b14da6a2b8525119e539c470936906420e8c8578db111bd42c647080650632)) (q (ReplayFast.packedGroup 6 0x23627bccc491e1e47f47bc5355815a49aa79dd125294e4bcc79d519ba336431291ccf5b2692235ab05c75d0ed23ba2b00d60129ce23527bbcf711eed3bfe1e783c70349571e9648f832ac62c047c48af71f020774ae355f598fa565696b94a69d33355c79f525b8ffa204477654c391b218747ac550f9d42136484f4edd8c3a554a978ceed1fc24bc2a66c21d01c6063c10a4f678fca1cfc43256018926108c46a96011ece533421d844d11b2125411088d11e7a3b742b6852d1f5a543c95b88cf222a55648e584912b82437ca61925b01ea3a62a66c8d911ae19fc4218e6d2ab6120c7f24edd9ece2364b0084951dba235c33f8843204e556ca3d88611d2e3f842f5848310ce4ea276ec8d91ece2a5c21d844b089e1134b008495044245ec4688edd2a4e04d409881272be63ec4aa893412a1e18748e595b72b82120ca9b88df21be4dfca428f1d01ca039c078902d034a37ccb008495263e4b247c195631e46298c46893f51e4a3e047c48b1d299a2cdcaca91df11b2187459f937316623e4caeb8b952b6e237c0c7818b224631449d7950b1aae543c5e38d052ba23e64ad091eb173235cc5fe8ba1242a480c8f3906320e63b247b88c4718be461480d906922ba310c62d8c772bf63aacafa91370fba17e42f593c5161e2be49c2906723da462c5c38b91224a45fc9129223243e483c78795d5187e315c63994db1e5a423cae98f91230e342c684922923ca45f478c94bb1a964cac1e68e3d213d57d6ae08f3d10c23f644208885112257d43d388811dfe238436c92952c153bfe96d8eff0dc248e486b92bb04ce3fe49aa4edd91b23d9c2279601092a08844688f3d239a499485480df01ce3ccc24895b711be37c48168f5b1d4200fc467851b0a66170488b8ff110d21d7c94a88811dba439447086c70db21b6ca2287a70b4a16348f8861b1cbe474c7f085fea3e323647ac86030d06397a7b3cf6711a957a691095e89ecf2364b008495044223447b39527026a04c409391f127da15d4081852d0a3214c47d6939324b64d044678ff10c3a41ec46f803f0f4e256488992db034a063c0c5816b26f23f0a8f8cdf311ad4fb65fe9601092a3d9ca9390e1178e4c7c9648a971f06558c7918a6311a24fd47928f811f122c74ae894cd166e3e64ad091eb2b2a477c5cc906d23ce04d409381311b0235cc46c822122f657cc7d895512682542c6f9861d1aae2e8459f848312b248549b98f1d2396418c59892c720e63e4c76495d7172a461480d906922ba31248fe95c12b6e237c6288c5f2a6e063c0c591231886316c63b93ed1df244dc3ee85eb0bf22be4587906723da462c5c8922724423c3caea8c3f18ae567479f8d4d1a964cac44783cd0782217c9c28e9720f6427c1338e39170e238463e91f0a7db23447b3813111b204d4b00849517fa3604a9390e12be63ec49a0861d2a16355c6f98ba109062564adb88df024e0884aa891cb2b8254dc0c7818b22462f1c98f92c9152e3e0cab18f2314c64fd47928f811f122c74ae894cd166e3e64ad0959523be2e6490a906320e63b2459f937316623e4caeb8b95230a406c834915d1892314462f91eb20da479c8fe8d7322f63c7496393af1a0a21844478d4d1e7e4fb4782942118fa47a45c3933caa6f444c0788214a8432f1c98f92c9152e3e0cab18f2327ea3c947c08f89163a5744a668b371f325684aca91df1732485483190731d922cfc9b98b311f26575c5ca9185203641a48ae8c4918a2317c8f5906d23ce47f4110806b284254dc7948b0f170e44929f6c8d114c6580424a8f670262049c09a8d052a4e43845e393af11b24d04a858df31f6218744ac931f25922a5c7c195631e464fd47928f811f122c74a668b372b2a477c59f937316623e4caeb8b9517fa57447cc95a123d62e6483691e71742485483190731d92461480d906922ba31248fe8d812be6355c24195b718a2317c4308d7322f63c74963888f1a9a3cfc9f691d118fa2e1c5fe931f25923e0cab18f2314c623449fa8f251f023e2458e95d1299a2cdc7cc95a123d656548ef8b9920da479c90a906320e63b2459f937316623e4caeb8b95230a406c834915d189247f411091cb026a4ebc6828b8f244e488478795d5294e4bccb0551d1978e4c7c9648a971f06558c79193f51e4a3e047c48b1d2ba2533459b8f992b4256548ef8b99242a418c8398ec9167e4dcc5988f932bae2e548c2901b20d245746248c5118be47ac83691e723fa0884190806b23a249248a6953704062c3c5c3845b224a38ec9de53ed98a2237c9b98b3f152e2ff4110931f11c231fc9f6914d23d22e1c0c59123267947c66248c4518c247a478e92c711a204d49d78d050e7e1cb446f8c5118b631dcafd91f125e63ba428d88cf00c643f40d28191280147c66248c4518c2316c63b95fb1d562cfc98f92c91f06558c53188d127ea3c947c08f89299a4dcc5988f932bae2e3c9138f1d258e04d49d78d05294e3cfc6a6932b25f247c40f38b0e9ecf580424a88d11e7a3d9c2b6852d1be6233c46b84912726496c74cd07b11be00fc7ad4f6791b2580424a8f6711ae556c33f902710863a5ca3d88611cda445c7f085eb10e6120c9d44f6791b2580424a95b718a2237c79e90e511c24ebc63e93731e624c7c9648a971f06558c7918d811ae62ff48bd8a6311a24fd46f88f25161e) (ReplayFast.packedGroup 6 0x1684ab88745106a1e8a6d7c8d100923d6a753c229074e22dcadb88df279e3a9c704874728ea114c84481bf25ba58642cc88d105e24d92844d1d7037a4222753d3cf074e22dc75381bd08a64224b0c81eb11a14226404908923a9376e80388d69d4f4f3c1d388d5116e56dc46f845323ae06fcab994b7286e3a9cb0c88cf1bfa0b2c46880491eb649ac46b962100b221e42208ddb1b5e06b471d816126c136be0c5818d11d24d846d78e392061376e6ed8de124ca42fc296929aac435884a6c52eda956146c97651d7a3ae2024844d089279950767ba94ef283956b6ad69162ac4718a494d5621a1120692a50c8490c5a3ba2882d11511aa018c0cb88cf234a44128e2c3a711aa079ca5b88d7119e211c8e294a124b5587e03188cf1e664f3c9cd561d919e1ff492d91c51d0649baa44c5992911586e8a390a9032e548a977c1bf25dd475e8ea91d7222a065c81d90a8ac331d14a3a943eac2f1f8c8e35615a33a4aca82ec8a9204951fe7e1947ea4ff239c8278eeb22ee49fc1cc905ca91b1ff4408948cab8b38bcae24e639ef63c947c28b01162e2cc4af58b8f244e4884af08c3f18ae31b478f92f3241e3ba491193eb1cc53e8e00988e8a8271734a094f77a97a3ddaa75d4eb1f45454e8a98fa29e3b3c747d14ef78376062c77b55c587323f12786c3ed126e0f92731d17f20ce3e32993d327218950461b89410a5a341ec42c517ba9e6237a7d1cfa3092a45eaacccb352ba13b6e5808f229f57311c80d922118be57b4af091e918863eaab08c801102a3fa2857c8e1074642baa32d0490ede1162a31d46328ca3bb2a62c0f3087e084274dce9b298945be1d28462ac2703641989286a75b0b241a354b9948e2924a5c93ac9b77016408c8dbb222554c646c8599256d53a670c8e1f29d146b61d291aca933355c94f95d5172e48545e39063297a2cd48358b93230a406caf68c4918be3dec98f8f251f0a2c0458b8b312bd62e3c91392212bc2311462d8c77243a57ec86d91ed231645fc911949924363c648be91e4a35b51a48ed91ad11cd3cee96188dea0d33edc7229282a0e74124190910e9e1f445481d55d7ab6e237a82ac31320a9495e30e8fac9e233c4492b4e0b8c4a3eb2a75d4eb11cd3e3e26a84e1119e42bc46f5179a2f24c62ab1c4d31cd5477e46f8c5127be483c78f4f9d80c64be490b4e659cca443aad9c22b2b65537ea6f8f58ab43568446c4dffabe237fc7ce520991c231f498e9208ab43187480b515da7ee3bec8084ec9a70a49aa847cf41209e3952ac2d2db059256126e5c3791b953aae9c2907191d236ac9354f998fca56c446f55d3a8764b7272ec8cf1cba1454aba51ef80d60ea49ed52179f86446aa24d449119d48268c48c6d1f2257c4a7ad4f524113e6e7cd9216a41348248f7520ba412482a7cecf9d2ba55746ae88f989e633cc483855d5aba241c2791cf2316393e267918b1aa53f4a7c58d4f219e423e227c0cf811f11419e7909066a0c34184aea5219a43257527d0cfa11d553e7e7cf908e9e2b3c547644f139e2645727cccf992b4141c683895a09f2f3e5c8ef506ba0d6477a7c2cf852ac554763b9951ca7634ec44695101a2023e3aaf2c4892bc95206a4088e6ac1b1d14b064e179c2e239a6d5cdab1c153dd67ba88d89beb37d44685489a912234a7afc8c31ebd508627a9420abbb5774469549fa93e2352801c5192005551eaa388d8aaff121cabf556184525582a41c04329053e4e9ae816ea29f453c46852f987424be2931d26311a5497e92f88d2aa9f439caa750e5a1ca234a9a9c53326a548be0bb922e9f072f1c98f92c91f06558c5808b1716623e4caeb8b8f244e488478795d5253e2c6cae88b351f3256845cb921520c641cc764906b23be2e4c8c2901b20d245746248c5f1f0e36dc8f38f711e7539ae2778ef29fcb3ad4a554f6d91ce235c33f8f6d2566210caad88611fca17ac9504f758cea3d62afdcbc71e6241c4ad08b97263e4b247c195631e462c0458e8b3520d6477c5c9920520c641cc7648b1716623e4caeb8b8f240e406c834915d1892317c91392211e1e57546228c5b18ee57ec7c3906d23ce3dc48f491251eea4facacb55ef91be31449ef8faaa7db2e3c58b93eca5d7391c7e155c99cea4632acecf871e6241c4ad08b9720da479c7918b1b166a41ac8ef8b93240a418c8398ec9230a406c834915d189247f462f91e91c5e4c6c7948c431602316c58b8c772b3a2cc462b8f932b9230faa26cc4918be311462d8c772bf63aaca264e5d8e8a3972afec8e100d60ea4afe54c7a98e3f8272ec8cf0a9e463498c8e5d0f161e1c97591789beb1d14934540191a2453c93487392239474662f940518a14f1ea938133256552260359488a6ab4d549e353f39fe254ba9aac8d105e24d52a3bc73f10b554be47388432a5e51da9d5c83f275556569858eed2b2a3cfa7afc7451ebd487690e8eaaa97b41cc76450c3988a30fc6238c6118b6537662b94dca7d74fac467514fa29e25bc8614f2d98e6536ea6d8f2d29793be6a93813324b9478e33f86a49caf436c8f6512ba256395c8f151e9a3d23be49f98c74a8433ccc27d924911c14f0e9e18ee9148e14ec5245379a956217a812d02511b14e4e137909ea7db2cc4af5521b9e22495c62e8c7318da536c90d94bda11e574ca5e509591b2168484a51f1a04a))) (q (q (ReplayFast.packedGroup 6 0x22e446a8d73167e4124993907b285e3b1ca1b822906420c6ca2491cb11c231f45e391b910224c7c9b994ab2c064bcc9068fe11dae496a91cc06b249a5032763c8b911aa44540e095ff1d8e3d62a17c7fd285d3b1e46896031fc23b1c8e39238a64f41241d388d111722354810885f1bb63f642da916524ce235c10e95ff284a46bc2b695851d4a111499391dd119e018c01f94c92c370bc47ad53278f021dfc7db823d11cd57fe46a949f0b6a4a748ad821d11a222e488a95ff05ee0bc487a9326a11353a4935546f91d20eeca3752d191a222e49be87e325a14bfe11492ff1e1e23441d388b9211206fc9d988e10ffa586c83d8daf238a235cb108860ac371ff446888b9238a217a97fc22911a222e497f907b2c36217a97fcf0f25fe0e9c0df93b311c21ff446888b91b5e235c8e288612c4345947f052ff90120c8447054a1917256da787c8df117256da7f2d3cf25dd586e19088e10ffa4712801d0a90ef64bbe44083a50862118a83ed0a72c3e41f2ab9d57325dd4cfe46c8ebd22c54bbe46c8223038256b6ad688d8aae722dcadb88df11aa55cc97794e724ce1d1481085f32a324722977c8d5116e4bbc22984412ae656dc46f933f26d608a49e7888108a2400cb0d943923964ce4a3a924d23721e747f29118a67f55cc45b95b711be4cfc45b95b711be55cc46882fd03d64bbc787514980c6233c79988e111aa220488c923f1d6a3b8c35a86b32292528431592ff10c13c3e6d788d70452235422993cf1102114478788e10dfa06fcb108f3300c6446491f88cf1d6a1acc6f09148a5df55cc46a88b72b6e237c1d392ef29ce3ecc933929b119e39ec858925b0fae55c2977c229116e56dc46f957325de234417e937d05920e9c46a94492912238440887fd2c064454a1c91cb227a51d471a929d1f861e7c3cb88790882548c87390ff256d52268f79489222a07047d652ef874e235497787f90636475ca73874524ce4a6c73d9028a3af0e9c97788d103d608748eb557391aa22dcab994e72ae2499c2f991bf29dd55ce46a88b72ae6114c22095b711be234411493cf1d4e2204704874705e2114480190212c3646bca8093649d4f235445b95b711be3a9cab9844126d6355c2298c511ae62cfc9e7888108a2451c4708c7d20062f1c98f93732c3650dc8e59267253a46e48ad91bb1b7653e4a5592f310da21a447383bd07764834852941591ae4ed47768f05282a413c87c88cea14b23447ad823d270a0364108520d9d7e4f8c90654f9a042217ca7c8e9aa37746e494e926711a257fc74d94ab10da3f8443091c70c023d6c8dd4e9ba042217c8d793671fc2561474d90a4ac3744540e090452076586aa7cc8d122ca16d4aff88d724ce44547ad91af007e53e4ac25003a93e400c43788711fc252ac42c5147a3de451c872536b91a223543f1862510c221648e387471eb6235c42188e726d6238437e883d077e44cc87382511eb14dae46a91c726d6194ca2555738452235445b95b711be55cca73874524ce4a6c73d8ddaaae722dcadb88df1d4e51241d388d511a255cc704874705e240846ed90f50b6a4a748ad9327235e54042299364a9f355dc4675327a22a0704822903b264d55ce753957311c220443fe93e31012355c63e88d1116e56dc46f944926e64c7c5e393cf074e23546288d73167e53e4b019115286e472c8dc94ab25e648347f08eed1daf21849da8ed72952235a906c7372372565ca55929d222a2e1c7c38f31172e41b4587929f166a41ac5c9920520c63c2c53188d1259234148b28e7f11ae2e847ad93f5230a3a8401f8f25203617fc46793d91f0a3c5442a91af26ce421c79090671ee20a4454b8b1724223dac61a906f230257ac623920f1722317c906922718ea488490e90611e263114a398f1118b631cc63691892be23e448c38f9b1a163424683922923063c648be91e51e3a454c1df886923421dfc34788a2ac072344aff8fe11dda471c9da9602abff57fc46854f99d4e55cc47088110ffa4f8c4048c7d14c6234445b95b711be51249b993cf074e2c3c68288d518a22e1c6b98b3f28ea217c6ed91650b6a235c5d09267253a46e47ad93f51cfe3a0c750803f20325114467911518d24d4c84394f9268e565c54b95850d2e3fc45fe88e722a64164a4c557391a222dcadb88df00d655cc704874705e2408487a95b1218a451e88a81c1207555ce45b95b711be3a9c9be91ef222a070481d90e4a3df0b14a068e3523dd4df646888d50fc618949be93cda38e580aa24d49f1bb61d143a394489bb70e9c984925b11c2519c8729151119d512646888d5293e0e9ca2488e10ffa496c7f093b510c2235c76b8f5b1d42471c2ff91152395512646888d500d643948a888cf289200fc9ae8f5b1bb53a9e1148ea6a6d74a6c9b5929c9d4f235445b8ea708a656dc46f93cf110211449e681bf2ae652dc9d994f92c32588446788e125b63ccc8889353247e3ad48a48de11be2235a6f0c62d29424de29e6c8b72b6e237c7538453279e11449e68de11e1e451c46888e11c121d1c17886fd29464d929e6c1bd2c4201ac0f588e11ebe23428a3c8d5279e22046f08daf11ae3c3c47086fd228e06fcb108f3300c6446491f88cf1d6a452431694aaa28f23549e78881294642a48a391190c563b8c8144f0f80d643947879620a007400ca114de1a9de) (ReplayFast.packedGroup 6 0x529c63095f725ae488c9ce959ea12b0874855525fa4da497c18792e0a7975354a9150659cda4192848c8cf0b9213ec8485541a58255049345021843a40849e554d1917a2354a6886252aa62344a73926729a2549c84a536b90da2202a68d4d126d655cc45e93fd04be542a9b5c8bd27fa542c0f788d511a2539c93393fd212b235445e91bf2a154ff610e93fd2c02235484a92669ebf08a422790a8a7fb1684a68822927f94086048831d29b1447e31585bb22a942ae0d283a1242d4f2e9e590f50116431284ac3e107aa472aadec16302d63baa7f2c8e10ec63f9444054d191aa16f4a68825d117a202cade94d1212a42ac114911f20420c6c19088e1088a3d7c9b58ffd11ad408681090ab04523abc8545021a12a202c31088bd1d5240847ba86149d5f22f440590950c423ccc035861511c24c1c337929ca23f4f3c88f8eaea1573cf49335095a9a2097484a94d111aa3af445e822910161884a8e8881086242ac97790218ae6499a977c8d529aa548c94e50ab917a2354ade880b212a1884a8e88810862534475e90ab11be08a48e692ef2bfe42a4862831b0642115c06f88e11ebe2344816825b03d646eaaffc881086257fc46a50959e7a499a7bac8d50cca19b432385751101534646a95bd0c4222f47d894d11eea235c855909511be2344b0b93b91eb61d1c3f19020a9a322f431095bd11aa3d648738fb11f5a08a440594d12156425446f88d127725474440843125de537cb0b9089299257fe91e95fea113408c844523d81f60684107536ba156237c6f8936aabff220421894d90342548c94e54df9eb23eb4a6f88870f361f8c41e52ef91aa5804227864729b20684a9154d191aa15b4a68915b0c8d53462b7857129aa534444055bd8c4222f446a95bd0b7a4bbc46881ef03d23d6446b929d0c921f8c30052ef91aa16f4a739266ab7b56f40f888d0ab7b07b4ade537d81ca49b29b1c64b11ad572eae58f589fd73fac46b51d5a1ca582283dc20f127208329fec8d127fa3cf4047954b119d4ff646a88d1117a55cc3f193fd20f647549b1937d0c4a471c7ad926b03de107c46b8f5925de3dd433f90e7209222042188313063e53a28eac7e327fa1cfc46f53fda7fa235446888bd2ae621948ea830326c618948e38f5b03de235c7ac86550c020e948e551d58c4a55cc9fe88df23aa22f446895ff247a0c6c381933f11c250ac4678063083e400a99fc06b214e4d7499f9266a47b22f443293cf0e0648f483e88810f5a528c768935d1dbe3a9475890e5253a46e49ee8ee911c239fca908eecabff55cc0f888d0a3ab475440488e10c4a01ac9ae926711a20c8499f53fd91a255cc9fe907b0e7e237c9b1937d2bfe107c97753fda22a235446888bd2ae64ff494d910511be0c0c3f18865238e3d6c46b81ef0c9a3d62882c8bd208a44543f0886507ae07041e981bf1eb23eb42cc9104a7fb235445e9045222a2344ab983d703820f4c0df8f591f5a15b43f18865220a237c18193cf238e4df47ad888111ae10c489951059fb2441438190a920920c6c3d68891088a3eea99fc8bd215215b40f78facaae72354ab988d90446070499f5573aae64ff445c85a12ae21d1489b95ad11be53bca0688e10ede51641d283e2a9df44540e094eeab5b1d1445c94f2a7fb4ff4ab9c8d52ae63cf4468808f24ce17044675573aae6236411181c12b5955ceab988b925fe42eca4d8db111be3ecc467806326f608a4801549b91aa4bfca73949b0e8a40842f99266a9374bfc46a94e724ce23541d3949b239142ee97f88b920920c6c19084570b4255c43a288e10f4642ec89b94f11e724454a7754f19172408489b943ea5ff55cc97f94f104524bbe45c93cf25dd53c646894f120f64bfc78788b911aa35cc59f9049063636bc44082290642115c22295b711c231f49b58c511aae57fc8e594cf253a46e48dd94ab263e21b4438886925e62f1c473937322b60eec1de920d282a08f4a6690a4abff22e446a904906420c4c222831f04522204468907b222a41140e095ff1eb23eb43cd941d24d63d6c46b8f7520ba53a2a0ec03f238e233c7f08ee3222136be46894f120f63c3c02481eb1b5e235c93592ff11722354824888104520c8422b831f088a0c4c39b941d22920e1ca5b8fdd119e4b6c8888eb525d9452647088d5117208a444086fd229206949ae8165253a233c6f08fe59d6a4442a0ec8b9222a41147ac941d23e253a6a749450a9e34bfc45c95732042217ca788fe50fc644dc45c88d520922204114845726ce472cacd9267110655dc473958f119d53c697f88b92ae653c47f2c2291fc953c678792ff11aa4084aff8fe1117244540e08f591f5a06ec822885f1fb255cc8248881045211142cc94df29e221bc7dd88e71c020ed49e88ec911ae193494e935d1f3b17047ce88ce9d930c4c18f88d12852465c70783311d914bfe78788d111722354ab983a725fe4b446ed907b1d8e08a4ac3887f08c6472c8d4929d237210aca5588e71eda1dfc7ad8ea1007e233c8439263215243940738fbf11c23e9c94a92f11d065112763c8d120f644540e08ec720761ff487288e09bb73c3c96883a711722354ab990212612376cad891af11c254044c0925b2b0a16d493391b9043a536403188cf08c614cc215910a9bb722e4aff8ddaa5a33c3c97f92d11aae528462883a711a2)) (q (ReplayFast.packedGroup 6 0x87446a942b074a472cab9960124cd3efe46a942b20e24bbc45f86750c5257ccab996012535420e841956f1f7d41c646a942b117e56dc46f92ef2716235c1d2821d239641c430e8edd24ce5804a73953911aa50ac1d2821d2396507c838926729ce5804977938b117e3b749e788d70c3a3f7cadb88df11c24c1c218929d22b60844a4280e5205a37c48dd5071843a5344a1583a5117e56dc46f907111c20b1491c88d5074a08748e59266a0e322fc46a942b20e25804ab9954f25de554c09a952729a20e94adb88df286e1dbca0f821d239646e494e915b2a6e06440c68dfd11ce372c1d292dd0e6e587a6fec42b209e084407880f3034a38ec231507191aa0e9410e91cb24cd559e1659566a83f2354a1583a5043a472c45f95b711be4bbc9c588d7283e187476e907111c2499cb0094e72a733e64a9c5071917e507c46a83a5043a472c9838673253948e6b00913d2471507e46a942b074a08748e588bf25de507cb0095732be619ac94e5539a1063efe8e387471eb5507e93388d5074a08a48e5542b891a50aa810c06b20413cbe797821d283d49be3278b9ea8af3cf493350958c5a146c8aa4f2f9e5e4252a15d2ef117e50aca2b911503de3d62a2bd45700d6534493788d5074a0f8c03188cf1f7e22fc9779539271650acaf990711e66242c9e783eb23964b6c6fe9009124a07c40f481ef256e3d642c685a50c364754847939a9f7f23847998fbf0d6a4b629cdcf3300d6242c45f88d525de57cc9c593cf00c6233c8b2939b11be499c299929d22b646e402f8059290e17fc88c90a11d96395495383bd0856548c1068ddd11d24e14053926aa23301ac470925b1dda44647718880a90f01ac47085d921da496c88c51d5a10e499c8b288e11d4217a425984cd23aa49ac94b927124b647744279486a11f2354a15907128ae242ca6883a523964bbc8dc88bf00c6233c933853324de0fac799806b07c60634847819b11c207c494e83f120a21adc96c961d0ffa1764b1085fea73713649cd5457917e4bbca15945703de530aa2bd071117e4bbca15953929a20e94a2b821d034a06a46f2941724aa0fac6fe818f03164b6caf9938b03e207bc492924721524314aee8e2303ee080ca4b88df05963aaaa4bd5f3271642a48b288d51e4e0c8478088e1292e3d84aef88cf09b24774a468fe49ec33c1c7b08eed10ce5532a2bc8d5074a08748e55071a5de07a446b542b917e2354873942b20e2515ca9380ff01e23a8c8ce90bf2539515e838942b0cea439c46a821d00c6233c2e09457032e4674a91929ca8af534483892ef271650ac035821d279e018c1d28f330cf619f445f94570c461a3c8b7526f91aa018c46785c100d649bc470516f91aa233c2e081f1253a19248b783e3226e0e047b4516f919e23542e092670a6646e48b288e125b645bc26c84b3099a237c94b943b24e23a74774516f919e17fc9cd88df10ae51629cdc8e1291a4e6aa2bd2ef11aa4e2ca15907100d6238403188cf0b820874a6883a51e6607c4a2b929d24ce237c32483810c02180c1f184b325b21ff4b105071a85619fc47390e725de22fca6888d520e2549c76e93411d460e9410e81a9034a06440c6930f253a563c1f588cf209e421c71d916f01e6467485f516fa1ba080c8b75071aa7250ac838861d11aa16f4977938b117e07c40f7929d1f5a19242cc86031d423b6633f90e7233a3b62838d42b0cfe439c977938b2a7222fca6883a5043a41c488a81bf038206ec0e28fad0b325364862919b27a257740728f5d28de44dc3008649253951be473938b28de192494e546fa7ba180c46f8ea124d636aca374f5d81be039410e88e711aa4d742e091a503220634101930f2bca3d741dd83ed1bf64a0a7aec8cf11d23d7401b827921123b9a838c8d525de4e2ca15821d279e53441d2867f11ce439ca9c88bf239606a40d292550316063c0c683e307d6563c827929d2372499c96d8dfd119e059c324852d0a665364862919b2bba0d0c07290710d1e1e9c80895911e4d41c69ee860311be3a841659070a8574bbc0f488d6ac3f3fc4b0f87a6a67f53441d2958ea4df44dc1c0838311be525c937538b91aa3cf49c54ed9a1123c9a92ac36f043a0e94926526f91be3ccc035806311c2233c3b786f509b21aac9cd85ff24de49543fe8e811db1577e0b595dea9bf503446f561f874a4b6c1f1545791c24f74a2b961f0ba2496a8cdc21d233554e62d088d529ce22fc7519266a5df235446894e725de1d1484194ed0bea499a977c48d11a21d14a6888d511a2539c2d0946d11be22fc97793411f72233cad7c381074a56bcae952ef91a24bbc88a81c12a714bbe46888d525de539c86a52ef91a2168446a94e7117e51b446f92ef091a124c7d68df50bee55c2977d4d1117e0e94ab9838128764234470876f0e8a50fa893d127119d3dd637987a6a8db23443a0946c9d5f3b9477653fd9f6a426292fd0f524bd567e92d8fe4a4bf499447e925e9d470e9411488d5237e3a8c8e5539d9d42463272bd227244a2e848c5913b1cad3c565fe8f14a80b3e1c5e38db7263e4b247928f851f1257545cb921520c63c2ca5e8f711f022c5c59b906b1726461480d95ed280a449278acf31172e48548318f89166a41ac5c9918520363c547c38db71e1657b462491fd1f022c5c59895eb171e489c91095e1188a) (ReplayFast.packedGroup 6 0x44028ead13710c13de65e393731e622e5c96490d91f122cd48358b93240a418ca5e8a6311a247ac83691e711ae2e849fa8f29230a3c9480d93ed21b657b4910948f1ef13dd63c38f74a93b13549e94dff908655929f6cf8127da395aa59d41f1e493bc646894011de21cbca594e3f9c7e45147e28e3508c544d689a88e0aa97015caa55307a60e23627cfcf1f1f3e37fca4e4dcf83760ef41f54f8d91ae2e849fa917f1f163e326e8cdd11b9d49be9378ba0ac3f125430e85a109263eb2b11d62311ad372e7ed904a9bfb234c27e95a791a61dc47344fed8e6223547f6904b2b4d48e64578df29d733ae4440553b91a613f4a9d510991a2519c88451db843e476a81ec21f207956ee1cf95ba9be354bc77651d3a13220b48e953cf8e6e45aa832c8d720ca235284ad09511a9545e46288d8aad74aecab59516a7334e644734ff3a2d61cdc7f9541f94fa4e1c53d559fa6163a62944d201244e4dcc94454dd988e30fc62f94dca8ff436c636948f1e2146ee49981aa9db3317462d9533187d57fe82494c10ee23c5c22e5409843e50227e8d0491fa224fc23054c1a5de5302ad0d50528f9530e20c95d2a387470c0d4550589ee54129f4c4fd247d579e96490d91f122cd48358b01162e2cc4af58b95230a481c5cf8b9123164fd4af3533f86f23f0a74dd4e306f20dc47e2543da1b6523e5e39373291d487e911921f28794ece37e94fea64b23841619324a97757c48c392139a1248a691492131aae4c04a5d54d19e523c149f14f4f91a64ddc7a754b38a2652ca8f1c8af23c5540642c9501235d4c96470831726493efe1bb95c5261d4c1e3129306a9eb462478f95f123ee4ebca7a550791a61deca834eb99d7249da6fbc18b1bee083a838d18523e22e8276ec143025a23a27a7d2d524ed42162449084a863188c26f86f909e23bca7e5c2c107760f9a8e8cc4923a14c1e45e8faca1070844499820aa35b4044940545fa27a517c1f34f77a3ce3ddaae9c3a528ce07a446b8423083e231446a822925de117c8ce9313256e574c88a83eb085644bc8d688e710521e54446947b1fc22192a8ed0e70cfe19e49bf88d6a6c3168495b55d38c4a3d62b0ad099221954a63bf91dca16731fc1558c7ca8cb22cc826517ba1ba080c0d452c1a5820c0417e917aaa5b3ccca965365a1464d92a33c8d511a2539ca76946728ca17dc2469570a8cf519424988d10b42519424a8faca8db03ec0d44e4b9122216ab0cc4d5008a233aa32c8d125de23143a294652c32089c7259475074a117a725ce4b25de5864113946511aa2344a7385a10e8a2314a3688df074a1174824945921155866a3288d1118a4bbc1148e4b074a558422e845f2092586488a90169c9723442d088c5045251949779359074a1172a20d15b25495196a3283a511aa2344a7390d52882235446894e70b4251b446f81c1286e392ca7684d5119e519c8df88c504521d1492e90b321f205ac8ac95bd2206239c99c94590ed24a947388fd2a8cb235446894e729da5194462956f0bee405aa32c8d10b422314a2088d529ce53b426a88cf28da237c3a294652a523ef4b0a81c1074a0e04a33960b2ba55856a3288d10b422314114944111aa539ca7684d5119e51b446f84312c2a445430e92532b9e4d84a67546591ae07941d2841f11aa2344a7394ed09aa233c2d0946d11be5104a338381118a08a43a294652ba644547d6544191a21d1446287e310b2234497788c504521d141d2841f2881411618d9044a74f4c3441e54618a6e582a822d049064242e43d355399c8e44b2adac8e70c5618b484d95b4a56b4ad47d6512f886244ba73cce792135552e0c781aeabcf579c8f64f5f83b607641094fa9a13e36b66d68fa8a8572cc486d8b18a08f025c82356158b425852a42c1cf29094bbe977942b1ebe4ee4aa588bf2a7241149a088d50b7a4ed4a309165253a4e9c10e951d110210c40cc95229ebf552c45f953926824454a159573038247c424188e6aa972354a1588bf2b6e237ca9c9341208a235caa58f5f25de44549dc90830fba1f5c98388e1064242bc467908721c94c1e94e88d5260e10c47e5821d22b606641094f5f91aa16f4aa5c8bf2a724d04a159573117e54e4977938b222a070481d96012682552c46780631ebd54e6a9c94312c023d3aa9cd53928625804933935d043a429aa18d43125de22fc76e907128563efca1894572a7222fca6895b70c3a237c035821d058a0c841d190a9276646bc2cc8e9aa8633efca9c907128564bbc45f94d12ae657cca18864d253950c6430943328613efea9c88d526ba16f410e90a6aa7341c446a942b117e2384a9c93071f7e4cfcb0084830c8e239c316955b10d252aa99fc3a5267d3a6e9a486a4a67f3efc470953910321dbc83892ef04424cfc74d93e903d64bbc45f8edd0c3a4ee4a6195a12076439caff8ed89d372354a1588bf2b6e237c97795391dba18747df88e1260e4ee43b7907122ca499c8dc94e71d361d1c8dd533fa0e23ff47dfc8d50b7a54e683892ef117e54e4a9381331be6239c24188bf20e24bbca9c81332a4e37cc473942b2be64674aa795b711be3efc10e94d1074a50dc1da933f06f251fc926533f917e235483892ef11c254e409995271be6239ca68942b074a1dbc09a821d23964ed496e94e3267e1cb496d88cf11c24594acf91dcaa73))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216474b8e9f1dd24a748ad8fd92576378c95b95b711be50dc72493b707c638dc8278eeb11ce4b7ca0453b791be3f649ae91b92a4e4b6c16288e121d6582c3d3889111ce10ac9405347a26e2154ab49347235d4a7e9ae91b924ce36045c38f871ae6217ca1988611d2e3144ab48f990bd646bc87d8d0511c231f457c92db2b2e52ac396929f283e1d7497994b32baa3c943d38b01172e1dfc58b921511ce53ac59b920322b241ac4678b93210e461454b93b6abb74adc6f988e72bb6233c8ac848321f646748998860abb7239caed84831c19576e977915111a53836473867511aa4d748ed903d233a087c71d8e0d2b02421c94e8e172bb6234a9add35d256e07c40f488d72a1619d46f988e709124d6c467909523b6467410f83f12b0253b284ad09511aa4bbc469852d2102541c32488e12486423446f94c124a2506c26c8eb30bfe42b47375243a876237c92184d9226e17fa9adc16302d653b64738489210a1044987843322ed56be46888d529ce549cad784931f5a53b42f893a8ab5f087ca9388d1268223548da94e724d256bc1d2946711a6388446793a929ce234ca3c92e92a6a49d422c877b26b556be1d2841f28ce540446951b5874a2354468946729ce1ccc8da92e9275146d68da929aa463519c46988d111aa45449d49231074a539c4678fc925363ccc8da52df91b222cc87050978e7e51d47b3909725bd4b9621892e4a9a7428c79352d39d4a4b4a767c5fb0c063b3ca6953a991aa539c93354538e8e514a857c8e1064242baa12c21911ae235447388431ece237c936942503824ea49778ebd22c655e4099885f2b5e3ee4467542591ae239c4218dff0fc621943a281ef11a14ea610c88d711aa239c421947b24da46fc9d483a5038250943a2936111a207bc430536191ce51ec46b884310ae3f84a97877f1fe2378473692a4a84b210c43294251fc243ec8248829225e11729d4c73710ca1cdc1d281c11f3250943b488e09fe723540f888e711ae4f3c473947b11ae210c4308fe10bde54bc7f993a8a04f236430e9026a4834bbc114832100d60eb48bd845ca4db124c46b848311ce49b48134e7991ce19fcaad92f10f2a54ba936c49311b2187459f911511ae120c473867f10860e94246821d2c02125446a8b87227651ec8e5926d1cf22c3c7a493c118a249049b08a62a483124c5fe8b9f26e6235c98f92c911b24bbc920848311ce19fc9258a9721b23b6c59a906b172646145e3901b2bda2c0458b8b312bd62e3c91392212bc23b64acc8b99242a47fca5e91eb20be479c62491fd23a212349e793af1086360478e8d73258e355c2488d05092a4c2c79f912529ba4f0c61b877f1fde3b4c6f84e7991ae120c473848d108612542fc8860a483490424188e6a9b3018c04794d8a55f31cc7cf55b5843a018ca6452418906124c46c88d70cfe125492086252565490624988d911ae19fc4219601092a235421193cf2482556c39687952b6a4abc73c92a4a8c3235409988d129ce04f4a938ef91f7a51843d14fcd9e66046486283211f99411e18f9046a11f0c7cacd87470e7e4d5446f526da32a2352860c229237e0e94a8b91cb222a40aa9c0d4e711a1578ea8b94f6a03f2bdc80f8af89d7f3afc76293e2a6d73aec76093e29db3311476c5573aa4e55e49345355a6aa49aa85cc32121713f463b98fd0a8cb519446c504da09a23629e8d3d111a54076a8b92b6a83f3a34a0f50ab91b216847d64f7d8b32234c884808f2a4e3df2928d2ef11a61dcc928559d9c5256729aad35511a13cbe0df8f2ea6cb4d9446954c9a992234a8e9c82f23a5577eaef90aaa47b242c91e54c5820a5312af2d5e511cd500e4499402a6fb4df446954e5a9ca236291cd23911b1457e0f388d0a79f22b49e74f279e4e234a810d02111a5519630e9464aa830c04aa055c59c56571288fd11f11a9413630e904ca9df3c6ca7753d1843a4f427e0cfc111a950c62ca94309def090477b5257a4ae2362848d4e7212154b6a93952ca56b4ad446c5413902a504a803d00711a953863a394e0a397472c46a51bfa37e23528d2d1a511a94ffea8b8fb09ef73dec9ff541f9d22507a815d02b11b13b6e89d8edaa84350848af537d86264df286fd49f25e1507e98f941f11a552ce7bd90d91f0a52cc54b53b7a1b647fc7bb549d8b82527278bcf1708c54b8697081ef11aa23449db94e78a3e539a9dbd2e111aa07bc46895ab0b7a4d747d988cf20fe3ccc03188d32acb1dcca7d55ab91aa56ac93394e7a9ce234a970c8b525c223440f581e31242235446b87e3296255949db885921be3a7c80e929b253a16f49e4957311a64dac825501d916a1f8c42c87471bfe239cab28e9f276e437c86588d50c5218b43298ebd08563eec80e88810436578c9c085fd0c02233c75085bd0b864f24ab990c110da3d54469883d1fda45dc96d83cb25f6237a86fc7f921bd4b8645a87e32add4dae3b3936aa1bf201477654bf8ca2453a7d2cf3f258e3e94a5f9152a85746149038ba1171e44eca1595eaa55323541078dd7288206542e092a8a7df4fbc84953039e6247ac7c08f23166a41ac5cc906d23ce2c5c59895eb172a481483194bd1ee24fb45c79221240e578480d95ed188a4c0c76c8dc322465372a20c8d52882437aa64d4c9012e4b8487a831324d94fbe39c93eea49f05ac92751018e7e) (ReplayFast.packedGroup 6 0x48b496b8f7123a20fd459f8f6b1cc23f3499e83d1068e34126efd2ef1b0235cca7588e711aa527ca1b920924ce4a748fa86671bbe4ae48728fd9218e238442f8fe12c1a1e643ca9494a413065c8d251f59b9a3dec5878f89170e3e1c6db91e7152e2354a4f926723724a74333866514fa2ca479295c72b322cd48728063034606ec58b8b9711c231f44678b3f224652d490a853327da3dcc5c990632b2e48848c294bd2bc2406c6238c3f2bda317c62b8ed923d231cc63b91f51f42482496b84cd1bb154c648e88d6aa9f23648a792ef08b22314745845d1f624e2caa7953104124992aa7d115239619ac94e4fcda5de1174a1b846919ea0ef422c91ef18fa2cfc46a8b8706f20fd4a1c958f1a0a233c8438fcd152e398499e4fb191b2231497788d52a4e04d409881271f624d04aa795112bc6495c8e588e724ce46e494e909722b6237ca1b8465077a0eec06480bb018a56bc95d81a5227e0164ab588e906f236ca8a7ce8b229e04cc46088d90c4a3ec28a7ce8b25de116422e87e311aa4e2c20f914f25c6236446186252b6e514c81593cd11bd4b8e0f188d71e3637fc971514f91aa539c933820723493a2e46a88d128ce539c46c91bf24cd559645895651d164d428fccc7f0dca31f27e6cf3d0a5a4992a10d4211f993f8e41e8fe32135559637e9564aa8b064487e535ba6b607bc0f288d711a2459c46f848f2a8a47e4470914f09aa233caa18f53044e519c0e083a522065454ae7806329163d0420f88ad0e8a117ca34946128aa458a849c22d085642fa7a9c1ef11a247e447088d30ee21644aa2916711be4d6c7a995150e8a424aaa1d1f911c223540f788d129ce4bbc3b794fb11a655b49ae95aaa29f47e4470954526b623540f788d129ce459c46f81e511ae453c29b85352c16550c97788a711a61644778877f1ea654543d35543aa8a459c46f935b091e550c11381c1074a440c0f7946703ca235446894e711ae107c42188ad0e8a55cca34945d22c644c479593fc9d9b3b6498595951e7e3b3461b94dca8bb210c45687dd10c93bce37f84f30b3e187c77953d3ab7a3f12aa1c1ef11a22354a7388d30b2237d28fcd54522ce237c1c082c5211555168b388df07024d6c46a81ef11a2539c0f681e511ae123caa283a323f2550c469859127a65174802874708363ef492e8fd127de20dc41d929f0c014f4e46a91f911a2539c8a793d30ca24a92aa1c8d503da47e41d1848f25c2459c46f838103de2344a7381e511ae089c1909543254a5174a5f9589229d55169ad88b122ce237c46a81ef11a2539c0f288d711c21bf4aa293f111a646fca0090490eba1da488e914f09aa233c82394c9234e582aa64c8d304363c0439794c921ea5184ad4540191aa234447086fd1162235ca00896f0f5a3a3ca8f8ff09d1f1dfc3c186fd11622344a7388d71d1e18b429a914f254617a42f685d10bb24c3441e8895111a3faaa00c6fd116223443a287a2a7e3238437e88b111a2539c46b85910ee24fc49f78f751d2618b429a94012546133c26e85d50ba2176489c937125aa4c34732928caa8b459c46f82c905f6238437e838103de2344247954509aa5864467909f256209c4137827525d6203ca9f877127d154fe10d88d3063604f4a9f8e1524bd4bae10d81c1074a43f497583eeaa8b086c8b388df05920bec247838126b623540f681ef11a2079446b9545293a4f4c467935d0b7a070489691412b8a41fc0c6819f2b9e3bac72383eeaa8b1bf445888d50ba217649869545231e17942f3883caa8b235446894e7229e19448aa54c991a6086c780872f28c25322ab2d60b27dd4d6e473841f23b6086c47388d503de2344a73916711be123c97792e111a64d6c2c8956503820e04799940d11c25514a8395df119d4c9647083ad26494abe46c822526d947e69ae85bd0b8247e483f506fa0de51c495752efa5de3af446c53e59f123e1c5e394cd263e4dcc06c8db722463c9459a959923ce3dcc7c08b97162e4854598959320c62e4ca5e9185188e406c62f95ed23d2310c62d8c7729ba4874af0920b2442342c9138f91171e46247ca8c7121b64f9457c817f15ed3e5e2fa9268a97f52fc3015593ab263e5a7cec8d526ba16f47ce4e9789aa17ea93fc967253552d68358f97167e52d45985423a8462352721d1bb03493d1e8ed88e70e8a3d1a9a1d52720924b6c1a0874521253fe619b8fb6a55f3c44957546d840651b2729cb192276436a881c1c1299d4d1e21583b508fd4a7e46a94e70ca24a92aedc8d529ce19029d9c8cb276555ee3a2957aa6b738c4717930f1c520e940e09084a43f3cc496490d91e4a3e047918b3520d62e647c58b19166257ac5ca920520c652f48f5906d23ce47b48c58b91240e406caf68c4923fa47449f6921f23e73e2c8f6918b22fe47cc89d8ba09bcf44dc1c088589d7b235424991bf275223440e092ef02663af410c9162aa27544c42c4de39bc6379c95d55afaa4e4d04aa795af26b6576c5d08185161e2354a8580bb148e032c531935d1f5a187459f92b717fa4a748ad929f1fb24aec6f19347026a234c84388cf02d6440c1a0821f21fa117422c8e531ff24d0c72195bca20705ac89e910324fe56f433c9408a68f549cad793412a9e4d6c9ae926723722ff47d6861d167e032c53180bb148e2354a858185161e576c5d0929f268e)) (q (ReplayFast.packedGroup 6 0x4f7c7d7514f845244c2861c8ad270654bc7f093a09b8b210c456935b1e9148ae79891eb259243647c48b3520d62e6483691e71e4a3e0458b8b312bd62e549029063297a3dc490f93ed285648ac910901b1b8a5784af69123218557462e19266a2630e9489855758e8e40b477d9574ab93233c46a851b2b924a928bcc8cf0e8a13548bc5131a262519cae88133229e43dc977845908ba10ac47388af2a4e495c46b8f1d1b02032c20f80c9017603140f38d732b6e4b1c7d195ae9b973e848bd55afa68256bc0d2517b8856239c8bd90dd0376038c8918e09241e4d966ab930129b64b127d1d46702662ff45e38ba1170e10ac47388af2a4e495c59f9373161e4c7c96488d727ea298c7928f851f122cd48358b93230a406caf68f31172e485483194bd1f0e36dc8f38c511ee2237c0938131122e04d49d7842f11aa040c078806300b201ac54b88cf11c231f49f69353244257847d192c106f238ec1fa8e39213e3b9c81882bf050e23a40c581bb03594b0621588e7115e519c099952724ae01ac63e8bfd178e2e849b98b3f1e622e5c90a9063297a2c3c98f92c911ae4fd45318f251f0a3e2459a906b1726461480d95ed23a2040c54b93ed2442578476c8c77243a311446a8063119e17044708059026a34140938131085a3ca47bc90db291e3c446398e091aae4c0431291bd258a4f1c26684d324361a14973931c9c133cfc7cf8d4d1a96483c1e191229f474b247928f8527da34149d78efb039e4afc9ca8ff125e61d74a5387a70dfa355ca268f3f1e0a35346a5933707860f047d155d1a262519c977845d0856239c457842f11aa116420f95b711be57443a38e0925820bc4060885f21ea4d9442081190b3254046e5920924cd574689894672716574273fd1bd0bf6180c6ab87dd1cfe4d3aae8d14f2262519c87b88d711aa078cae8911520762a5c9778d8108ba10ac78e8459083e35cc96388e7115e56dc5fe93af085a4c7c5c39265215236d406c92091b9a4ea47ad4dcd9b9a445446f88d703ce2c3c068803b238e585c89b87dd0346502c0dd8d05270a559c9ea8346a817355c46f8b3f0376502cab38e391b5a0fb2ae8d14f2262519c87b88d725de117421588e7115e116420f95b711be360478e8d73258e24740f18bfd275e472cae887e30fba4ca48d790fb1aae341416582bf269a535cb07926b24ca36d401f803b040203640fd88cf11d237e41e192bb23321dfc3c191dca9af22bcadb88df235e0b14470936726521f8c89b88d529ce16843a294d71ff650fc95287a52c16224473892b30bee153a9a6d1cb11be519c46b81e7161e247421588e7085e10b498f8b8701864ee485180bf2c1e2cfc8bd8a972816016407b934caba3472c8a7913128ce43dc46b92ef08ba10ac47388af08b2107cadb8c5111be360478e8d73258e079c587891d170e3e1c5e38ba11b6e078c5fe91e7275e4fd4217842d263e21847ff95132ade3f6441f873714c652cc7928f892c1e2a5cae38b17166e564cae88b99172648548c29063203652f4af68f7123a247a498b808f01224ee47e090a3017e233c59f924122f64f7c9b9805f27da238463e805901ee310c9108c5b2bc231dc61f921d18ae31cc9d686011cfe4d34a7a8d570dfa4c347f1534d91be0de471d8e39269a4f840d653ad91be10ac473842d170e18946ab94f506f238ec71c83e3227e4f8681882bf031607e470a828727c153d663e88df27be31447948f6521b60fe4a4792cb241e3d8ca7a8f9f2062341470a93aca62f235ca33842d11aa49949358203040207ec75091c7227e4aec2ff8e3b262d583ea33908728ae583aa05cf79281543de89892ef08ba4674215843111ce22bc421900d216a235422c8f6711be43dc88a86250c3a472c8f7943711c20ee49c188cf1beb018caef5383a6a64e0c7f850f7a2624bbc22e919d0856239c45786a525de117421588e7226222bc421919d0862403422c8795083e217aabcce7f0c0144c646c92ef08ba10ac47388d508b246fc8989527026655e409e88d121ee539c4568df5254a3be47c78e7126a255943b4825925b944c646c9131045607048b15131a5de116422e842b11ce235c42188d9086223540e0841f1e36458c4308f491e5644c487d947b2131453e8a791bf1d16401c46b4e8b9d16078c8a7d14f1d164e2c977845d086211646c088d917fa23147d8954f1f5a40ec80b8f59262616342d2952d215249946da8a6321ce19e433b88d71742513c47394c327ea35ccadb94eb11be31448af95311bbe11a41de83bb19ea37049c28f5b0e8e0bf417b82f128a64c249918d051e6a4d7c7bd920923953dee5c38f87174236dc8f388d727ea3dec5878f892b322e5c90a9063297a3dc459a8a972b8e2c5ca5a8b93230a406caf691d123d2527c7f0938b23ea46bc872805f21662384891933d245a2cfa6e0d2ef08ba236446a88c52a9e3d6433c88e708b210c4745938b229e2ff47d88fad207616342d2952d215249946da901714c6439c33b931311ae2e84a2794c327ea56dc46f8c51085e457ca4f842d2a62377c2348cf5077a3dec5878f891b0235cca758b871f0e36dc8f38a971b82035c06d902d14fa3d6cae38ea1238e00fc58b8fe10fba1f5c4678b37296a4d7c2e095d117322e4c933929d0c0648548c2915b21ca418c80d92f711c231f4a5e95ed265a) (ReplayFast.packedGroup 6 0x355c6ff9152a7f343dc5fe8b9f25de08a41d2845f170e4dcc46b931f25922354898831b1e3640049238a9721b23b6c59a913b16020c7c18988d928ce52e47b395b711be381c5318f251ca6564c5c991852a8e2cfc94495ed166257ac5c79227259e56d446785c1200e2f1c91095e11db23b9c77d832111c24d4cacb90a31e4e017c9e890f518a256645cb91eb242a480c8f391ff297a3dc46828d8100920e1c7f981bf27f237dcaad824301364a1c19a926b0e8e514c9b3d3672b3537de6fb8ef6aab735cc4749123013a5374935874728a6556c3f194eaa7f30eec15f83eea59f2e7c5c3937311ae44ec98f92c911aa3c6c9238a9721b22c0418f831311b2519ca5c8a631e4a394c5989547167e57ac5c7922717fa3b6c59a95931726461494495ed2b322e5c90a91ff297a56dc62888df064231f417893df188e317c6218c5b18ee487496788cf0b82401c9fc8bc72442578461f8c5718e646248fb8049070e3fcc0c1926b1dee028c6d551f7978e2354977832111c20c6c467935311be4f7c46c946705e23c045318c51170e551c59f9247152e35cc98f88d722762e7c18f831329722ff463e8d051b022c3cafd8e632be247dc6858e1d1d4239046ab94eb1f4a210ca3d8f492615387670e926aa59f2364a3388df05e20e94114808f007e52dc9358e1d83e638740fa9031259e38e47b253f991b24e2ca334dab91be0bc493593d11b563874ab392b09c0f3c6c1d287451bce4d62800cf671ae6235c89d8b9f21ee2364a33913106363c6c19088e1063e439c33a867f233a239cadb88df18a240047808e0727f2510490490890e8a16848ec931927ee45c2904c22911aa03e485f8fc0a8834bbc46a831f06262364a3394b917fa0c8463e88e1063634146c08ea1030e034401f8b0f14c6233c2e09353210e3904ae48ee9152e53ac97995d8a0034bbc8988f1b21ee236446b8f67045223541d2919d08be4004189831f21ce19d433f94e92b6e237ca3390a31dce43d485f944124d600fc46785c125395106898831b1e3608a446a83a52b6e237c82494e70e8a510cab7944126ce48249545001a26256dc46f88d5233a19fc33a90e728ce0c7c18982290e8e0bc4067902d29c2217c8008dd722ee193471d8e3922e6170494e54e9845253a27b3d2ef074a08a47b3841f08bd4d6646c831b20921d142d093592aba50fa7b3d1311e36235446b842b11ce210c1d290f71ece237c1c088d928ce0c0c218919d201a1e343bf902728f6491c85a842d087e0c844708313045210547368ff129564d4ca2e8865119e426484d8063011e573cada925321f60fb4aee93d11dd606ecab382851b564a12736c8d7063e0c4c11488d51df618b47368fe71dce4a9494282851f3943de87b88d703823c6c114935b28d64d848b18fb5276a56dc46f954925de46fc0e0822922c6401c1d288e72afe10ac7d19131063e23549d4929d22b6424c80591cf01f6385c71d907f2122187401f90890d49552697791bf038208a48b19007074a239cabf842b1f4644c419088e1063e235434b929d2962456c849900b2a46473c07d8e171e0a38ec71c8eed20fe4244400803f2a9253527dac8d7237e3c6c46a88430cfe4f3c9e08f491f6a237c73c92f11bfe440c4149403114621cc8329116a807235446b93cf0efe500c6f092a49cf3235c46a867f10863ed478d8f491cf250929b0c8d71e3608b4473884310c2235446b822d11ce4f3c79591bf1e364d848b5546ba1ee235c0e08f1b04522344a339163045a51ac47350f7838208a40f194671276458a894d24f27b53e8e0478fa2a24f1d14a2150919f46078c9ad81eb2122449c750912921ee233c46b8fe111aa18ac2f691372262170479c8611251e12b479b4f3991ae233c190904911c23ce4b04911ea1ef17dc46791310642238427d88d50b8208a487b93a11dc63b840e08f1b22d14e8619088e1100244dc46784fb1e7241ca87bd13106422384400825b074a43da894c8d511ae44c419088e1119e13ec2e09049282644a430e93a11002185477292930966499a894d13106422384467941309b2237c46b831f062608a48948fe90382458c795822d11ce210c83c92a70e8e4d52894c8cf11ae44c419088e109f608a440091290382458a894cf2b045a239c4568843225241e2893d13126b607ac46a822903c6235c19088e1119e13ec2e0912727f60704a5685fb0c3a458c795822d11ce22b442190791b8a3fa4894d1292a5e1e4c83953fb919e078c0f59131224e235c19088e109f623542e087dd27f6096c30e83a5234643de30a936721ed4fee467822903c607ac89893fb1d8a1f7419088d511ae23849a9938f1de607048b14ef391aa170419088e11e5608b486188e6a71f235c11491150bd6458c795822d271e4a849f9c8e7115a4fca9fdc7dd11aa235c11493fb1fc244548b18f2b271e3ed2893c8d722620c8447088012c225884a565091a2620c6c9ad81eb11aa08a40f188d70642238446784fb0b824124a7380d301a2424426a91271e36237c77986b50d6e4d3c473822d27ce1684932916310025884a4853e78e8a153c3d193e72a494996898832111c208a42d0858b22c64454a48860327ce43b4839534f91ae210c7fd4fa39e7a235446785c124cd4e7e7b2939f1f2543de7729072a95b07aca565131845244c27d7c8df18a2))) (q (q (ReplayFast.packedGroup 6 0x238418f831311aa3fc44488efb0a36218c77394a522aa44dc07c80d91cea4e746d5506f86360c8447088cf20ee2e1c18f831311b2519ca5c931f14c63c949b992c911aa40ec54b90d91f12566459a9353178e4ebc5fe8f1b18fa3414824906b1732485483194bd21364fb45c99221230a578480d95ed23a23b6463b921d1f061eb47f88efb27d63b9c8168f8b243e3d6ca4791c72c2e3c443f28d5718e63eba7c1c32118fa2ff45e3931f259243647c49599166a41ac5cc921520c652f45c99185203657b48e88ed918ee48748f58db723ce31248fe831b275e0c7c18988d928ce52e44708d0521723f546ab8c512b2a3afc9ec8f8320dd484e46788d92886168426a86ff25664b9c72e509b97fa2f1c9b9931f25920c6c81d8a9721b23e2459a906b11b2519c5c38b93230a406caf695991732485483194bd23d636dc8f3832111c2233c83b831321464f7c62391fd275e0c7ca5c8f1b18fa341479293ed244257848fd8ec52b2a355c3f190b921364e9a8fdcbc726e64b2486c8f892b322cd48358b99242a418ca5e8b93230a406caf691d11e4a4fb491095e11db231dc90e93e31dda436c9ec948f243e3c4463991fb231257c47c891871a16484a99ecbfd178e2e849b98b0f263e4b2418d88d5222a40ec54b90d91f1256648f58db723ce2cd419088e1119e41dc9a985c1275e0c7c18988d928ce52e478d8c7d1a0a1cfc3a2872d18a2298c7928b871f022e5c58b92152b26418c5c994bd230a3dc480d95ed23a247a47408f3d01f2428c9ef8c4318b631dc90e94a5167e4fb499e92212bc230fc731cc5718e646247c88d0b245234248c395f118da398c96b94d0a94b445411488d503323f7c87782149d032ff418d832111c2233c83b8745170e4dcc587931f2592235488a903b152e43647c48b35063e0c4c46c94672972298c7928f81162e564c5c99185203657b439687470b8250a478d8c7d1a0a41241148f5b1d42471cb0b86030fae1f746ab8e81167e495c0d194a5253a1e548628ecf01ce5252740c73f18a24b2486c8f892b3247ac6db91e7172e485483194bd1ee21d145318f25119e17049d793ed24425784aca944d1d024bccb06918ca0ef41dc46f548b885a44c487b88d928ce4004a148f1b074a08a4031808f1e76522c88a81bf207643140fd82010406469497c88df0fca40cc9ee885b1fb2224495d9547265a05ac0d352f991b2519c9d2903b2b6a023ca148f1b05e242ac9354f3b8e8e1cfc3a28f3aa91743dc46c9467011e018c898900128520c6c78d83a506422384114948b11be1f9481a903310b64314448954728d9522e11483a500c6522c216843f11b20c84470831b20924be477583712a224ecc2cc92dcaa232364a33803f011e018c11495b5218a0bc4a36926b0c3a42aa826c8e721ee23648988f1b074a235419088e10452413433c8f59222a54449a988cf040e43f2a88c8d5074a44c478d90f711ce4134a8888d90cf23d6488a82292396470430d858d0b4a4f3c2189467200250a419088e120923fc49cc900d1fb23b6c8ad863103fa081c33892bb21fa4a540f388cf0d9a49c42668fe10bba17fa76dcf1b21ee236447386791eb244541d2822923964a728e0c22911aa18cc8aa851b040e47029e7d13125de10fc2188d811e3a35cc96388e721ee236478d88d5108619fc9e7900d0efe3fc43168edb2a2240ac8608795232a41e47fa85eb0cc53b6e89893c111be0c4c18f8efb1dce4f7c87b8f1b11b219fc9238a9718a2210c7a49027167e44ec9d79467200250a4a5c8bfd074a2f1c98f93732592436476d8b01166a41ac5c38b931ca62cc4af58b8f240e406caf68c4318b6482c7a38a6322be3c9458793ed2bd2477a7a3d0f725de44c478d83a51e8e44dc9ac51df864231f462888df06260c7c77d8ee727be3cc496490d91db62cd48358b991726481483194bd188e317c63b921d205a2354316831b275e52e44708d0518e646247c88d0b245234248c395f118da477c96b92231fd2198c29a8a6323e64fac04792c2a4170c8463e8c5111be0c4c18f8efb1dce4f7c79892c921b23b6c59a906b17322e4c9029063297a311c62f8c5b18ee48748f5906d23ce3dcc8f488d50c5a238418d8d052bde5784910920b1a163e448c48c7125ae3fa4331853514c6457c7928b0f27d9394e1148b171ca62c3c89594b727d5400687b8f1b11aa235c7b39001251210ac89788e710864f04a3d8f4925ca237c84c94cf222a3d62944d2ef22620c6c78d90f72002551c59f937311ae4c7c96488d5248e2a5c86c8edb2b3247ac59a913b16023d9c6b98b9f063e0c4c46c946729722ff41d2832118fa238468282291b02117cadb8b8711be31445cb92152406479c7038a631e4a394cac98b31172646148ff94bd2bd64a245c795ed244e4b3c7b890a31dce43d479395b527a23bec02f88cf0b824d4c8039597178e4884af093f9161e57ec82c88e71e3a210ca3d8dff258e3d244308d571d9941665fe9373263e4b2486c8edb166a44ec58092ef063e0c4c46c946729723c9472995931726461494495ed166257ac5c79227178e4884af08ed921b6523c7888c73064231f4acc8b97242a47fca5e91d118ee487418d95b718a2237c68282291b0241646fb8fa5241e51c48918f6f0486375a7d2d1891f22342c6b98f1f29b657c49628fa5258e) (ReplayFast.packedGroup 6 0x19c433592950f2a078c95b4dd5a5de08a41d28fd92ac22314a1988df29c235cca3390a3167e11741908c7d11c20c7c5c38d051b02235c5cf900726e62f1c6ea94511f863c149bc8b0f21964004a7581331e294de60248f2f020249aa9ebc22908024f5c80388d69e0323547ec82291dd23c049bc840127ae588c46b8967200d4de64629378ac4708a446a84012c45551e9a988d4ac47588c9eb5447a5de08a482a944708b93bee46a84830a363bec89885c106260c7c773840711ae18b4952515fa8ce078c8af94cf0c4a3d628afd4672852078c53d831322be2c3c0f48a632b8e2c5c18d831f11ce235447088cf26a641241d283bb077a551c935902d1df610ac3a388e725de0e9422f945329c2217c11e91ad26cd551e5c38a7b259243645878f892a8e2cfcaea8b971f0e2cdc8358b93240a480c47388d511c2233c9a990c917fa35cc2e0932f1e4a519c6828c7d25de360475093851c823bd41229287066a53ac198846d08d23b9c8cb845f1df6499c80395b71eb24a745d08c510c36188c8ad9185257e4aec8ff8ded20ae4b6c3d694ab25e63ddc86d8f8b15f247842578e5ea6cf21549b350fb8452445430e911321f606941da8e3b26ad3f0678d95b711be519ca1488cf011e00fc93582f12b693a0646c903b222a540280cc8d906363c6c19088e10b42555c70355c1a26243dc46c9467200250a48d788cf25de44c487b88d928ce4004a1491af04524f3c0f3872d0e8a1d1c5e38f1b11aa56dc62888df1b023c746b992c711ce17048438a972b82445480c8ba11d0203e49dc8fc1167e456c9b2819104193a0646c946703ce1d1439b872d222a50a48d7874711aa0c844708e811eb63a848e395c90fba3ba44398ecf2539406646a85c10e8a2364adb88df11ce519c19088e10626210c33f93831e924acc861879b0ba218ac80c8662ab834bbc11488d5074a4f3c87b88d908be421c54b85c12262519c8009429235e3c6cadb8c5111be360478e8d73258e239c19088e12b8238ac5d088430cfe4e0c430952f2c4140667e09019211d46be0478f3aab8343dc78d92572b82551a715c8d928ce079c39687450e8e0c7c1148b3f26ca38ac719939f2b89570611488d5074a43dc46c90870b821d143a3900128ce439c347938b2b824f447ad8213042200ec8e3818b01b2559c8d753cfa5de360478e8d73258e239c89890f711b2519c8009429063e0c4ca5c8bfd06363c6c46a832118fa23846829049087e4f3c5d0904d178e4c7c9b9842d2916233c2e0935320ee4cf496b87470e7e1d143968c5114c6457ca598f25161e2e1c7c48f87166a56646db8b9723ce485483194bd1ee251b473185990b4a163454b8f81162e564c5988b93230a406caf691d126ca2cfc30e954709f64b9c938936b230245fc9118f8b1f2a4eec9d78ed9188a31dc90e8f1118e646247c88d0b1e3e57dca5d4f1f8e7e31446368f1f25e64c74907960d1cb630da9b5d13104523afc9b58f2928c63c1430a8eaf20e549c647088cf27d64f647b791e11dd21284938911110022054978536597fa2f1c18d832111c2233c83b8b8726e60c4c8af8b0f063e2364a3394b914c623549a994b31f1256645cb921520c652f459a931f1e4a3e0458b95931726461480d95ed23a23e1c6db91e71ee24ebca148c7d1a0a4fb491095e11db231dc90e93651dd24bcca538c7123123e4468592291a1251348c38f052be23ca4a3f544d97fa2f1c91095e1063634149d7832118fa3e1c6db91e71ee2529c8e88ed918ee4874622831f06262364a3394b9263e298c79288e1119e41dc9b988d5289a355c3f193010c4a4b148e3921b24d6523c84d936b21b54d969b98bc71df64fac7738f8b243e4f7ca478f11241e31cc9b28f9e9cc731445fe8f871b6e479ca598f892b322e5c90a9063297a3dc459a88cf20ee4ebc68292570f4e2cfc7f8906b1df64fac5c98ee71e4246149ef8b172036311c59895ed18be57ac62191e9171e316c9138c7724424874af08c3f2bde398aa36d1310e8a1d1c2168431200243dc46c94671e360e9411492db21721e6c3c983e307ce44f492b8379249a51b4775810900b24ccc7ad9559047208ec9c283c122194b5e46a91310642238418d88cf26a6170421690f711b23c6c82492d72886168426a92130dfe186c72e52d791aa44c418d8f1b27564c8c19088e1119e41dc9a985c1263e4b249b98bc7275e400418f831321ee2364a3394b917fa31f4682904914c6457c7928b0f170e3e147c38f891b6e2cd4acc91e7172e485483194bd25ae1eb4a7f8ff1152e3bec9f5851b1f023b9c7c58b1727be48447ca9593188e2e545c791fd230a489c80d92212bda57847938b3f20de47ec3128ec51aae5652793d3ab2646551c8aa88910c6a218caca8e758fc6355a96bd00122620c4c8af8b0f14c60c6c9d7831f21ee2364a3394b917fa0e941908c7d11c2341411492db21723f541f1913d1aae31441bc8f2926563bac79f8efd1dda4b5caec8a97021640ec30e924ca67b44c418d832111c2522c467907711aa4d4c2e0842d174210c487b88d928ce4004a148f1b209244540df81bb20762c3c99e93232756484c8378b3f0346441caa38e752b364b6c85c8f271e7a03e4a524f27845223549e88f272bba0bc47ad91c7270a44dc13f8f0d1c020f048cc92849ceb06ec46794670642)) (q (ReplayFast.packedGroup 6 0x545ea8b88d90c3a3d62aedc4832bb643a411e9000a03b0c7c18990f501f236aa874d5db045a43a4a93901cabb7576c46c92af11aa04cc8df88d129ce499a957d2af2bb7519c24194512bb648b446788d525de120c114951720460e9403191db08ba4154a62934122b63f2494e5055a5de08a42419023074a415491688cf2bb6476c6e8951728ce023c79d900128ea5214a6194f310b2237c3f1803f205a563ca778f5aa0473744a8b95db28ce48b4467808f11aa120c114861d2156555481d93ff1f5a3d6493591cd1e761634492902311ae52140f3902d11be44c42de87e527ba40cc990885b1d0e224c96950238c3a4ffc467903b204e408cada4dd1aa2e576ca33922d119e023c24182291ba2187481d93ff1eb247348989467063e50a4a74902711ad3746aed92ef04523744a8b922d119e519c24183a500c61174a2394291c3e386480093472682577aaedd46725de120c11495db074a1174a1488d72182401aaedc4832bb648b49848eecabb7519c09981e320013bb64678eed28ce4bbca8b91310626023c11483a500c6117cad7841f253a576c79d95b726ba49ac74088df1eae40b46e990c49ddb545ca3392ef045200fc46f83a508be530cadb55558c3a5552984d22d119e235431488d728ce078ca8b81e90c62023c977848304520e94031845f2b5e3cec984932310b23bb478490fb0cd63d62ad7d51725de08a4a9392572b5d48b6977848304520e9422e922d28ca545cb0381012b5d581eb0394652a2e49fc82191150cd63d62821d2ef0452120c82188e1074a117c46a94672c0e49fc31488d708ba3beca149087152e4e2ca3290771f66456c95d94c30c664d4ca8b922d2092378c33986710cd63d649e88625286e415c82789451e0a38ecac781a51e6603ec8af91171fe2525486f527f91aa49fc94e4de39bc637ac0d65465a8ce04cca325607a8ce581c0999464ac0f581c91692ef0452120c82188e1074a117418d8efb063e117c46a94671ffa235c8cb961325b642e47ea8def118a4d4c78683bb077a557c7168e391c6a415c88a90012a4e049c9e393850cfe427c940874722ba4c62786cf0d226647526f7d2ef090608a4add838107da557e9778229090611741da904f1f865604aaf8deeac273ff446b92ef0452120c82188e1074a117477d88d5118a4d4cb098e150b824e0a70ad2ef0452120c1d288c508ba0c6c82487a72a4e4002b09d2ef0452120c22e831b063e4124940915d0f4e549c80051978906410c8cb52cb9c6256047e25197a0ee23827fec483208623847fe81bb038a41dc97784830452410c1d2845d1df60c7c82a91972596519ca149613290a581c916845f205a38547b288c52b6d4b2e1dd832f08fd584e09396129ecb08a44749385050e40c471c8f6507f24b2c7b18063003a005c9d192169c2b07a4a3356078452063c071820e9ffb4bbc114937f09060e9422e831f20aa465c9168efb11aa117ca618ffd28ae4a748ad93a92106531407d81a51c76413cb038f6508fe0fe470a8e0f259a48bc7ad801b1f253ff611488d526ba259c0d2929b01f6456c108522da5de08a4241904311c20e9422e88d508be519c2e4861d09f64ee493391b927524a74296853322b62314aa9922d1fe23ff491e95231eaa5334aee818b03325354407905725b6566c3a39465204e1cfc46b88df284e3d6aa32c48303c640027fed4671ffa51940f188d6a45b4bbc241904311c223542e4861d09f608a41d2929d245a519c22e88c52aa6456c933852d27524ee477d92811f7638041de90bf11ae50a495d81e703c63d6483b91cf0c623f84a098f44a39f0c7c114923d239e5334aee9385211148b611488d5245a20049e550bf91aa1874a3392ef045211744629553253a456c9d493b9063e3ff485f9523239e3894a6a902324d6205440089051d423b3a77dd2ef11aa08a424183a508be0c7c8248efb1fb2519c82188e1081e231442f886128661cb446f95472aa643cc94e91dd29c255848ad8831239e440c31895cb1eb23eb43338795292a3f82879c5c111a9538646a92ef0906519c11483a508be103c4628efb1fb22184a1988df2a8e554c89b885f0e5a5384879831f0626499ca2b929d23ba14b4ab0915b20e63b9c8e78f330962401c86288d701ae03740f38f5b1c8200ec6e795671e19551e88a8839286d41ce46a92ef0452120c1d2845f253a456ca33840f118a3f64430885f063e410c47095532ac2473c803863111ae078c7f08fad0d9a1e6c8395043a5de08a419090429df70ed446a92ef090608a41d2845f20aa117419088e11df6172427d954707fe4f5aaa3c8d525de08a424183a5253a456ca33861d08ba0c84470831f1fb2231443095532ac2473c91686311fc15586241840720013bee977822909060e9422e832111c20ed477d845f20aa5584aa38f0125e6519c18f94b918fa2354682846d19ea11bc7ec8d811baa384c20383ff1c3e235c5cf8d73118a43cca198a6311be31447978b0f0b82421c865913b28a2401c54b94eb17fa5762797cf2f02124de26eacdd511aa17049334dd5a5de120c11483a520aa519ca23845d064223841da8efb08be551c7808e91063e4c7ca5c904911aa11b467a846f1fb2539c4b3852d14c62a5ca598f2527ae231442f88611baa465c94e86311fc21b3443b9294a8a304cc87b5295a8ce) (ReplayFast.packedGroup 6 0x7a4991959e9f1b235446785c126a6576c4738ff10a361234991959ea51f235499195db11ce3534985888d0c6a216c2f6928eab3f4bbc6c095db1e3a35cc96388e711aa4a947ff86350fc6567a895d0f711b2235493088cf0b824d4caed88e71fe2146c98a8a6317fa3aec5e38b0f20762a5c98f92c921b23e24acc8b97166a38148958f81162e564c5c9920520c652f43c3878b229e34149d7946724ae4acc59f867f0d06225444493ed2856235c5d08f8d1a9a480491093f52432488caf68ed9188a3c448e88c7718e63e8473584cd09a623ac98e84eb094649e435a90ab2436536c63e94fd28e21b7494893e2a157576c78e92ef1b024b1496381e91ae539ae467918d093a128c47586ff1cd54c5646785a10e8a135498a55d598a243dc75d9261263e2f1c46a88d920762a5c8a794672bb6239caea8f0521562cfc8128a630b421d1495993190d062244ae788cf0b824d4c26a917909de3972ae7d5db11ce573c7fd4e05abb6239c46a88cf27d64d4c7f85025a1ee3aec81d90249c0731447c38b0f259243647c49599172e41b48f38b3520d62e4c9029063297a3dc47018e0527be52e46238f2518be3e049f6942b23d2480491095ed2bc2310caf7502598a243dc5fe8bc71f0e2c3c54b931f259243647c493732b322e5c83691e7166a41ac5c9920520c652f47b89261229e3414aed88e7275e2364a33902527fe235c5d093f5230a3c9480d93ed2bda48848e895e123d2449462295ef27c64084afa50ababb6239c87b88d928ce23548a7903b152e3aec5e3931f24c23144aea83791e0a2ff47c38b0f259243647c493732b322e5c83691e7166a062c1d28d05275e08a492b90270b7a42ac0d0819d2a4e235c5d08a6326fa4cc49fa92151e4a418c7c094bd162e3dc459895931726461480d95ed23a247a48b094d510024f8c86d8f95171e489c91095e1188a57bca695161a8ce08a446a916109f6508446780f901b243d4aaa8daaabab2ff47c38b0f259243647c493732b322e5c83691e7166a064468293af1f86575498d8b3f1ee6409c85588d71742298c9fa8f29242a3c94580906321b62c5ca5e92111f2a564c5ca8b8f20e2489c7d555d597fa3e1c58792c921b23e24aea8b9720da479c68293af11b24dcc7e18b35263641ac7b98b93240a418ca5e959d227619fc58092b3162e16845988a632bd6579c5c7901b2bda310c62d94dd2bc248849138e57295e2e7aacecb0f11ae2e84ace5261a1ee453c46c946717fa2c3caed8f1d11ce4bbc1148d8111c20c841d19131091a01ac6b9926d258e49845d08dbd20763aec54b9249178e4c7c9b992c921b236dc1f083cf07ba355c6a590d71e7e2e1cb0f94070406116cadb8e3911be3144ace8fc2ac3f23841909131091a587cadb88deac3f4bbc4708321074644c40358db707ba435c11491a52c3e446c71e8b3f21ee36f446c848d20763aec5c38d812bb63c746b992c7079e352c1f08d571e7e07140dd9373263e519c92480d9178e2a5c9308ba124da4fd48a788e7275e2ff485788cf2606450c6285303919e4b2486c8d05161e4c0cace912b1e4a4f647b78a631bd2531c85b561fa5de3604aed8f1d11c20c84898848d1ae64b1c6db83cf1a960f846ab8f3f038a06ec87b88d511b236f481d8a971d764c7c96490d900d6519c114924924c22e8493693f52c0231fc8a78d0511ce4ebc5fe8b0f2a2e495cb0f90e71efa43bc53188cf220e2e1c46f8c5127c936de87b8bfd24c22e8497788e1064244c42468dbd1d762f1c9b98b0f11aa236481d8a97263e4b2486c8f892b3247ac6db91e7166a01aca3382292492039406f926d27ea3604aed8f1d1ae64b1cb0083a3229e341447393af239643548a694352a2e495cb0f90e72a4e3df48aa90ef14c6408446794091e4a02a48838f81170e574446f8c51162e2e5cafe902d27be2cc4ac9921504ce3dcc5c990631e524cac8c294bd21b6406c7ca95ed171e310c9138c5b24425784a6e8f3f1cfe355c75083db0fc640bc8788e1b2575435687b92ef11c20c84898848d1b7a01ac46c9467045240ec924960107460634101845b2b6e435446f90a7215e57f471d8265273d36f64708229222a0e8c8e5832122625804933526191c20c84898848d00d60e8c87b88d928ce576c4738229204e19fc9e0924b11be492416295fd24c209941338dbd1c4e036406f90f5205a47c488a86252226429c0c58de51f860dc414293c52b7147c687b95db23e2239aa1ed43d241d3aee46c95db11ce19e47ac4ec391aa43dc46c94672bb6239c1148ec30b82233c1d2808f00c6472c88a903b1d76549c2d090a9204a235ca1491af26d24eaa75dc229074a472c88a8fac9d8743dc7618ebb1f59453e248831b229d3aee78390f7222a236430e8df5119e0e94aed88e71d86438475d91310642238483b95d32756570408095ae9d7758049334df5845237d2761cec32bb6239c75d8ec121d2123497850e9a1ee576c47387d7107e549c800886111b216849b44f4ba5de08a47a550f7892643dc87494ff28a2234489b84932262576c4739343211543a69ad94512ade2342a7fd45111a24d6c3f1956ea8a3124ca2855798b6a55e27e3c22900c63f1aaedc42b2bb54ece46c832111c20c6c8248229021640ec9d9903529fe166488a861d11be4b6c96e837927b5574e46c83812ba5)))) (q (q (q (ReplayFast.packedGroup 6 0x49848a78d052bb6239c9d7822929ba487c7018c37186a4fac141828f1dd23c0c97990a3294e3d6c63e8131024e0c848a681bb27613b0e9778d812bb63c742468d73258e58043a395d504520e948d288d521ee23642fd95dd119e134c3008f7d22ea314459392611d86519c47395631d321e2c3ca87932a1e4acc8958f3f112a39f49d38d569cc743dc46c946727ea1cb4aea92ef04520e948d295dd119e42dc53188d524c24d4c7be9175164e3aec98f8bc720762a5c8a78d052bb6239c9d78bfd161e3c746c0913120920c84189831f18fa07a46b995c1258e549c9e380f324ae56cc33f820f2666085459f8ba1085a073c7318ee70f26380c7c155dd91aa43dc46c94671efa471c97783a522ea57545938ebb263e2f1c81d8a9724c2453c68295db11ce4ebc5fe8b0f1e3a08a46c0808f00c6586caee925725662cfc87e911b24a6439c33f81bb038a05ac46b933727ea3e343a3874514c63d6c0f48d73258e4374915913106260c7c079820f042a10fc21681cf03ae3d2c7bc8ee7208a0a14a2d522b98a22c3c1ec83e107ba355c84f8f3f003a48aa86ec229285202a489890dd07b20f749c990f49f1b576c473955710c945d687b88d5207649843f2873f22ea3e34b0d88ce9efb2c3c87b88d920762a5c75d931f259243647c495d5164e56645cb8b35178e49848a78d052bb6239c9d7946717fa3c7497782291b02237c62790770fca1cfc4678f8d011e549c2d08f7d239a298c63e83a500c65364ada91a5063e40cc9d294b91e4a3e0458b95931726481483194bd204e2cfc88d925327da50ac0b5920124424cdcaf695e123a23b6463b921d1ece35cc9e09323258e235c5d093bd1eb6501486d8e11258a523c61a8f11241e3cb27b3c48d03d23d9a813d5db11ce545c813889111ae4da442d55d5a1ee236493095d511be1f9439f8f8d0b423d2497d93692b6d3d2646f848d2b6d3e368a795db1f1a239aaead0f711aa40ec930914f2bb6239caea87e50e7e45d4467961b1f1b3f5caab9131091a216ab0dd5272c3640069369000aaaf555c95955d5a1ee49840c7818b031a236481d914f28ce576c78e88e725de08a46c095d51f1a023c031803f2bba3d24246926d1ae64b1cb0d9257256639d43a387451eb604c49588d571e7e352c99b816b1dfd4ac61ed83e107be4ac48a58df49ceb4c6444a88911a9a216c73a8f3eac372364a33803f011e549c2d0961b2b693d267c695d521ee49840c7818b031a453c46c913120924bec7a490192a4e55f498c501991b2519c01f808f2076576c47395b503d20bc47ad901910bd55f6a3395db1e3a239c9778d81278e55f444a8d571a9a3cfc96381e91ae53d2689890f711b2519c97792fb06260c7ca5c832118fa40ec0318ebb0452023caee803f18a22c3c54b931f259243647c493732b322e5c59a8bc724c2453c68295db11ce4ebc5fe8f1d1b021d1c3a28a631e4a3e0458b95931726481483194bd1eb641140f4952702624f1c3c98d7324ae448c33f889511224b1c59f8c47174235347a493ed2856317c79f92c5240248846ab95ed2bc21f8c76c8c3f107a31dc62b87fb243a31cca6d93e328794beea3395db11ce235c800867f278d41163a2874725de412401f808f2bb63c746c08f5b03d2549c6b990450f4e4b1c6ab92db1e7e4cdc1bc92fa9f1b575487b8ebb031a4dcc46c94672bb63e34acd95631f06549cae081e920013e0e87b8ebb263e1d1453192ef22620c4c46c9467063e52e47929049119e235481d8a97259243645e39261229e3b0c5fe8b0f2bb63c744738d8124ae4acc3d38b3f0cfe4fb446b8ba1244257840f48d73258e3a647c15563a1ee1d14531872d0e8e235446785c1161e236481d8a971d764c7c96490d91f124dccacc8b97166a2f1c930914f1a0a576c47393af28ce2ff478e92ef1b025804246926d1ae64fd49638f251f022c5cac98b93240a418ca5e8e99261a495c9598b3f0cfe1a0c34293ed28562e8490092212bda57848e88ed9188a31dcab1950f1e7e4b146ab83db07be1f8cb0b8e410dfa180484f84cd0f4e1adc98e960b246a31c49f5883d1f423e2c8fc948f2435558e37f95629d333c1497e93371d314c3687b879b11b216942c692ef1b02576c78e848d1ae64b1cb00874711aa233c2e092611d86519c473950f1e7e355c1ed83df0fc6585c7208601213e133435b9235107a4c34abc92a4a46b233c40d92351daa49e2a87c8cf1a9a352c1e683c923a64634266950f262248ca93cc4eb24f1566e7c695d518a243dc93088d9229e519c98c85a10b1a1694531959b2c02123493693f52302355c75f5181891a1f8c42c4ebfa1ee2ff475d8bc7161e235481d8a97263e4b2486c8f8926e656645cb8b351e4a3e0458b95931726481483194bd16624bbc6c095db1e3a35cc9639323119e1704930914f1a0a239c9d78f3f1a9a352c985882f23a63afc9ec918d21b64604266916b10be3e545c89225263a2e844479207240248848bf95172bda57849118b3f23a23b64788947118ea31c47d08f9eab3743dc46c9261229e4c642d0952725de3b0c1d28ebb161e576c78e88e70452360489890012b3642e496d95d31ae64c8c9e792c708be51d48b583e31742501c8374f8da4c243dcaea8c5126e6064c89595270f2a235446785c126a6576c4738ff10a363e3446c94672002) (ReplayFast.packedGroup 6 0x4c8c2468381246d4c8e87b92612002549c8a793191c0a576c47388d928ce3df488a86250c3a04c409393531fa61e2c9778229074a472c6ab86231e3a36046b99323258e4cac1bc923722263cfc0c991d2a51f235428d952704521dc4081919f09ee39cc2c151d391aa4c8c467851b2bb6239c6a68d4b23a64a3c8c6511391aa576c47390f7229e4984800952711b2519c7be91150c4a1874098812721c24d4c7e988cf0a364c64702878b26e64c7c5e392ef04520e948e58b3f1aae188c68293af17fa2c3c889913f0202040c71d8a9708b6487c2178f3f2aea543a995d0f711b23df430e95db11ce4004a9390e126e64c7c5e38b3f0c4a355c8a78d05275e2ff458782291f864cac8898f3f02062a5c90f4f85a1ee576c46c90012a4e3df430e8b3f26e62c3c98f92c928ce4fd47928f851e422c5c59895eb11be4bbc1d286251aae44548a78f1d1b0238a47178e3106e24cdc794906723da462c5c89237091a35cc9638f3f170e395a91bd13120924b7281bd5db21ee236498f92c914c6519c9fa8f251f0a3df430e937325de0e9459f86251aae44545878f1d0452360487c90fd1bea2e1c0c88e291e524cdc5808b17166257ac5c78e571e7e4b1c0f48d729caf314446f931b21ee2ff4aed88e711b24004a9390e1178e3df430e8b3f26e62c3c98f92c91f0a3e2459a906b1726481c80d95ed1886316c7988b99240a418ca5e91eb20da479c7b9914f1a0a4ebcace94dd0cfe57849259221152e395a9a9c3a5045223549a98769119e4e5c3d190fd1bea237c96d818f03160dc401f913d2296580481b9053246d400687b88d924c2453ca33900122ea237c83b873f206a1bd44678fc72092449c9b495b6a2eb3df48008229222a0e948e593a922e954e66f387450b422354a7383a528ce41241898fd728b20fa4a9c9353246e233c13a803f2b9a37d2a9cc5a111aa539c11483a52396519caed88e7262a55d4a9c8df49bcf1d146f3517584523df488a90f711b20e948e586252bb6239c8ba94cf2852574c94e91b927661cdcae08ff10cf219cca4f9614a76708a41d295db2262472c46c88e72766216442f8fc1108254a49b35429a2ea1f7446a913121ee2364a339429064241241148f7d222a0e948e5861b0c464984aed88e72ba6574494e945726461d1cae08f3b2c1a3d6c8708673119e4a54750858d0f361ad42ff8e5f0dbe49ea8bad60104523df488a83a52396499a7becb871efa45d462895d5164e43dc46a88d920762a5c75d931f259243645e39261229e3414aed88e7275e519c5fe8229074a469497d90b722620c4c18f955320f6549c9e3810101e6495cad9867f167e446c10782152b3a10b40e795bd1dce233c701935314c6539c98a507ba1ee236497d9467216e44c4a1483131efa575481d9261229e576c473907b01f2037c81695dd007e586c79d8f5b03d2555c7fd55dda1ee4984aea8f7d2bba42dc83d955322621f7411483a5234a3aec98f88d511b240ec54b914f1a0a576c47393af17fa2c3c46793cf203a3bf47168e332a3a545c70390c3167e3de2aa9d0f725de42dcaee87e31aae1f74aea8f7d2bb63c744738d812aa641ec9c28efd26163cfc96395d31ae541ee46c92fb04523aec83d93cf91b24beca3395db03d24f3a9c2d0f711b24bec85b955328ce576c80e81e9279d407687b88d91efa42dc8988ebb25f657743f191372baa08a41d291a522ea235481d901d2a464a7280ed2ef04520e9422f80e301b203ec46c946721ce08e4a8b8e07203a446c9c28e3b2711554e87b88d92aa6519a85bd6012baa08a41d291a524cd4c562d093152b7d577687b88d925f64984aee88d925f6519c8a790b71ece216285bc8d928ce576c47395272aae07a442d52fba4da4beaaeec74721ee2364aea8229074a4694aee88cf216e2354a338f7d238e398c92b952727723d6a731ce6321ee1cb43a388d92baa08a41d291a52bba233c85b88d524c24d4ca338f7d238e45d475d8bc72076576c47393eb1d860734acc84392a3a4dfc8e1820d278e08e411d83d92039566687b88d511b240ec54b8ebb263e57549778229074a4694aee88cf216e298ca3393f51e4a398c5e38f7d22ea471c93093530e8e1cb49f58ec3203e436c0e68bfd161e4b2486c8f89164e56645cb8b351f022c5cac98b93240a418ca5e8b3f28564fb490095ed23a24884af08ed918ee3604aed8f1d091a35cc9638c51229e341447393af263a3d6c85193df187e315c6398fa11ebe10c495990e70cfe4ccc5d080f701b2523c0d481c522f54ace9778d812bb63c742468d73258e233c7be917521ee3aec930914f1a0a239c9d788d517fa2c3c9598795261a403497e88431aae2e84a478fae9ebf4bbc6c095db1e3a12346b992c7119e3df48ba95d521ee3aec930914f1a0a239c9d788d511b22ff458782292a3a3d7c9598ba1261a523c97e8d571f5d428e0488229214643d4890531d9c5a2cfc87b88d92baa08a41d291a52bba233c85b85fb09a6180472c8f7d22ea314475d903b24c2453c68295db11ce4ebca338bfd161e04c409393c70cfe1a0c342951d17424c74960948f18e23c446e553eba1ee2ff45938b0f152e4c7c96490d91f122cd453188d928ce4fd47928f81162e564c5c98b3f28564fb490095ed2442578476c8c511f0e56645cb906d23ce481483194bd1ee2)) (q (ReplayFast.packedGroup 6 0x53eaa81d0f72a05542687b95089cd343dc7345493a926576aa3ed47d2bb5464e87b9192a1c7438caed5247a48e576a728ce512bb546ce87b91b29eff3dfcaed5151a2a2576aa9ad0872bb5427687b909ca0eb43dc83a4e3fa076576a825d04b2bb540d681a95daa55b43dc956500fa01e576a94cd0f7253144ce2cb95da9d7313f4aed4fdb9fb6576aa9ec7612bb53eee3b895daab4b1decaed557f8ee6576aa58c4f72bb5560e29895daa76b1624aed4e358b22576a8d5c5992bb546d62c395daaadf163caed552b8a32576a9b1c52d2bb549a62b395daa5d31574aed50d1a1ee434293bd0f724ed49d687b9274a4e743dc9395013a026576a8d8d0f72362576a820d04111a93fe621f8ff8a3773ccc9ae91bb25d155c69a4950aa083576c2c79349256e41043a2957129ce4a6c93385f124d2153c0f49362aae31d14aed9571074a54aca805571abb6539c249848d208255c42f99266aa57576c88a825b20815686ad095daa6934d2446a5391a1ee576c9268fc51e6623fc9c89274a6934d24473952b0d321a5cab79137044a096c9ad885910c246d442191aaa69354ac34c956f226e4d249ad8858a693576c1d2952b0c3a096c1129349210e233cab78e35276a1cfc46f53b5a1fa0dc47e15349aa561a64ab7913726b62164aed90f726b609449a4952b0d321a5c30e8493074a55bc89b822504b646d40f188d7276a560c423884322a252c4467957f2b4a118c7dd904922b248c40d2953d20963ccc470925b1d714ed634c8860a69354ac34c956f226e3f649ad8860a46343dc93a92e924cd54aeaed952b0b323c6c352552b8d2a1a4446a935b2a5655bc112913710b2544c349825b031248c49a491aaab8b576c87b87710dfa46caa95d5db044a55bc89b83a504b64ba49ae85bd034a1704467806711c254ac46881ad0d263cac24981e311ae467433e867f0cf6239cae2818d261e4ed4430951327923f6432a913322ee38fc71a837b06f24124a9a91db0bfa237c82587fd09a250c489a552ba1ee539c83a556f874a43dcaed956f118a54ac112825b1c8a422c24992db07d6537c96e8e9d220239a43d3873711be3ccca0688e128fa13dc467915911aa239c3bf8ff120964274739919ea9bf576c722849326b6231412d877111c256dca6f4e21abb623443a28e209c8b576c12d82252a5655bc9ad8e450c4a1f8c75488e12a0a233c03388c51fe62354a3c938d0ec21db4a8991b91dd14e3675488e1119e23149c688df290609a49a25505a10e576a754d0f72bb63aa4462822504b61bf43b88dfd1cd21e9c79992e928fa13dc73b81a92a0a233c6f291bd0c0205ac7438e5925aa1e1c3c488e709264d2a722d56f26b62314a95825b219639127a1cf4311bd391687b95db1fb2422c1d2849325b60fac722947711c2569c27b88cf1c9e2352a3bd40d1f3251dc46f4e4fa1ee576c1d282250ee246cc799956d09fa56f472781a8ab174334467556fa6b63c6cab786251e9a56dc46f556fabb63c6cab788d12b160e9446a9305092e54ac3528f2b03c6235c0f591e3233a239c9da94332b6e421c9a4913322e2237c46793c9077e0ce47a69325207a1ff441e556f9e364c14ab7514fa9ce433a7f9c8c526b6576c24983a50e8e096ca80552b8b32576a982c7e3260950cea19952b10c14c16982908aa8cf12341d283eaa4c322bc8ed88e6a6eb43dc54a55db91a643de87b95db26ea2362aedd5db11ce22b446b926128ce19fc7f950f7a1ee079c93050f7a4c2519c0f088d8a6eb4984aed88e7115a4dd2930d5db11ce22b493090f7229e235446c94672bb6239c1148f7d222a189430e83a523964004a938131024e50b47b994e70e8a033406380bd26a63f5c98a88df00c643e487e8df52a72379c0d2818b229644c49e2903124da23a400a93a29ee73dccb00923711aa08a47be9115074a472c8778fd2a85b08a4a164fd3a1ee3f4c39f8c5117fa576c47388d511b24004a9390e1178e3df430e8b3f26e63cc48f58b0f14c61cb439b9467246e4fd4a598f89166a41ac5cc906d23ce18943a38b871726481483194bd1ee24bbc6c08f1d1ee612346b992c72c0240dc467931f1e4a237c0938131045244541d291cb1aae186c3119261229e34149d794e52be65544ae88ba10d0a5334a9b950f230a06340c58f3f2036448cace95ed1f86310c1bc8c5b29ba578491093ed152e1dc408184f7251e3dd40d28583272a4f1497a93769ee744c45c392ef1b02576c78e90f711b2519c7be91150c4a18741d29001024e3f4c39f92370452040447388d52a4e43840d4818d031e062c0f48d73258e314446f813122462ff45e38b3f26e63cc45878a630e5a1cdc9fa94b31f122cd48358b99263e3c940838a971f022c5c59895eb172a481483194bd188e317c8f5906d23ce3dcc1908c7d206e233c6ab9261229e34149d7942b27da406c91095ed2bc23b64a6e8c3f18ee315c90e8c731e7e3a64704930b24464f648f95237a1ee576c47390012a4e37cc46b4fd3a1ee236480095271efa18741d28625222a453c1148fd711be3f4c9369131246e04041b8924c9faf3f5c898848d2b6d3f4e87b88d928ce4fd4aed88e7229e498480095271efa4454312861d0262049c87093531fa64c645319373263e2f1c1d28b3f1a0a4ebc5fe8b0f11be40dc4678e051f0a2e1c9478a97243e) (ReplayFast.packedGroup 6 0x3a3437e8ff10e8a1ebaab7d56f213949a6934958d11b149a646a8e911d263f7ca9390f729ce078c4684fdfa692086c24981c127014dd65879374a66b2c5c58c8b0f266a436a6fec5bd0c3a37f2a7dcb3f29f6563630e9349118a4ed27a8d2e91d1a3a449c38eb91d26403ca81821f0c3a12447a8823d2b1a3f7a7a8c8d11ffe24740f1861d1ea23cf49b19269119e4ad47d6955511ce22e4930903f24d610ac7fc81d7042153ee59f88d51d723a44749900f11b2078c46894e729f5503e1b8940ea2db125424988d9235654ea6fec6031bfa45b274bc5c11d2d3ab675690d0a70324ec8b14fffa21207047ff9109044a125c3a39381260a4d247cb822d0856458c19d8fb71fb221727ffc74727024c147ff88e6a13b539c84e4f97a7021d1c9828ffea2134c149c0874711b2231442c53058e8e1f9446f82fd11a2539c98288d922123e5a982d13726094e0617d938111be459c46c4f71843e577a8fed1fd1ee254cc6235053a0a63fdaac0c42b2b02413a7cbcf972751445688a903aa7030c048849380a03f2be457b901f21a54ed646c91ab1f5937f62f58dfd074a55a40e08e3e9bfb17ac71f87e309261f7489b8f1b044a422c0e08f9925b623847dd8eb91bfa4ed489995a31276235cb0890ed221d3e660e08f989c9b2314726551b9e7a539c9354e4da60e393281ac73f2069393672688df0fca546a726d1ab2692235472688e11dde087c75288e7115e4ad498392b729be3a143428e0b0c460e9491c913f28fa4cfc73b95a71f7641d439686f31e9e412a99fc3a509224cec99f9438a47339344708fbb26923a9447388af11aa537c91c8e0b074a4b5446b891d2a764c1c10f803b1c9a23847778dc71b8636fc6e49509119e43f40b58fc302fa452c99c92bd272e39dc00a874720613a969a488d51c9a23847dd88c52a12537c4678ea51c160e94a864ea59d4a235446294df26f639344708fbb1ce6495a9bdc21f1c9a23841d2947ca4af2314a6f93492a76382c74dc21f074a3a6a809c21f228a06340d74ea5a6922314a6f953b043e4d2470583a505923a6a96ac8d11e36410273bcfbb118a46ac3d186f32632492c71f8e770c364b548d88ea510bd39ce96d8e729c9b3c6c9a482c50752393480991ab24ae537c1f1913d06f24dec824953591aa087c9c8537b858a404c72691ab29be23549bd9535119d404e3128e3e9c9b46ac95b953b0922120c726821f11ce0b14a6f93072082234401d8dc71b8636fc6e487472a6a233c134806728be404c8a587a92072392aa2fc0672bbd393610f904111a2537c01d8e4d2a6a233a726c2c51b8e370c6df8dc904d2019caef837122960a8a9bdc3a907c60de4a1b913d26f609a40338fbb056a5424726945f2b7a4aaa7bfc483286d382e4618e0aa22f3a4488b4fcf9d7223847e783a31efd4dbe9b788d8a7030c049c09540a9ef4d8c4675307a082234498381e911ad4c1e9a491ab2a1612341d292b721ce54eca6f930729ee37cc8ce88e7043e476cadd92cb22ed4c1e9a4930710fa3a748d5953a9d3b087c74e9535119d3a7674e9307074e21f482088d110fe491c78283f102d640540d288df1e66019c47088090ffa12341bb94671b72414435692971f92235c8b28fe924b648ec85081f12862211c432928b1fda1aec74486b91d6e1b3c2fe92770c3646d44754fc983d22342923ce9d260e0e9c87e88d5248e3f242da806711c2496c7838fc2a48f4c1c43e904111a24d248d5924721ce40240f488d6a0134d24983887d11aa4adc94e915b074e3a748048df3233a4b2ca0495e4a60f46ac9a4930722023a74803845108aa2354a06926726c6233c87e95ab11a20fc49a4818d03224c3c84288e7115237cc0f488d6a00f46aca0695ab11a222fc9a4900711ce37cc0f488d6a00f4d2445f92b7043e120421590071116220482495a51e2d401e46a940d253a456c9a4900724ce22fc95b90e70856420c10f95231eaa1204a048fad2b0646e474e83a508c6412444090e311c20c5c31293ed2b85438e10f846320924d2446a92b721ce560c74e90e32b864b6c37e9416a1c7569446a9363119e560c10f8e9d08c60c54871927728fa05acaf25145ab7a45147215007a81a56ac80388d103d2235a82dd2b70cce4ab2a06d35d22023a7446a940d08a2390c82d88d51d3a440445f821f281a0fc44ae845126ba3f1472191bb035a38c4abf95c51c5e3c1c220934911c2394431293c91eb2219c87395e4ab8b38c4783935d035a505c1b782c7210a238447395a51102219c9e4557f91aa46acabf905b2366238496d95c5282d5036a06887b0862087c45f935d22023a7446a848d074a118c72191bb035a06347df9571282e4b6c154910f247e23847718e732876237c35690511f8a3c1c9e44e73a35646caab8c8bf235655c2a06d57f117e2202880c61d269222fc8d58fac9d3b46ac45f94dea2ef239c8bb840d2109537e88a825b1f594fb696d9416aa77236430e8facabb7125cabdcfbb2af5421e84395daa1ef43dca9d524ba496576a9bad37527d9391687b953a9fdb3fb4aed4dfda1ee37f2ad3d0f72b4d40ee81d95daa70f4e1caed5431a862576a7a7d0f71e9d5406a8095daabff57fcaed5135a076576a86dd37521b53e069ba8f80a1b34dd486c55c7a6ea571aad1d5a32bb555b6ab695daa5ab4b54aed54fba1ee))) (q (q (ReplayFast.packedGroup 6 0x54f47334fcf9f9e4ba446a953d255a23440f188d90c3a44d27e7cfcf11b2187489a4fcf83c623544688fcf11be1384a494fcf91aa2344a738e351d5a235446894e7043608ac7468e912a7a3f3c75c92ad11ce4e1c215821103a24a6a756cead24e9524e468874929254ab6a738e3525593ae63a28e35115a3f6a705cf1b1c1608949a48eb91d223a4c807849303824e04a9394fb24ee3acc98c822b26de532aa7dce0b29f6124cad18225269207049c09527074a3ae47488e93201e3ccca58956d119e058c927912925b643ac3d3877f11ce08c48ac9480a9f7382c75c94fb03c655ec46854fb9c1638d40f188d09c1723648d58e911d26403c46a91151c164ba4a7d92df2ade3cf4a8488cb2a15542646888e71d7246ac7488e93201e2354a8488cf2b46120c81a88c511be00fca1b954a9c1723648d58e0b11b23a44749900f1d7246acad188d5222a231489692771e664bcc5fe8bc7170e2cfc9b98f31172e507c96490d9208223449fa8a631e4a3e047919335166e564c5c9920520c652f459895eb171e481c80d95ed23a231d4983903518a2237c6b992b721ce087ca8488cf2a8a34148b68e8d2b2e355c1d295df217a57e48dd947d1c524c6c5879375203e4cdc621922121b63cfc62d95e118e230fc94e8fa118ae49bca47920f29b63c648be91e51e3a56047bf512da08223448d58e911d26403c46a9509119e40d446f803f043e551475987a726324b6c37e8747074a54d41f4912d213e391c13893d2aa6b0dc41bc9534ab47568c46c91ab118a54eaad1c8d503824d242498e911d2608ac10d936f2b462344a738e449d733ae446c8e911d2649a4a8190f72a4e3f7aa81ceb911b2078c46894e711a93ae67488e93201e49a475c950311a24d2446a8f5124ee4a64a938f3d20da4424b028dfca4d349a446c88d5043e575c93488d91c1649a48d588d8a4d3235478d81c11d223a4c807822503c623449348df32a4e539c86788df1e9a3ffc0a4812f22225462aa2c39b2a89444646f8e911d26403c1d282c9107620cc88888cf21fa062c0c7927d1d6e49cc799940f1ee149f646f927d221e414c79994111ee144467488e93201e52c48888eb724ed3d36112933b1e9a0e941bc9390aa3307040f08df32a4e08940f188d129ce433c46f95191d2e233c970933f22ad4b860e08df32a4e078c46892e11fe2239a970c22b092e4b840f281e12a4e08940f188d129ce433c46f95191d2e233c7ff8149025e10ac1d282c921fa1174865818b031e0cdc9a3847f1f860f2c1388fa89be74d2424b822503824e02934c49124d1540ea8188d4a4d349a446c88d51be6233ca58936320e949a611581e311a249a446a5129838244a28b6d16d04565564925516da2da56fc7488e93201e458c46c88d51c7e46aca8493db119d552eaa58f5aa7b7236403391ab075a445410f88c5276a54ec3128e43206a05ac46f82c527b538fe8b188d911aa56fc8b68e911d26403c6f988cf235654226f9c8d9118a37cc3128e3e9be7087c03383ad222a49141638df3227a54ec9264df3a35623628b1d16303c623428b6d16311a2078c24a95bf1d223a4c807941f2592436446c8bfd075a23545c38483092245b44739035167e46ac96f88df18a2542488a8df3178e233c9b9821f00ce517c85e959ca2c72354adf9269a4d22364249926911b207047488e93201e49a446c821729ce458ca9383ad246149a64629040ab7f23547488e93201e56fca9392692a12233a934ce911d26403c93495bf2a4e43349cb909d11ce39a446a914f028a236488a8e4d1c160e947e5821f21fa062c0c78edca72f3c6c9cb4e69892a12149cb514fa29e2342abdc8c12af5433686695bf2a4e427447388d51d223a4c80788d9090e08c411283a503824dbc46894e72461433646f95bf213a49a48668f1b2a97549c9a4911511ce3a44749900f1c9a41044688e0b299e0eec8ac83bd074a549c10f954b1d3651f476e92db1cd1433684e848311cd50de9a483a5090650dc1da83af22b244241d287471d223c6c86692dd0f523cf492c55bfa13a239c46a92691d223a4c80795bf26923e1c1d28483222a576c81a91ab1e36237ca849041299e233c46883b5075e456401f891d219a3cf4a8d8f3b25ba1ea492cd2591e6646c2866d0cd202541b60f388d0abb756fc7c3926911aa087caebd349222a0e947488e93201e46ac78d93072a12233c87e933f2bad3e1eadf9349118646aca8555bfa13a239c46c822504624db284ed09d2b7e23641128f8711a222acaed906d2a4e07049c0506d9fe22342aedce352bb553ee7468e9123253e1eadf81e311b156fe84e93492356382a84ed09d14c2298c0f188d9115e410284ed269043e0e9446a8e931d1a427446c81c109264e040f1952711a2539cadf90cf11be4cfc87e8e21119d427684e8bc724d223545c38f8729f64dcc7988b9720da507c96490d92b8e3c8c59a906b172648148318f0b043e0e9463e92f31d223a4c8078e8d2b2e4d245fe94bd23fa56845878b17166257ac5c79207203657b4ac693f503d23c949ba88af24425784a538d0523564454a8495b7119e237c99f90fcab1b23444579040ab43079c0df95a12a06234284ec8d51d223a4c807909d1d1a3a4446c82250382124c9c081e32a4e2344a739192a13b4d2433c924a9fe322ac7488e93201e) (ReplayFast.packedGroup 4 0x124c92553bfa6b64efa8acd36f11a1492e46c91ab918a46ac925915911ce19fc46b8db111aa4c1c93395832a56445c8255267a4ce4d749a4953b222a0e94843958b1c854566241915921ce46ac9a493072b6e542c46f83a511aa4d249da91ab222a087c2158e9b1c8657fc96d8f33236545668d59349222a4c1c84395b72a16233c46f9159299d439e8d588d52692445492590e7260e1214a80935d253a421cadb950b2ad2456c46788df28124cecade5501a6924ed48d59115260e56dca8588df05923a6aab4d24b0cea235c6d888d5260e4d241d295692a02544c825929b28463a5482d524ba692492a9adcf1b260e4d6c46c53b591b218749da4db19b623c6c98381e511b136c66d888d92356382c46a8fcf1e3636c4a0c950b11b2410446888e1075a0b148d5911529ee54f4922821f2a6a538c4738e671fb61d1c7a188cf26c648c2922d24511c1506646f8f1b0e7e1f9442c5245843e0eb492282c7092250626d8cdb1038254f47e782251e36382c4708e8d1d263a4411581e311a23ae471a874511ce38843d484870856233c808937f00ce551483491449d23235474894e703c62342748d53d044a4d247468e912326549c24993809b63382c47083ad062e3c6c0f188d11b62237c8c89151119d53de799806729ee3ab2733ce8d1d26)) (q (ReplayFast.packedGroup 3 0x36c66d888d0a6b7445c6d888d126b64d248ac935d23554d6e88b8db111a24d6c9ae91ab1e56560c8db88d728f622b49df93071fc21cdc9f9952b0bce4a82a95d52b24964a92a3dd47b11a954aea9588d4a49718b446a4db19b62492c46f8e350e8a499c78d91370fc63e6484588e11f765162925c7e524cf1d1478d92669f333e6492551b7a36e492a8d5d1ab26dd3cae795924aa6db46ac9b6508ba116492a9a4c22d24954d760e0924aa09724849255117842e492aac1c22b24954566243924aa6b7124c92553bfa49646ac10f93bf24ce4d6c4738745236e121c8ac535ba6b62182933d35b10b14c1e9ad885e9b63) (ReplayFast.packedGroup 0 0x88b935b11ce4d246d8904b26d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x210000200000000110002000000000020020000000000000a10200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x210000200000000110002000000000020020000000000000a10200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x210000200000000110002000000000020020000000000000a10200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 59, 113, 125, 169, 184, 188, 225, 244, 249] 0x210000200000000110002000000000020020000000000000a10200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
