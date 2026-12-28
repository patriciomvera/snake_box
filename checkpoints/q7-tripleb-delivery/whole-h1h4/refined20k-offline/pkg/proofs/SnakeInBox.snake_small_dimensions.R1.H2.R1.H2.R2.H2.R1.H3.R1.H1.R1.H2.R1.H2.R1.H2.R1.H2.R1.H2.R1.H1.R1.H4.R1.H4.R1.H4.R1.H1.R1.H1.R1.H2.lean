import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xea1a432845) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe95cb252)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc2d7e23c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5602c)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c440871)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619268)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd8daa248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e264)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc9d8c240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f725e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc037e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x17a2d4568a5)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2444688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd55a3246)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc658523e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7506a)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12781e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5788f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13583a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf4de2258)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdc5b124a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2644b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x117e2826c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466851)) (.fork (leaf 0xea19422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x104159) (leaf 0x105e04406)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc4581300)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e88d)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11161b268)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12589a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10c611266)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcbd9031e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f93f0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x20220438861) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x17a2ec568ab)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x124818)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x109e0c264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc7d8830e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12f82e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021fc3d877) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe37a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b897)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x113e2043e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433849) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x85)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d8aa)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b324a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20238440861)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x122814)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff260)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe7dc8250)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1a233c668cb)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1378be)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466851)) (.fork (leaf 0xea1b432845) (leaf 0x138840))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x5d03a)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f44087d)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbbd702de)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x11318d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0x102145) (leaf 0xd9dac248)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x720dc1a833)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcad8e240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xffdf825e)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x2022043c871) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c578a7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x115623444)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235462855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb6d66234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd5da4346)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b264)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc758723e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x16626c49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfcdf225c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe25bd24e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3545a895)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11361f26a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbfd782ee)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de4258)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdcdb224a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xced96242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe75c7250)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd219431825) (leaf 0x118e2a26c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb4d62234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12a8a4)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c437869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd45a1246)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11f80e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba24c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x111e1c268)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf3de0258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xea1942a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb024a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x121892)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x10e195) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x20220430841) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe65c5250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11762726c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb8d6a236)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd7da8248)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10a60d264)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x120810)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfedf625e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3785f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17a2ec4e89b)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e80c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf7de825a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda1ac32863)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1348b8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11ae2e26e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe9dcc252)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd1d9c336)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5b036)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e440879)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xba56d236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf15db256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd95ab248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xca58d240)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xff5f73ec)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2dc578a7)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11562326a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x139842))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6565234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd5da4246)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xda19416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b435863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc6d8623e)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x79072)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xfc5f13e0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3345686d)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3544e895)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1358ba)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbf57723a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf55e3258)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdc5b1360)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14266)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1942682d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xce595242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe6dc638a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba354668c5)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11862926c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a824)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xde19c2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x123896)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x110197) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4d82302)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6b056)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x101153) (leaf 0xfb5ef25c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b9370)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b434)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12c8a8)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdb5af24a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x121812)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768b1)) (.fork (leaf 0x20220438841) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x17e2ec578ab)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x116e2626c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1a433847) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8569236)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x124898)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c416)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14227c4e89b)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11462126a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21a433829) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf75e725a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b3364)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd219c32863)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x122894)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e27c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11a62d26e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234466891)) (.fork (leaf 0xda19422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeadce252)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x154878))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x105e04262)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc3d802fe)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x6604c)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12e8ac)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc4087f)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a432)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103145) (leaf 0x12581a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1338b6)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2744a815) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xffdf83ee)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x2022043c841) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622bc568ab)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1a433847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11b806)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee5d53a8)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd65a5348)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x1722844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b414)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xf61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe24e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c4f897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x113e2026a)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d82a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe3fa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe75c738c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13783e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb5563234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xecdd2254)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f88e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x73066)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfbdf025c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba372)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f88f)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x111e1c436)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x115195) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe65c5388)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec5a8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11762744c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1a433847) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd85a9248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10a60d418)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfedf63ea)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe3dc024e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17e2ec4f89b)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21a433829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x11e88c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf85e925a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xde1ac33863)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1298a2)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11b62f26e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f64a58777106d13ee41e89f7107513e64a58915106d13de44e889f059113d63f887eb05a10d0e4a58343106e13ce48a895289e3251c28e87f10f7513be42284ee89c3138441284ef90920b42276c2d5058d13ae34389e50d0113a6085810d0595139e48a894a89cb250c118899b0459138e1ea894b108a20fa270c94910420b0441244df868a0d0416344dd86360c8416544db85de0d941ac807289b3369c6db435f86be307a26bc35f1839134e1af8c1a89930d7c60c44c786be305a11ec23d1669131611e8b32898708f459844c1847a2cba25fc23d16590d2e1a58b26897b0d2c59244bb86962c8a254c34b1641127e1a58b1e869b0d34584449d869a2c1a24dc34d1609125e1a68b02892b0d34580449180162be2247c3a3154512361d18aa088e30e8c54f446f87462a72235c35b15010db61b68a7088b70db4537437386e6298a1e0c37314c10d5652983c106aa291222bc3c11481114649c8618883f24f42c343e5927215aa1f0c9390a450a7e14f894c87b7253c48a877911610f6634389d10d090f5e01f80de877f187c342439d8c0e18244af4367820224fa1afcc1300023052019c93f01fa00cc0814193832619821abc94705fe016c18340898ace02244a4434f8b06252a1a6cafd05f22bfa1a5cb1b163a055e31386291286055c4a7434996162654586423d96520bf459540f995d22b9c4c68abc81db2b440768ad28017002c5718ad115a608f4005839f07462b8c07c8a9315462ad400583a306b62b8c07c8ae515922b2c55e8ab115420f5c548423d954e262c55440f995a62b4454489851515002e1ec80f907462a941cf8a97073a2a1c1b68a77047a0d2c1a6834f06ae0d240058db51b66281a005c00b14290d261a48a2286af0d7c516434f86ae28ea1a6c34f14950d2e1a58a5a847b0d9c53440f987460e7c1ad836d06e62ae455d8aa715522a8c5498a9515122a2c5418a7114c603e41aa834d1486291451f8a33047a28c207cca53149a293c07c83be87b30e8c1cf835b159a2b3c55e83c7156a2a8c54a83d7950229e44bf8a7a878f2af4553898915510f061e08a2f05da28c21e0c34d14650efe2eb893e87472a6417d8a9a873f0d6c1ce8a8486b70e7c1d1835b06aa0d3452a8a57149e290c5228a3f1466089451843a386e629921cfc36d14e50e761ce837306ce299a1cec36d14e90dce52e800314bd0db653582ef14d90d9e1a5835b14b10d2e1a7834b14910d3e1ab834f14710d5e1af835714550d7e1af83671b6636c450243678016284a1afc34914410d6e1a58355148d0d2e1a7834b146d0d3e1ab834f14510d5e1ab835b1b6236bc501435b801628421abc349143d0d561a5834d14690d2e1a7834b144d0d3e1a783551b5e36b450043558016283a1a7c34914390d361a58a25069a0d3c6d58da913f90d3e0058a0a869b0d2450c434b86960d346d68dab13fd0d360058a0c8697286c1a4c93b142d002e49b8a08801300244e3800a862700244e2800a862300244e1800a861f00244e0800a861b00244dc800a800f00244d4800a800b00144b7800685fb00144b6800685f700144b58006800700144b48006800300044b3800285f300044b2800285df00044b1800285db00044b0800285a324f449c895a859724ec49b8958859324e449e8956858f24dc49d8954858b24b400542c38f16001a160c789000d0afe3c28006857b1e0c00342bb8f02001a15cc75900050ade3ab8002856b1d5400142b38e9e002a152c633000d0a2e3188006850f18b400342858c56001a141c595000d0a062c9800684ff163c003427d8b1a001a13dc555000509e62a9800284eb152c00342678a92001a132c547000d09762a2800684b3150c00342458a82001a121c53f000d09062868002847b142400142258a0e000a110c0070a0a001210fc0070a06001210dc0070a02001210bc00709fe001210ac00709fa0012109c00709f60012108c00309f200020fcc00309ee00020fbc00309ea00020f6c00309e600020f5c00309de00020f4c00909da002a0f3c00909d6002a0f2c00909d2002a0f1c00909ce002a0f0c00909c6002a0eec00909c2002a0ebc00909be002a0e9c4dd0011070626d8008837b130c00441b5898200220d6c4bf0011069625e8008831f12ec004418d892200220c4c48f0011061e246800883070f6c004418187b200220bfc3d7001105be164800482d70b1c0024169858a00120b3c2c300090596160800482c70afc0024161857a00120afc2bb0009057615b800482b70a0c000415985020002096c27f000103ee13e800081e709ec00040f184f20002053c275001102960b58004814705a400240a182ca001204fc163000902760b08004813705740024099825a000204bc0a70009025605280048117028c00240878142001203cc09f000901c604e800480df026c002406d81320012035c0970009019e04a800480cb01bc000406380d60002030c0670009017e032800480bb018c002405b80c2001202cc05f0009015e02e800480ab0164002403380ae0012014c0550009009e0148000804b009c0004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24ba2f9c7bb128d17be41d894a8bdb20dc4a545eb801224c2290c8fd12a503fe07f893e81fb03f449f44fb89f6252a24dc5f3127d11c62f5893e887b17b449f44398bde24fa1b9c711128900fe21c843d12b900f601f803d128e14844a040b1893602c45788af315d22b9c07c811315a22b5c5608373154e02dc55440b188e22b4436d86b501620dcc5618aab08de199c320845b078219cc22b8a3d12ea28fa36dc47115a21ad455e8ac106e602c655380b1155116f666385bd1991065e0cb89408db30b8417382c68daf254c36046d5817602e416346d392961de427c46d196d61a4c5b646cf87d60b1a081c103127d143e17687950a6a143a366c0af022203821dfc68b077d1b1627582850d1e0b4235fc85710b6257a35ec05f05951aee4a889b308b919ce3398a5088e311c456d44a3894635f235cc4a31af51ad62388adc8c83190453e46678cce2a32359c94700720184180462d846e08d44a382cb053218b418346b18f72251a352c201132e0812351cc850646321a34ecbbb0de22ef2343ccc710963322342c94705fe058c180467b89be0ecc1d546778e8614ac34346758d4207541688005059518965fc835b17ed17365e48bcb17762ef45d789a7174d124664287f3190d120e4708483129d12364a38303860e25cc181446b928608bc113842900da1832212c94d053a12b420643c7908e210c4af43a381ce25cc071439f928608cc117435b8e8e25121a6c5810bd50d2e312867c869305142ed432f928e091413387b4847b0dfc425894881db10944a740eb85da143a05ecc85065e321a005c3490cea08f41a5836d16320d34246846b00160d6c1cf83a315f22b9c57d8aa7078e03ac5538ae7017a29e2075ca81152a03b45548aa715d22b9c5448a8b01d6173449f40ed95462a445508ab7159203b456f446b88d62ac424880f91589123624880f9091a2b24570800b15f519d60bc8b4286932d5c5aa8675168a0d245a3467586da2c5425e84c5093b05e45a0436d893a19d42388ae106da1234565467595ee11c456d8ad115a62bd4574898f15cd11c61b68ac7158a0f1c1b9c35515590db61aa846b15650d5623886750cee0db41b9867306a919de3208a7e8ceb199c5474673949a14e45274671980a001c603466f987e00146204567989a159c62682db189d159e4a38797189d0f562b3893f19ea0f5467b456799ea159c67b44af929a353c2348d50894725342578d79094635da257c4af12a519b66cb83131b31123e6cf80091b4112362358ab7091e199c1cf8a9288d71234336864108d519b63338a908c8329e40428a7a82f32cdc0bc8b37128a190459c417992822ce40bc89508cd7252c618877b1865089e11389428cd325341ef850684af2eec12b8bbc8ccf2a240498a8a8cc731fc6488c93190a321c63c89b518e11976168865b85f60b2a32bc61f0d05195643b887512bd193e3fa864e888b34d42228d368c9f1fe4168433d867a1fcc4a3464d8d020a1413a82d08c97209c4a442858cfa0a143404649867e0cd416542318462250a31bc097010e07fa251c4a3129918d632d89408c670edc4a346318c822512317c93f0bde09fc2fcc5f905a118b64a38233046a08e416583310c2a2572315c1d903b60b1a314c947060e0d5c4a68415081a05ac05082ca8c4f1de441f46219302080a30cc235027a081230bc0e301d21c9c01d89408c2b251c2308333060d184e0ed80728c2302bc49f460f929a119c1f4840c8c1b10cc21a82ca8c13200c40582d084ff24fc2f7827f0bd5181e26e83008be320844a4409b844e08b404d85e3846e0b2a2f0c08301bd177627788268bb707fc4bd820288d311a44a845d7929a10d409f84108bab253421a813f0825091e5dd82471779174e65188111949174635586a912bd17264a286c88b871e6416445b9928a1c9c2dc44af9aee35e42578909129116fe4a286c08b7b214c42782d08b73251431c859f0e861c422cec4ad06d5166e45f88c512bd166641c894a8b2f2dc45c3423b977608ec5de45958c6e13fa2c9c88b10cd16464a589150eee163e41f89d710710416082893e8b1b20a44a4458b8ef2237c29e4587907e276441e458592861b1a2c1c4a7040515fe225895c8af7358c1878d648aeb34d469b88cb119a0b422b9c94b0ef2245441b4107927e09bc083434f820e24fa080c93f13060402049c093069e24fa2b8cca1196115ae680830d1a0515a66c185688aa315446c645698aa2362a2afc55f1291159e44a894a85430a844a6456592221d24498428b9282196c14586588ac7253c45989fb116d155648a85548abf0dbc4d683708abb1a34348895e8ab30c3c2ac455b9a6a10dc69b455988be10bc23a8492895f35dc2578d788aaf1f9c4e887e48aab1de441b4553928e1edc4fc87b48aa3361c1888d888a9f1b2c36482c88a97188416445498cfa279c33f45478fda1fbc4af4545928219644f386568a871dcc3ee4541882226b4209453f907a252a11fcbbb047e2ef229ec7df13f21f72270c4e1129114ee4a784f707b5148e3a187108a37250c360450d8d82254a265c311099505160a2894c8127024c4a185851295142e1ef845c8a130b4427a876d0fc9141e4a6840d082a028421982ca89db0b7427642bf906e0afc41d450582aa108a281c943029208c2280c6a50d5213ba27fc6230cf9) (ReplayFast.packedGroup 6 0x252c27782d10eda1baa289c51301d5201e24d89d70871201627782d10ec21bba258c4b11299200e05980b5058d1fe64a3846d00760bfa116c22b133208b23fac2c90fa603aa3f6c48308fe1f72095c6cb0f961f242a74129825604a44ae47e591be0d2a3eac94108da050c3ea8177032d1f564a0846d02860a443e781968a2f145c07547d38c8a190c16447cf82ea0b1a3e6c7dd0fc20af432647cb8c7e18f416447c98a3203aa2f0c02f0bc105460a886e08f7302cc3dc4305860226ac18247c7928206fc01c81988f830b5c05a878e8d9f0fa436745e184be1782138c26904e225723dfc7390e3a1bea3dec28f05111eee01780b502e200aa3dcc25f00ee037a3dbc94108e6050c0ca899d032d1ed60dd81bf05951ec6041836a8f5f01dc2b247a19282097c09b81968f1f00c40be802a87930f2443d89488f1b0ba417582c68f17272401e83c510d2037c3b1c08312910f163b1886d078a25223b1c873128d0a7e14f8763128d0a5614982950f13252443485f08f0f119416782768f0b01fc07144d39a2233b426947839996336a3c0cca719791dfe6538cb88e2b322464d471388de31d2388cc6118e919ae6308c7a8c4b1894335470f97822f5a386cbc117b919d62b68baa8ce72e545d54671972a2ec225fc4bf170d05e60bc8b628cdf2d2c5b1466d82f22d722b3cb4b16b9131e25d8671191512ee237866f18ed11be2b3846f0976131c61445678ace318a237c65d08de1c545f7465d8af61c4c5ec457b8ade1c445e1456f8ada1c3c5d6456d8ada1c345cb456d897e19cc5c444bf893e12fc5b9449f82f2127c5af4179892a05e45a6433f867e1fdc40083350cb9149634c81d10ce9135644c856e897b239429244af925215b21c4c4d507110d561aa84bc88af0d5456b84570cda2bba24ac355092a15ec56c44a3895e128a38bc71709451df66998d408ed734c46a047679a6634fa3b2cd311a7d1d6e68b8d248eb3345c691475799ca15aa3aaccc519ad1d4e6618cd68ea3331466a474f998633523a3cca119651d066408c948e77320c64a47359906325a397c4c918d90d7e5f1835e8e5b2f941af472597722f32391cbb717991c865dc8bce8e372e3c5d0400b80162dfa262c00b16f912f656b849486ab12f41aa8aae897b2aac561448f9b1e123a24ecd8f1b2502c60588b6688b702c45b2400b8162002c5b4436d88b62d3a058c71b093a131425e80b106da2c5a38dc45b16a51c6622d8b50891f364424745519b0a1542251cd7309451ae66b786b8895f353425747179a9612ba333cd490ccd19066a386668ad733cc32044d799e2135a1eaccef0ad60f5467d456b8ad6341a338cc730cdf159c62f44c9985e1322261cc2d0985130661584c08cd7309c25d4567898e159c3378c250cd630d2337c66f1885159e2b38c5086bf2fd41af44a997e612a224bcbf1092d18965f6846e898f1c54263867117d618945fd46718ce2302238acbd50e272efc388cba90e1f2e4c386cb850ce72dbc25fcb5b093f05e45a4449595da115a0bcc66d02f212fc24f8b0f15d612520bcc179167519b656a857b95562afa1e0ca3f0781136651e83c0891f1364247866d1b39123e2478da489b313642bd866d1b3515ee2478da2895f15ec6b084af1aad15ee2bd8d6a8ccf199c6af84af1aa9199e2bd8d688c8319041ea8cfe8c8315ac68544d789ae0f5467e44d78ad63422269c4d307aa33e2269c56b1a09132626484d30cd630f2269c66f189513262b38c588987130c264866b187513263378c488987159c62b44c18982130c3358c38898719bc62344c18ace315225dc4bb098219ac61b44c18cde311225dc56718a50d7e1af84bb0c4a300a25dc671182112a626b84a90c4a3002254c671181d125e26984970c4a2ffa24bc671181911be264846f0c4a2ff2237c6711815116e22d84c301622c4c25d445b82f22cfa22bc457098212a424b8b1088af05e459e43c188de199c320845b0782115c33943ed87da2532384cd590906356a381cceb077233a2309c8911295026e04d8942829f0bbc0488612825f0be40bd814f025d1c06000879d0eea1d6a32bc68b0cad01ce177807700e51bf617780ab012201ca310c235027a188430c456585de184a282c8851122223c30883aa882324544a78919123614144a14009801215920cdc94d02c605ac2084199928206644c8819a8203040408242bf857e252a2a0c54112991bee388894481530bec05444238846253a330c66112810dae1b589488df300043ad46f79166253a379c8bb129d0c4618889268de300143c746ef904e2522376c83d12951bae41f894a8dd3208c4a4441f8126107a144c00105111b9e41289488a9b000c2a6430d861a226a372c7bf128d1b8e3de8946881b10344a646e185f204ba1b4c36912910dbe1b7894887bb0c341ee437186e2252236fc2ef00e50bfe17f894680570bb40154415882a2532205c40b12991b76208894c881f103c4a6441388262532215c42b129d10a6214894e884f109c4a7416d85fa05b2249c30f0925067e0cf89408db706644a04069800601a20cac195128111760cd8940833b06744a0427788ba2542115c22b128508b61168942845308a44a14007800e09da117c22f12850c1e1838946860b0c144a343018602251a32fc65f1281196632c89408d6b1edc4a343138626))) (q (ReplayFast.packedGroup 6 0x251c232829905ba271e01882fe8cd32534256829b0cd127160878111007e13a2454c463115117365e585cd174a2eba28ac63b0a2a03aa4e1c63b0a1d263613185238a4625122bfcd351a6e11142bf476390d21d8a465c94708ca181a316c62d08ca251a02dc05b00be0372055c0ab015a0b1a21bc437089a253c16588cb13191ace34286b3059527064ad8d1e937f1584168478789121e1a4ddc94f0902108a4dcc94f090210a22d9c5b50b660b224c3c083010a1e2207fc0fd130e03fa4dbc0930bd905460bd815093630f14434836e935f0214072499d8d6e1b044ce49ad82c60cac165462d8c5a251a4d4c049020126764ca89429333250423689988c5b0c1401b862c933300ec0cb4607928e0b3c3034995826608d42ed498f806e23a24c6c00305a10a1e1438682860705940b483029317251c4a6829d0c5126263bb86f892ff22142c545b78b4e16dc428897e930b250c11789830455260612f81fc92ff00dc1e180e492fb0f0c4b549778c6209da4bac9450d6d1cae3958727006e03724b9c94504de24421edc8df07b5189e442862692df18e4291496d806e0b2a428c5b110a101ae1b3806b01f917e66388c8d191e124462e871083ab037c03880e083a32dac5b681d103aa0b2a2fbc5f70bf125ae4a3829d08ca0bfa36dc197013a1b6a04fc1fd013e08024b4c5370871259e087811112b910964a68465084907d6045807103f507ce0fa81f30819259607c849511722b424b1c5ad0c7e14cc3e448b782020e3447448359a76190435c45238b62148a418c2fd05a11d5e14f84c50df11c664a488b70dd10f261e4875689a720d41e484d287ab0f241ea462590621c62237c7030c490f064188703078211bc63d44c18e0613022bdc831078215ec5ee44c38e06130a397c7030e5d116e418845a86db20c41b64179878220c40bc40b1906202c225dc8310e060f0425d4713878220c438187128ceb20c41e086748adf20c41e0856e898f0f044188703098e326a336c3c1106219b232ec8310782197238dc3c1106215ec5eb44bf90620f0425f449f90620f0424f449590620f0424a40f990620f0407c456d90620f042b68bb08e2f002c38d47098e121c5a251c7090945199e38486668c831c24320475b906a1d6a3acc8350eb1135e1e484d68ad70f24673856a92c320d4689495b906a345243ec5a30b4a0b22150c87d06250a7e14f82a112912566086803501cd255e0a986e092ab2534165860d0536103a02cc19700b2067249ec833129524ee4a78155045d24e61ef894e926f2524164875f0be124d611d8bc88c5f24fc10b852b0c5d24ce072897101c524c63ba883e925f1ba44f986e6925b24fc05781029257059416547b7928200ec12f87b69253321419f8c86924f0edc01880de923f14dc46f87dc92372eec12a8bbc922f0b4c16c82c69227252404184ad06d124463608942921715e42cc490992920ecc2af490595d217fc5734901928a1b0247dc3c11062127c368859691f3097c06f48f7863a0c7c4ae48f58f3e23b6442886681130a7c1b280890be123ae04180850be123a6070897b01c921b6436894a91cf2544236817304ed081603e8237040923960a188e486ab12b41aa48e5807611cc0d048e1928a0dcc2d6854e91a71a8c63c8c5b18c921563848d2f10aa1df42518641118b154435c856911a513163c887950591002e41884c511c22d6446c88c50015238622d800a91b3221c5a2483592a234341f68d0e90632c2c0a28b0c8e131c244a84703906220d44a443c98e060f244a348d39b2a123a462c36d0161201640289488b5f16bc29887c891871b445a348c188fe108a45fc941005e119c45ec143032d0116022802d005522ee3f1828509e922e6574811315cd16ae2d585af05910b0602785fc85770b0415d86ea85870b0c15e86ea8bfb00bc01545fb8bf617f44af48b793a61632021c02d008600aa234c469129922d61498603855e0a22300c6030c02257a459c0a305951b96345861d07b11b8e37186e49163245443a432986520b2a03ac08d00e922a622f895c91471a2c168481d8bda2074375828105a122864a58919113716042f648559a7634f42ad8d271a55115e3ae86f886ab020c42a40f986aa03e422b44d98392048c00343c189b200f41e0489998ca31e244acb6b0d4e2db2448c0e300ae037a443cb6b03862db243fc52f05a121d64a584ef0b1e13ec3b8857705a121ce2be82c88b1f163c4a540ed929e03b44d7842890db21242bb85ee90c3346c695485d80fa1832151c949053e24dc151485b812601ca42cc07d04961a9242bcb91173121560a181fc90a3043449f46f597761bd45de484d8286104a141c58d050617c241fc75f0df11f5e4a587d711b20f1c375483d85ca0b7c163483b811e02a241cc7e113ea1f8a41bcb6b0d322db241acc210542308a419c9150972253a1e4cce9079233aa418cc21053e308a408c431102120be37582810bd920b601e80e08dc7272c371482b8a6e24fa414c0350595209e5748ae7104b048409382ca90470b44277876d1081208665f8cd080eb01d436f47bb80a21eea158c2b1051120764a5876d0dd60b0c3f3481b830e257212cc65904b2197a40bc23d05952046217895c88f711ec4a746b197322eba2f9c6b113e617ca407c5370b15202e28c82c888f710bc23d84289013) (q (ReplayFast.packedGroup 6 0x3272551c93517192a8649a8b8a953f326464f4a9d8a72040254dc26b12b91bce3bc86f29533248c2f649fd875a27f254bc1390dc12a560a184a10819045613581151419206e0a386e08dbb1b7440d81b5881a06d436e44c7928e0edc3fc44bb926a326452c84bb0e2a2a2426348c5950e128c4624a9384762e92548cbc7172219ca126c24d12b91c363868496951f11cc0cb41fd827607f2546c93f111625a20b4c16f014a0b2a04ac09500be05a2098c1310dc12a2e0a181fc95131e0c6384a8792962a1c4a78d7f12463602543cd7f0972360212acbb50b99094612a8251059524d65c081de8d87250c5d38bb31269077e4a286c303be250a542c291150710544cb86dc9503178c3524a7f80ba0b2a53ec3b714c129ee29284ea8c0f1d0c47040398072181a53cc9c11a5929de3ce879f0591271e1e189c694eb0f0c53747cf82ee1f3a539c70f08dd232e4a382cb006e232a538c29d060d29be01b830894db14d43f14a6b972208ec5cc896494d3050c5324a6787ce12842574a6584be08124d9c9b30755298e09e81a094c30f4405783aa94bf296449f8ad31172127a52ac5a714a9297637c82c894b704ec09748358bc608c224aca59092a20d252ccaa7016e2aa251ccb9b175e28e2426c537111e1fa22c4c83318f912be4a684671099107e20f83e5095e1622125c4dd049623da482c14103fd125624a80f9120a2b4a52bc94910d2163252ac72706e516be3cd85ae876b021404186e8875b0eb41da4a53929a0b2c14d850694a3251435b4649990a19246434a4f892e2f145ed4a4d990a20c46434a4b827210324eac539009e1f8a24bc75b092d11be3ad846e89531d6c254472d8eb61cb21afc75b06bd12ee3ad84ba8e271d6c38944c78eb6131a2d0c5a113a929262d0887110cd291e1e18948948b02ec026802a948725441ef8a4188ce09da10cc219041a1a9251fc94d028210d420948578d0e32da0d2cbc90b9a1a7442b418f834a063c20941fd895a07f21f6c3ed12a11f363cf87cc8d5b2dac3568b6c947b252c3b688450b0d28ee29b8743050920066428801190d28e611d8bc4946f1e7c29a87dc9443252c424827d0bdd0ca669a8d37119a288205ecc85190e02f4194486d8cc2272c32f4805842e087c402480990da202251ac71d0e52257a29dc6230a751a06297868f0d0126fe4df8948946700141684a3180e20e8a517c07d01d1032e06380cb05fd28b6050841488e315f423849bf937e138241dc07d10752306460894e945708e4119895c9453023c4bc4a27928608d40a689848c1332143048c86944b042c1d14a23927e0f44027802b018e0d9a3adcbe904c62f9a058c75b0162268c5b040b181622de24d1cb6b16da268c5ac4a219a6a10dc69b45178b4a145a50fc6050c160b42053c1fd014e07fa50ec1d907e2255a50dc08304be28660fe8a17934a07ea1b8c941007a097c0cf415f82ba057c1b84a1582de059c1b849b190d20f144d8816506d5284e4a3846505220bfa289c79b0a250b060bb82c0942316a42d682c8941f0b2c2f1808100cf01c404380670151269e6568d3b12c332fc6968cd1140627024adcb470cde25045ba8b77110e2d642b3493b8dce24bc1dcc3b9128d24c61168925999a333c3438cb70efd1dee3bd894a8eb31de44a543b5876a2572392cbbb04a22ef2390c7250e422eec5de8bb3174e269c5d2470390d2219a2cac8df0b2911ae235894e87930f24381456b8ad61c0a260c56b0eb1125e24b84c088b7116c5bc475b81622dea381c95b0eb513264ad8d2087ab0f546658cde8987130c38184c918dd22d62618c6a9067130c63443d587aa258226bcce309ad064e01e81928973252c49284b912850b7e16f834111691e1e3c389508f63252425687b08c7724644a18915106624ea2d7c63b0b5d18be10a862e91cb097c47242c1815a0b023dfc79112611e3e3df89448c070b743c742e185c2180a0b8c04d02e10c0e181894690631fdc32488011061270e28c89c2886f113c21b415187e20542497c92f129117ce2f98946860b0c144a343e5810a0f92337c6250cdd283649f808f0205282e48a852094130fbc503c3f1058d28160a189408b0f161c4a5460387de180a501cce109ad280601880e48f9b14d43e649ff929624642f749fd91ee0c1a4fdc04f020927e61e4875882e302b40b885fc93ef00bc07349f3867227844ae49ed893e12fc2cb888716b127964f2894b0d0e25224bcc93f020625e41a7406780ce01b410043a380fa0e8a4f4cccd045b258466e83d4811708b44a14087810e025c100407180e2022c10048a38d1e228a4f3c5d105a120ee00e801b002a178c41d49cf812616044e749e5998e0e1466449e3803a006c41345f58bee17d24edc07113b52786642833d190d0ce66438c85067226d624889468f0732144da8c8689a71e0c26949dd98ba1e9462d45c38f36170a4edc08b03fd1f8644585370fc1276649f888b08e1275644589d390d6219a3cbc94f086a053407642db85b61e5c4a342039022047c092860c82d305a4165407983fa01e410149d192862e9434e8965975e2f12103c4ad0106081a41acabd12c9091e6968834837f00d40df81a0847f091c11f895c907713a441d45e3846a178a4e7c0a9046e250a211c42302c210a233fc61f11be19fc4f586828bc30ecc05a85e09393) (ReplayFast.packedGroup 6 0x2b8a1a6c73f06992d0627b898895bb24fc59c8adc967f25340a085db014a104a59ec93f16722ab259dc77b0bd92ce60ae8163063128a649f810b14512cde4a7814b086a03b2599c23516652b1e49f817d02f60b1c36a8ac6966b05ec1634b338282176a3e0c0510f811aae02983d10fe60c62186c1c503920b2a132c6ab0ba2099413a83c706192cc6231845f080e28ac2ed47bf913a1efa506c93f02162832597cbc509512c264198b08965b09240b6407980f20b2a2ffc5ff01d1276624a89d8965700ec1db80e08907120c4a84b29957a297a593cc910e8d1a76539869d06612c962488c5c93b319bc57149999282097c4cc48bd98e2124455a46098dea246c54f40bd817a0bec304469f89de1a7c1e3482b84be22f224ec82b13b1123e24e848e93eb17bc4fa8598962b13d458a4b05927e1d0c3c9893f0b62222c3f085371609203e447880e964721e457f491f8ef2223c48f4af988da2be23c1c70d0f06125a590c53704fd2c7e3a186430fa628442384af980762be258ec5350a2d126e10a849a8b2716c42c94b1b999a135a4b8c74312e12c6645a8c7c962f333c26b4b158a5e1f8a553c175154d2bfe2b08afe8bef05d42fb41bd830606f2589c7d3059214d41a5c73d06952c464a382d7098d2c3e05b85b1144a24fa586c88510cd1bce4a789150de5287e4a286b68def187c37b469795d2287c57346958d2a1a5c4af490b93ea242a585c0f90acd2c2663e8aef9922238a41bccb50efd17d65b58b6d106e07445698525000a14dc44785770b3e1d0c2fa4ae180760edc06f412995d204a457349318f0224c2562cb91173219c45774aa399823342186c65506192a86335849115bd0cde17e84e886632e442b78a73152611ba12bca2b066e0cc2125c24b049223da126cbbb177a095c1264a9f95c22daa2bdc57b0c810a965b582a516d9288e264894d1a5a156c69d877d15891cb605a82e51445130e39684c286bf0d7c261472f8e5a1cba2a8c35f0e5d12762a8849c8e8f2a7c3a34a67953e32ba471ca9f1959116e22d8aa2816302c455144a997c212a23eccb7715411f5e47187d90fad185e1318616938f271c4a3480584422012334c01d003219a23abc1f904221d5a4cec1df13391cc6131873093a31abc4a243e394ce25320c9c14503250b7e1f182de92c71e544b14451828a11424d3c9a713a105a604b8168960f111c22484e8960b09fc27a4b0390d223b2136c93f12ce09b44ae4b01927e259c49649a9927e04344d446fd80ee1bf2579cae915ce2bcc41342a999a232d465f428985520a2256ec4e906cd2b1e04880fc8e3701ec0a7446f8e3611ba48ecadd1a6908be4fc8cd1158d01b6113806d045d17ae48e85ea95f7184c0804a39978a1c3208ac115127d269e57d8a3886630cc42f1474d996a32ea2bdca9f134d126e49f82170935125e2bd84968d331d3434c4aff90921bba57ec5970ce125c6298867c88bb06744b8845c92b7256c5504aa5991e2a9257dc78317892be61db8308837b06f44ae4af795a603e24d2cae915ce26944134993929a10544c9840e95eb241c4a947838d3a2e9a32dc78308dd113669a8d370aea113c226865a95e7001450f470f84de03f211fc46f047e1c3a400c4c91a591e0e56c870e8de3321464388010de110de46684368bf32a943c185f895e331e456f4aef93a208ec5e24a8f928200ec5474aed8246080a575c435138a21721cfc94304d20e7a572cbdf09512b8e5ba8aa095c314945b64adf991a2a924d2c2fd143d0cc61988a2a8ad3159c2cb400784d2001a123ccbf0aa2334424e8a03091e27041238568845326941144add958234da4c8c1ff1322080256dc59717352b662cb867295af319c63c4ad58ce629ca567ccbb152332345528ca893a32e6c5d289d1175e2a42566ccbb13d12b2e5ed84969593165c5cd8bae958f280c3b289c11a5a34ec562c64111892b0e255895c93fb251c16689fc8cbb19742374ac1889a113c16546e58e7a1b9242ec8e9006a21744994603809a02b43014abf94220b2455dc53301d509b613683669573259c4bc4527806200aa289c5270a251c5638984bb0e2a2ade3518c5a952b2a544a64ab58e221c52559c75f13112ac64a383b705fd24d649a894c81ff03fc49f4aaf92a61ada556c4e9020117ae3a285ea955725143604aa9811e0b2a486c90d0a412a0e09d86e0943b2a0c4a648099296223c40449d78ee2163a485c94b1092242a350cb590cda1a82449c53501d5199e33388c48d43165c46188fa8d33224c2f54283846608c20a3c28309e904c60a381308c5f1a6433f42a58d321a841684287854a0a1a2fbc137143912d649e84b50a4109465dd82511779126e2fb862f0a56275c24d4aa7826e1b82543c14d02d924d60a1893494b321e449b49ed8e261c52378c7f705a1166e2cd86f08d731ae42b44485890a23da49ac4b1081923ee49a8a5913d9215654388548eb724d452c88fa8e2b326438a43c1926a29643ad83c08af7296449a857a8e8f32643a34571993215c20bcca5902f11c4e52c89350e2519d652c89350ce915be52c89350add19b652c866c8cbb296449a865c8e37296449a871a897f296449a84be893f296424f40f994b203e22cbc9350b2d15b649a8a590ad91c5e49a8716801724d40058b8f1745154654385508ad32a1c2b44aa59932)))) (q (q (ReplayFast.packedGroup 6 0x10d4200836484a7253c076839f044e080c1ad8252813b24fc301893f04de014c4a78155091202bc1e880ff167a0c6404880f1166a0b1c0dc83f1014602744dc821d025d0e6643b8b7283e323a406f825b03e213940d1816d023f15644ae811f024a0b2a1c5c077099e13344a781550912184c1e683950aca024c1c484b906c217b4200877b16d10e264a780ed073e20421c3c54f14221f221b2cb7516d22d8c201823713b618dc05443638df2153a1b0c077129e055430983950aca024c2f6877b16d226ec201820f0bb5094e5b2825280d3068c0d88068848f091c268894b06c225341f583ed12a624540ef852109622abc0968b6709122ccc1b184d112a60d84153894686c724fc02980ab07a22cf21b0c247129e0f7c4a6426d8b6222242e18702848f2d9c268894d048e0a8c49f826f00a6122426684cf015e0f4459c810113522b740a485e302820d84253840104da259a1b0cb3303bd0a8e4a986b684db071c0b641818302253c0aa893f04de014c24484cd099e02bc1e8810115ba2d6c088826d166d06064a78155127e09bc0298489099a133c05783d102022b740878111166e06041364247928e252c12385b111121e4c3814247928e13444a982a709a2254c3608ba70d6e251c1518d1909122d740bd88cf11a233644a58bd1129a316c5b38687196a35b414f836309a2254c3608ba70d6e251c1518d1909122d740bd88cf11a233644a58bd1129a316c5b38687196a35b4477836116ce25340ef84d112a61adc2588b3311fe253c0aa848916ea34a43608ba7128e0a8c5ae8173168a350c68c817b02fa272c46788d119b2252c5e884cf099a316c3438cb51ada0f441e6839507160e64568824701f20d9443c8b650b3e2df43a48ca30bf6207c2e5436186c2328c5be80f9092a2b4455e8b650e721d242f485e5070d0d8e376848916ce2dd469484d112a61b045d386b703be251c1518b5d02e62d146a18d1902f605f446788d119b2252c5e884cf099a253462d8687196a35b430983d1079a0e2c1cc8ad101f22df4651836305262ccc12382c716ca136c39c874901260f1c1c485ee8ddb0d846518b7d092a2af45b287190e721d241e34553966a09da0e2c1c7038a25721c4c6ed0ef610421c3c3c70bdd0a8e4a384d112a60a8c153c9630f7e153a123cabd12961a1c65a823b172203e431280b1173a2ecc5e48ae510662d0c5358acb18ca198c38b87230aa231fc39a87470e9e27e441382a70eb6096c339857f14e61d94550870914ce091a1b2c2630e4e0a9c0b3815d051a10b416380770aca083c35242a7957a252c3438cb504762e4407c862501622e745d98bc915ca20cc5a18a6b1596319433187170e46154463f87350e8e1d3c4fc88270eb619cc5398aa114ce32fc6688a031382215468d822d199a32ec6548ca306ca224450742a396ce25340ef84d112a61adc52d86c11296133c2668489129e2dd40aa8553082224f40788b3701da0e7c20184310802080c40885db079a0ebc11b8361135a0a8c1ee82a710960e241c3455396ce12244a681df09a2254c35b8a5b0d822e9c4a58d1919b22f4462d8687196a35b414f877d0aa62cc414f84d112a6252c5b386b70912154c4a681df14b61b045d38d1919b22f4462d8687196a35b45a4836116ad2cc62908b7d19460d844a6829306c612244a78b7b16ce2dd426889530d6e077c4a58947099e184c1e68399166228fc13b8b3509b6024c04685ef0bda0b2c15b80030a9e13bc28c828a96af328c5be4553928e125455e88790a3e154a5a4c4b103be13444a986b714b61b045d38d1912962f442678c5b0d0e32d46b684890c260f441e6839915a22cc407c8b7d04ee328c0be829310320b1c2f7809309b51df62448b67129a077c26889530d6e296c3608ba71296346466c8bd118b61a1c65a8d6d04c61c9c55e849516fe12542448b6716ea34a44a784d112a61b045d386b703be252c4a3894d1a322f4426784cd18b61a1c65a8d6d07a20f345688d4316f62df45a28ca306c608ec5c884950c4a02c45ce8bb317922b9441987170e46154468c894b0d0e32d45988a3f104e05e45ab8a6b159631943318c7f0e6a1d1c3a789f90efa2d245504b7f86c2328c5bec23b172218940588b9d17662f245728833129e156c69487170e4615446a18b7b168a2d0c5358acb045f31943318c7f11c61cd465f87470eaa08ba3bec94b0d0e32d45338cbf19a2280c4e08d2d10aa1df468d8709045a123c66686b9197619046548d3b194634d42228365080628ac0fd44d989b20b2a5bdc173148515ee24786630af50d861ac836105262de640183aa84db12cc563826d038e06e25bbc4b313712dd60b3815d16d12dce481831296e32574515825b04012dbe05081fa96d3253c0aa842696cf13444a989430d8106064a780f101f60c6421383ab030220425b2c7270b3e1bea5adc29f01e20a445ad4b63859613745afc04b06312d6e4a3886916b529060b98a40966b05f459a4b5d88d209da5adc94706321e4c3f986e38dc6251a129c2f305ee23a2127c253049e0b2a5abcb4311b22b8a2bdc57b0d712d5608883dc96a7350c3204b51829626e25a7c07d01cd2d361ad837280cf01f40334b49969229ca3e4c5330f912d2e131872701bd273e4a585ed0b1e212c4e74b498eb619ca4b2cb9912ca2b2a5a1c66f0da2) (q (ReplayFast.packedGroup 6 0x254c2a78001166a019403486c11286252c3438077196a2e9c0ef8bd1157a125466c8d6d129a12244a784cf02aa02741ca846b04c211541c78d19143a2df4408820318b60c741ee82e1012e139411581b108360c62096c59f09a2254c36080690b5a153c0008b3503be16c405b8d6d129a01cc04982a712862e9c244820b099e096c130824d1286253c0aa8613079a0e2440884b9025a109a235c943129e0554244838f0777253c3528891046e178c30682ad084d0b8621a84dd14de1832105c94f02aa133c0be848905c22cd4315807700e61a94105820f08d622441d783bb071109360bd817d0cf6328c68c894f0ab634a45c88abd092a05cc5a28b4317322ebc31280b1173a2ed42e687170e422f4457284c319b20eac22a84cd099e0edc1d78d43143a316c2178833049a2f1456585ef929632d4343822e8497137412589048bd304ec2ed45cb82760b1a2d0c441088e259a2bdca2d08191596087811109d20504206840f089222a22a9c77909f110b6156842c89b718ec4a5446184be2b82210c25b12b910262b8874e863f118418f848c84970c6c190824a880b178c1958a2a87af0b0416343998e520e621c5c84b0b1d092e127824a870f228c3444365928e1aac3e885f28117250c0be8631166a18ac0458065044d0bc65a182f109290d8e24a85b91579049e4a7815515d22b9c4f18129024e18345bb4361896610a217bca350cc10bd64a584ef13ae0b42179c2ad059501a6171806885e316e455e42a192a61ada033c5e300ce0b2a145c407080a176a141c1d914b509a603e80a884b30b1c3158a5a80d318e4034425392a61b02123ca770b4104962f18125145507c64a78155137104b63bd85ec81170d6c5b24069848e2d9c268895300d20a8c4a682990522022c1f583f707f2077c59985db0bc6012c12c893f0c0602ac2748269058d022e12384d116ce253414889ab0532254c244825314b60a0c12384d1129601a45b3894d0522254c3e0862b14b6200c163808b11120e840f88072811713440348b67048e1f044a682910c56296c1638bd119b2022c09684d112a62d9c03482470546253414c82910f8218ac03b83b7051608d411b82a711950a2e35282630e860dca141c93f00a609bc30180ab058e0244083810d09d2178c28186c084d30244083425983be176c1db82a703dd094e0ed855283df08d40f741f19296024c3bc84f8825b349c4a9894b122a0a8c03b82ef129a0a746518b910e2e08ec4d582991a321a8c3438cb51ada0a7c2cf85ad157a13dc24a86d70a4218945d384b10e0a153c0588723167e26243bb8591173a209c5d98bc915ca130c0f883b7046e178c4658003006e1e8c3d2812d09dd07c64c88b45168629ac56588b50e7615c43a789f9111e17b40c08b91092a18940588b9d17662f2457288b512961a1c65a89910bb62d14201875b1a8634d4339876514e61c24633857a83031764568408b89a2254c4a58069122a2d9c12382a30f822534148862b14b60b1c1db82990302252c25881f116ce13444a9894b00d2091c151894d05221f04315829913562cfc52d82c705de200c14f859f0b5a13dc36b87050a9e2624045894b167e12cc210888f1296254c3bb84cf02aa01dc1db894d122a122427e809300e6027426683950f7e23dc5b183051462031c4e7408b911e0edc4a5891509fa024c04582370bc6232c00180370f461e94096887483e3223c5b3824709a201a44a982a3129a0a6414887c10c56296c16389ab167e0edc0f841818a422274456894b111e1b2450886c102aa01dc4a5891503e217b411a8093030107c6480815500ee252c48a81f10d4a094c13184fd06e6024c1ad823084a701dc0c080930da507c611b82a711950606352823104c60d6c470412d8f720a2a034c24716ce04b44a7806907be2532096c94d129e1f0449f826f00a60f4407f8091030204b4503406989a2254c35b84d112a6091c4a6829d19460a442448b6716ea1f041db8069129e05544a58687196a35b43158a5b058e200c68c81f116d226e43bd84b309721b04266838b04a622241d0885b0bd9094e5d38bd1129e133c1db8c5d02aa122466c83ab16fa019407c8495013a2b4455e88f700a609bc08480c9060907c620184350802176c0f7c2371195047e11b85da813b09a41414069848e2d9c178809d129e01a41ef894c80d313444a9894b0d6e133c26682470f820bdc17982f105ea2d9c4a7815509122dd44a682910c56296c163880305de01dc36486c104da047c26889531296091c35b894d05221f045b3862b14b60b1c17782f705e6200c03b8b4b0d9209b426784cd053e122425888ef11e22ccc1b083ab00ca0d943bd878700d21e8c37c838680d32ccc360848916ea0bdc17882f5129e055414f817303de100c2ed80a7046e178c1018b6300d2106c11341ef96d2104c3bd81450cb21e9428c8362823f0e2c1d5806504a612cc25c878711ce136c3bd841b0b1e211c421825911a21ecc467811f081207c42cf8b650f1e1d244af411f9086211c5a58b3308260514330850112be1d245b288e901be096c0f784e50346047a12cc843108e211442482f705e60a4435b8a5b10062d2c36082f105ea055412c840903e2147c1508b650c6a0a2c3a489e684b32ccc20981450cb2197c12c851f07ae13bc474825b0d4e047a26dc94f16d2) (ReplayFast.packedGroup 6 0x10aa02fc141086a103a025c04b127e0f44268895312e6014c4a68069015e0d9c035808b009613444a98097127e25cc1e8805301fe024c02f817b12a61efc3ed87d10255022e4a38465091a2ac406584dd01821b5c4a182350d4a077a02fc94d127e13444a980af129e0f7c02f89430d8101963c98b028097012c2688953129a01a403283ed07d226f436b89430116251c24683b70f820c8418d86cf0c56252c0f78077122a1a9429080cb09622ccc165808d0152212c3bc858e811713444a982a70095019602584d112a6252c48a84d100961b5c4a1823b17221c5c5d3872317a2022c62e8551128e01a42638b4506da02c45ce8bb317922b9441983b7129a11942468ab1007a0c741ab848912ee0c7c3e080651a4e0a0c26680971ada254c4a582f114d6346456581df0d921b2c6a184cf023e251c1db84ad0106262c26f837507022dc208fcca3023e17bc66c88890ef229dc2c78867157e203444e8988823f24742bf825b10b1022e268804b12a60a9a032c4d10dae250c4a684cd00d2133c03284d10096254c1534065928e1194246831d143a10c40c681de80a32ccc033404b929a253c1ef848900a209dc4a7811f02aa133c4a6809709a2254c48083df099a077c025893d07120ebc141848912961044157880303461b2c3648069073e11ec4dc843100a227f413683ab12ee2cd4045807700ca11ac1138263169901464a6894f07be047c1418489129613444a9804b08220abc4018155099e240426681df127a0e241d7847b1372108c36586c903462e9c5e88687196a35b42328125128e316c68c826d19b20eac1a9836316ad012e4a6894f07be12240258277009613444a986cb0d92077c0d1894d099a047c11d8b910e2e24045d3872317a2253c1ef894b099e0a0c2ad8d291ada1224234846508ce117c4a38c5b168a09b42a8836d19b202c45ce8bb317922b944198d1900a211944a3800112c6153a028c80302d21dec2c782f114d62b2c6a185ef1946174c40c88150cf6148417680510056153c01e812682d3253c5b4843307f60ffc2ed85e3080a2d7a092c43107f60ffc0c685db075e101409283dc809713444a986cb0d92077c0d1894d099a047c480894f07be252c0aa84cf050601a4244817d08aa28742178431031a07a41d7820313fa09b4025800112c6153a025c803058e0eac03b8065009610cc217840503060cac054860c80970f74425822f009606c40b48230845f163c3bd83188347253426684d112a6047c480894f07be055426784890c260f340ef8389097212cc0c68b690ef60c2c15685ed012602744ae88a90926072c2f184e5034609da0c6c42f086610d44088a2b04e2096c42c84d8823f13444a989011285025e2688953129a02dc04b83ed07be253c36b8943023e24fc02983d104de252c07e89150ef2024c04885210bda166436786c90d96204c17682c90fa226220bdc553129505860a18980825b05040fd411f812e0fb4268894d07be253c36b894304762e9c5c8859f157a125431280b1173a2ecc5e487170e462f4457284c30b6233642d68d27016e35b44a9894b122a346429081df0e161c142a784b10b221ddc42488451026206437c8ca3023e350c09687c10d9e01dc2308b45168629ac56588b50bde31744ee87a3114618d2096c7bf128d047e69a8d3707ea047c21b4097816e25340348097025a058424484d1012e24fc4a980b700a604b44a5805f122a0f4413780fd01261de427c859908d22534232817b18b62e4438b8ad301f218940588b9d0e42119c5a28b4317322ed42e6872f08c6117c4318cd91a321a1c0358cb502020a0c6b6806913522f4448e8ae51066092c6938d430d821b2c5d38a6b159608bc65188190cf60ae42904161943a24fc02983d1020206340b084e90282110c224840d0956133c4b3418d87a2014c2448319031a05ac2748449099a133c4b342b985da13da126c4b11665092e26782ad12ce129c2b2417b928e254c1b287bf0a32153a02fc93f07a2014c137806b02022534244894f099e055402f82af158e05ec35d405f929e2da418c805f0c1905ee22f8463129e24fc4d489670c1a0d82096c4d112861b5a093c2b90d69025e2688953129a01a42d685a903be1b042a78943012e13dc15382830002254c4a38465076e1f0424682c71296164418d84cd099e01dc48a884b03de1a9429080cb096205ec12540978b5a13444a9854f00022f443608ba712861c1438581df012e167c55e85b1016e35b44a68069025a252c3438cb504762e4424a862501622e745d98bc915ca1e1c62d8833091229045a28b4314d62b2c63286630e2e1c842618c7f0e6a1d1c3a7827708be253c26784cd024e350c0aa855b1a520a0c66c8d1916fa27e46518765076612b43848b33091e1ae43208d3b1a5a27045018cd1197e299c5508a730ce61d6c568805307a22984137867b06a606e4022802b10761a4c0c98954825b250c4a78155050612244a38465076e1f0424682c7099a01dc096825b0775082e04286ee812f16a42d684d112a625340348097128e11941db848d06ae0c6c0ef86c10a9e250c00085e3166a252c03b86a504b60984065812d09ee24542c88521109612c4314817b811a02a2096c943063a253c267815511ee12cc1c440978b3e16c42d680b709a2254c09682a702f605f426f8ca309a2))) (q (q (ReplayFast.packedGroup 6 0x150e3bc85428acf12542b3495580a60f4407f468992a211b413b41c383861a2249ecb6115c522b64b789448f3f12b459942dd928e0b744e34163929216341cf879e812b0254274816306d103860708685115924ee31c864714862502493c7930b25236e374892f11b5248e1358b008edb1db44a34921910a1dcc2f6491197662f22399c55515a912f625e8732921731c42488af0870f18e41c3465d972208ec32e4859927e085c29682670fbd1f9e42c89528487090c3f3437b998e0dec664470d92a61b2233ac67504761c32403c807127d140e11a85028eeb25040a18a8e8eaf22743ba875690371c7c04181fc894b34644e0443f929212941c0836885130a341444135826a206a046c56b011910ee4e2843b087e259a19ac7f3066a251a24ec93f0e8616c424e4901896212ba21cca77110a1f7213fc2c9098a1ee2133c27f0872099c16848fd87be1aea18fcd2d0ece0c7a285c4650a1523ee4a6829107e123e64a78475085e10aa47bc79d08d51df63be89408a8b05140a1854491eb087c109821b096212b44df48db853e2c42462c52b0d1e13aa45fc88f0ef220bc2f684f50afa13142a146f7919a1bda459c539009e25fa3a5c0a314fd10f649f8537111e1d2c2c0843c87a70f4c4b348ad83aa1af4182489b960e259a44bc2c90ee6297243dc9f5129521d62de80030c81216e4458793149105c6175817083770b1c3678a96827f06ec09f81a090ab0a6c11e8368907f223c2ab479f8dd21c6404280de8a53024c2c0822a8a23144429480ea8c77131441f460f929618ec2f642258f3e221442a822510cd08a605788e8844b08a429a8225129908a63228944844b08944a388550f3e254416b83c50ef2221423288df0645089e11482268647251c3ee87e901d60c8c30748598f0e27c242ac5b5128921361168837906e333a112c9450b6a213428785b511ea1e7c3bc88850f56089446f87e8909b07b40f587d286ab077c35b8354906b152424182768af3252c2bc88491232242c4ff482b8a6e237c27f481f84c61bea004c8db0011132e44583dc8013225c0044447928e0b5c0bd42398472111c265435584be0d5240bc043058d155624a85548eb71d6c47d8940902b253451f89ab00bd12e625c894f1246252a408c93b053e0bfa3acc9490426086c27786e88deb08ec37a89428d530b2429887f4892f184c18a853c88b7024c24b894a87c3116c5b580b106da2d1c5a289a116d90c7601e83e084cb1aa4132408b863a022a25fc3d10c261d6429e4363897e0d8a12ccb3504b1131e25f84c6901b085458a47f783f22d023e8cb1f127d1846442861087eb0fd44a84411882225423e4c6b71289017e02f894c813b02744a1434d869a24fa3ddcb6512891ee63228b1c8f67169c58747a585ae2be23d1caff129117ae46e85ea8bdf17bc4a246fd91fa254a0c1c35b03050e66468839885070fac14142e585ca1eea173c1db0df90b0617382c08c83190466347a19686256a3c3ca0b12a51e1600c801503191e0e00f801b03191df601d87a08c4f104c313819c8edb11941ab474989ae33346678687194a1dfa387c8a309d5080e10189488e071b044a946ed85760b42369c94b1242226a35ac92509ad1a8617e85bc8aab1a842aa43d991460f62355c4e70dd5181e30389448d4f22440284667928a1ada331cd391ada199a215c94f0856266c21345e585c6179232fc7f10a991846309888f0c2226ca32cc143095a285c54546419992279440b46318eda14f43ef87f7060d18a60b989408c4f0164459460f807a0c02147c949053a1ec2101c28f06d504761018aed023a18322fdc94d07be20442a045f382161e120afca1502be109a2f7c37313dd17961d98a608ba7077c36086b70c32250a2e6c803124e0b1a2cbc835128515b64a58885122a1de44174569928e1194538456584de2514488455d8c8e25122aacb5912822d1436885688aa711d423e89668a87237c42645218d0e3292034c94f00d20b2a28cc94d05960a6428344f9928a1ada26cc037021a0382263c3631595125e442855488f7253c165860d16a111be4db834e88d722142a1433b999e08b214bc29706110cce313894a84af08d411b825706660cec1654039928e11b400a80170071118e1928a2a88bb14e43ee444989ee1c0416443d78db20f5a21bc94d08ce292c4a64411891229021ffc5a7016e23e21fdc7370e8a0f1a1fac48111cd04f612f85e300ce04f42ed43f1929a050c30743dd8f261c0a0d2cb990d862ed40d243bb9282119c0a187b502e60ae21dcc29d06e90e7e43d83b8871318341b2c2cb0bc62a1a1b1c4950c4a2d845718b9b0ada269c045436187e20fbc401432b894e12ba18fcd3b0c822312140c27d050224ba18ec56f0f050c2e5d3846e85ef223c2bb884085c324fc048870e857311744a042a7819203340cb427180ee058212cc2c70f1a2912125c04d058d08c649f8ad3117219b2117c94d07be183425741e98d9e09620e8cc5b117906c64a086390aba0bda0d1c32d092506360e886d11281060e04985e501f905ee4a383b112d505a64158940824f250412f88be824b25f44a3411f92961de454c40a98da6254a04bcabd127e2b4c45c8330811b34a4511894e811712543128b6115c6159c2cb8ac5172215bc24b8a930e19012e17184d100962aba034c60d055a) (ReplayFast.packedGroup 6 0x253435b81df01c22aac4a1855d0a4624fc012802300421bec3a2873707ba03844a9855d0df60d6c4a6894515561adc291894303be24fc012802307a2252c03580fd0b9a020c25689050082116c1e245cd80ca25221eec5cd0c260e341ee886712920e5c3b18871095a039448289b109d117360c1894b124222143b988ed121e155c4378546878b253c23f873a81c325140bb894102fa009401080270022003c176800d0aba098c394871f0e4e1c7437f87051602252c4a6894912a61b044a1854f0d921b2c0ef879d110a1dcc0328867128e0f1423285cd03aa0c1407082ff010a0bf4599829f09621aa40b1875911e613bc41886810fae155a580c08307662d2a046ccd3199a0f5426b808c95ff042c5a74af98d0e32dc65d451b8202146a17ac8c505e92bde00e801b002a098c38f8066937731944dd4af184be050c23381bf82e606fa543ca8712911b9631c86e490d71e7443585a71619141e28384ba8da7252c44786d295db21c44764ae798ce19aa54ac467152924964a286b6906f249441b4a219296084c51084e0814b02945b74a6d91be29b2554c9431552165a4dac94108ce01623e3c94102e611b43e346498c9226d2561cb2715861d1a570c49513022d1a54bc3b7152d2b7614e82d9138d2b563688b0b15b10d46663864106a2241611a8904959720ac1384ac7928e097c01d847301c129765ac8a5c958b2bbc4718ac3951231e255fc93f07a226a2552c5e30b2e024c3074a23897220aa249c477092518b64a3831b144502ee49f80bb13f509364a783df0e760b2c3cb84b503be1adc12642578c5a095c4a34aa186b60dca4d3c4a71585268e4a683df14391f664a684670286287420583ed07be12c43c3894e82df0fb44d34117923a045c2bf416b82de05aa24ac49515c61f644d1856695331a4c1c44a97806e0c12549ca73031a2b62547cafd149e2554545c23b14d52a1e1d987b094372b8c46c80f892e32b6446c8672918312b450d469f87de0abc4604695929e11fc21542f181f20bc45694463908e1a5434f44058c8a25c2196c405065a178a202c46308091afe35f88a294ff225c361416b807e05ac5aa4a719296223c2f64a6f8ace2b62535cba515b11fa646f87790fd1160e4ae8a2b0b0526ae20989ab081d299e4a18ba704762ebc5974a5994b2252207cc0f915c61f644d18b0a94bb28c45b087d913022d1c58549d992822d1436889d894b719bc56d86d1168d25fe38b897e93a31d6c44b87210d8627420bcca3102f1238e64988e2916b324c533474799261d1a389c71315491cd645a8734949722d463f483390661cd24ddc83318fd12a65e384a892ab2f1c56543e187c22e7245fc3e1173d002e1f0800a816302c45ce489781622e7a3adc0b1001519c63ad86708ce71d6c339466f8eb62e6a24ac4950cdd189624a862481f303e43374675917e252a26ec2cf09b90d8e1b1867490b3085442c485590aa2522354ca77112d18ee108863a8c472844354408b86c6022a20dc89f0c45056e4dd895081e3056c078841b082923f647e89509037255449f45038a06250a406c263103508e625382388def1bdc4a743db87b6253a38dc213101902e605c871a8fef07b43fb497d890625f240fc0b7103d125e24184968f731e543dc4a478f2621a42c948ed8f2623b2101c341040529061418a2e942b251435b497f8e4225fa4e8cae506bd25fe4bf835e8d5f1abc5a3836d016228544e88bd10aa1285650a8bd10aa127463578b4706da02c40058721173a27445c846af8d5e02c431280f9092a2b4c5208abc948b250c5d3823b0e4529064a2859f0e4e1d0c31c83728d5f002c3578b9d0e422f442a84a378d66050c0d04a3181f21892517c94909be0a3a357cbd10aa228544a28b910d5d28b64a18ba704762442511c299091928565d38943001608ec391473b929e0f7c39d46ab92961de4355482b8962128437e4629809618a22b7c6430e8620aa185c56f061507460e889468e370d1438d486d90da25024fac93f07a227d2311c62307b5282e51086ee903b059c209469d87f611ba121c243103911be46f8681077e0b421b3c3670c2611ba185c69d0615281e4a3829d138d27d649f805305c127c64ef85a914221f4c41549ef814a176a4f3c9d70c4d24963c0892493bb237c58941bb8f9e06ea4edc7bf0591275e0b3840c808324fc16584e9008204024e7c0750595272e26882a0938b0e141b449bf8b62132a4dec635028a11a4206407f815613a403f8a009377119c0b986ba840f05042f18206906f32943c08836937324fc2988743100d090e12187dc8bf317e456f48fd890223f2388cadf154a2a24388428f92920f0c1474203948e080a4dbc02d058d1e8603b84608b3b2bdc3d0407b929201ec2ce461984be18624d6c4f712a50b6e16d82e3123d141e574811315cd13764a6829d08ca0f7c2bd850709ba29d218fc9c1063d0c9e1938462934f10444a646e7821a00d4074464b8c961b9c14f89349343095c3524991821628ba4c5c947007611b41db82d70d0926264a2854e93032d64368893c92ff069457242f790920bda4bec539062e14f229dc94f0a7611224b9c47508fa25722aac5550ce512661f684b909321bf24b7c77714b91a86350864092d31de446f8a368e77253c156843308551cd639a873b151231f24adc969127d)) (q (ReplayFast.packedGroup 6 0x14b432f46d38da6252a533caa51285068e0e581a286cb007c34983648d5b2534232824c885b183421682ca8ce32e445a2849517322504338849f149e246c5c88a8f149e112e37a86ac84271d64109411b8eb22a4208ccd351a6e111448e844b0232046a18dc4df07710c1e5338950859f251c23282cf05320c6c183407180e20b2a533c47f1485017602e819480f70ec403d4a218d822e9a4dec9bd10d9276e14f87d88067024c019490d91fe243208dc11b12b922365ac89da89532cbc54584a88bd722342f549c98c7227224edc941168a1b44537496d89de25b22fcc5f9195113fe46f84ff13b5198e69d86628dab347451046098c12299c36a88c30ce121ae638886b09751f5e3eb86a094cf01ac304407b92920d1403d4609974a2ebc4a18a4f0c122a3a52bc62515c1198e4e0866294ab2b744a34321864229d2522c2af084d25b6049887a874723a41d1896c873b0e7416848d991b212521bbc37706fa25723ebc7d70efd264e3bf83d4867732944a489e90676331c66489e50efe0dfc54981d0881f24fc0578abe8083264c020840e8da71de436948d991b224f20bcc0f911b205e2439c951139515ce44788730ae50d661ac835d086e137a519c76b1382156c6934a1b9a36286a485cc710e822c9441948a18ee622823b3c94718b6242a1eacccd07a9132626487669443132469749c193821d9a50dc9c11a5d27b66608cd28ea732fc3a9475b997e334a391c75b0e451c5e38b87228e431d6c390400b80161c82384cd6d0e11128e6b684a28d7335b435c407f802201fa22eca2908b925be4b782c893a3086c51047d987c61f62103c017040d118e4218462823f047c4a5471f8e3e2542196ca9512990c7e18f893e864f0c9c19649c994aa25124d5ca97128d268636589448c7707e431d44d78682135a113c227128524864d5894c8d3f1a7c4a746718cde19c220dc41b129d243e490894a8197032c3aa466f892a19ba214c90f08511176506834f0c26117208fc88f023d122e023836680d3253c245806882f305e4571406d86b601b24cdc5710ea125963dc8b2892b7223c29e490f89722cec215429786360a5a485cc65121632a2109c2130d410b764a3829d05b923ce14f840e91c7002c52248b78426113244acc5b128e31c42488b0890df024c24e4339957a08c211fc33913c208fa41ec27f15791c7e23288fc870f187c1c346ad912a1ab438f42d385a620f23aacc7116321d5241ec03b08e60a445584817907a205a2fccc6718f217e2435cb2513d920de62e8ab48faf084c55a4215803e00743244213842608543784789843e08843784759802a005c324475595de2c94252473b92a212041ef815a8e3f28cc0c647138d0a1ed2380c649156919ae3358bae8dab2bf403546c38e2232a2354cb61143519de35b8952811b2e9c04689428cd719bc46c8ada859b251c1668321152d196e56d8a668c37221453b89d28b9b24fc36a89f5058d148e6528aee8a0f2b7c45a44db8b4e2bb2034cb3700d1135e16987bc81972c640654383998e0e0c66444a598ca1292046cadb0119135656d8afc894b292c5624451894a34b21fac95114120fd2036c73f00d90f9605a8042869f24fc047810b069d0f764a185e309b50f2e4388926833f067c057893e833f25040148057033e06544cf895080af015402e8100805300a402b8100824f250416387cf024d0ee625683b8863f1d0c4ad40d781a6035c352424d929a18344d1422d8d1e19da0bdc943174e08ec32d40f5966613a2077cb0b01c31d0c56940cb95de234c47140c38476259204dc4d1004502365d7806b8476293a020c14510d9009e5c88a8e804b20dc116402392a62514176854f0042009c020806b004621ac4a5402385da254c4a2854f0aba009c0108023004a05dc4a08b4502fa2d640708bd106da260444b8aab0d862b944e886b70a462b4c58586d115b62e445478735128608ec5d38ad914e6319c5258ac3008231743358711116a25344a384650d921b2c0ef893f1ada2af445b81250a0e04340858ca3195633043aa80c3021a251c232894305da0e3407a80ef13920bfc04d8597053e266c04640c382f62274380845b053e03f417f848d019609cc06183cb134105ee4a6891d1a3234a46a1831e811b11244a7406b929a05ec4a4404182ee254c4a280e115561574291894305da153c49f80250046008403585a7116e2144085808d07a2010412683dd113a1e64559894a87bb0ecc4a4424d928a254c2ae80e10a4624fc555894303be0bb42a786b7129a01ac2d38021004600943cc88b7113a0f74559894a8083253435b82ed0a9e1b2436581df1282253c1e2847f1296010412682fd02821e7c47882b5153225243c48a5710da212422883e509aa186a1eec9490f3e13a414d8913129608f448a8332811b01ac431894d128a254c0be855d01c2148c49f806b0b4e042c428891d1ada05dc4a082ed1a862af45698bd11556250c35b823b17222e9c3688c71168a22e45ac849113da2c2c1b6898115b62a3c56c8a7318ce0f043898cab112e1b0c5728a4b116a33044e8873515861d5468c854f03be02343df894f1a520f7c18f8ca3095a1e7c22a8a52811b25246528083095a0ecc3cf878109d2252c65a88550c821dfc355808c863f1e0441b8cd309ae130418f406b85da254c4a2854f0f32) (ReplayFast.packedGroup 6 0x17fc2f0416782ce13444a9422f84be05cc4a3898b08da0edc01d8a2509b21ed453182ca82cf059c4a186c082cf059c0ef41bf8d3e18aa0b3c4d112a606fc48a894d02ce20ac3658ace837f08bc12f894f129a026c0a184670f6a06fc1c4422f838229a44a641678382097c4a6809b0286119c0df805081372534233894504be133400c801d1316026c4a783df0bee19a4219824d045e252414f815d051a12c42538869137e23ac2158803127e154c0b3839105ce252c16384db13ed059e4a2898b013625344a784670cd2252400c801d049a0a7c1ef89bf127e1334219815d085617dc146880310d20cac26d894a8137059c3f3809b05d625341f483eb100617f44a2898b129625341f38953116624fc1aa8a471291059e4c5894502ce254c4a689d70d9212b44a487bf0a96252a4ebc94d08ce050c4eb84ae8fcf25341f683e70d9e254c0ed894b122a1f9c565492b929613bc50582d0922f24fc56988b902f1202e4058623007a05a2421c6a503bd1a160a184cd0b0514664a383b7058e245c018868486df119428c408786de2244043892a9017202c31144fb9296210c44184fa95770b4c163444b89aa112a490c94d01420504490416b807e0f3c0b54a9589d2012428d4a5f92a61b2a408c1a5102127be256894c923324644a5490781f22d643688b048deb12c44838636861b007c00d830d16590a9637a82a48dc725241498a868b570b242d58aba88972e44597844b0951051e4a381470dc50f065c88a31016229740d28b5912822d143688b0b0781010e175817d0085267e338806b0f06209a35ec4950d622e440e041d59656075435e490180962d623bec1c1172101764a0825f006a017447446478c72191a1b8c03d1282097c4cf83708c8f191c4cc46db928211b401d8194865b295c1968a5c88fb01f408580e282d3250423381688657253c23e894d07be13b4575832b0aa513b64a7894d07be2bac499890111d506664a0825f128e00ec236877d0db613b40cc4873815e0ecc0714601927e22e452f8ad3061607021f1c56716160cb655e87bb15a5028605089ee82cf0f8c0b3832c8397072c58341c190e625120d6c1ad03821802362c6310d891f564a0825f00761f524e6ca5b139a2a52589c7cf032d2c3e2688950961b2b5c55b4afd81962a245774ab78a0e2adc38848d38e9e234c4f146b396b21aca4cfc99f03292b564a289530d6d26be3848ad48a4314844a546e98dd21c644d74ad595fa123a305c9510c1613444a947cd8c8a1f324aec5f705ce049a411c0b70b4e24ca305c9450d6d14ae3618ab71521126e49f852b0936201c3058b2a8af3050c0ca454b90d216cc476422d929615e437286391142223c411854b04590bd631c874305e9090e3bc891511be090a300c17f12b903a609080e8873b028c0ca42f38c020e72076c94f01da1a540a682f29047160448c88228d6725045a28ad489db13b43594b05961601aa4f3c94d08ce050c4f384ae9187295c5ac866d11852b2646f8b04951f25cc21548c3951e230c5644b09927e222c5904325864a2d5233ac8df0d3619d257cc94b0ef2256c299857293db2a8c57c89ec959f089427b450b8a162542124c249049d0cee4a38491194a2b3c19d454d8a3a1532583c1c705952c0e15783d6826b1b3c3e78134936f26dc12c4b0198e22c6455f425184a229ca571c8010ed61c24571848e847f2a4411f85f895fb296c35c4ae38d722b8654a8d1910c125864b08a5a95bf280c56eca7914b5002e535800a95b70f840054ac5917e002a535c8d9117d255635488be86cb050400d80170c1a0d92035c4d500d629ac4aa4251842a1d641284ac3996a2b0a54bc8210e9a1a1c54b4ac392361d3465d87488e472e9c4a1823b0e451bb641786ec92d322144b44abf98e2278c3a78b2511312ace6388ad715651b0e57386c28cdf19bc42b87468bf331c42fc41c3838619f24e6c55b1a4e218234dc657139a0efa231c4ef0d36118a559c507164a1c42552c91b164a24ba54cca91164a1b0a54bcca5152119ae0bc866a8c1325c453943c189aa12a2185cb910c1219c2045c08b0616319c1e04365802e006c1b2407f8036003c03f48d98c4a236452b46a994ba28c43544a959a7a2d4a251cd3b0945296e69d8b529497319c52547099a861c223a9cb270ea51d1e3a387528ae315c43a9474f964e1d3a4f1c7470e9d1d4659387508cdf1d1c3a842558cde095245acadb04a91c4638888b4925f1c44655491b95be32aa479c4b111e51c5638a886a8c13246c30442cf8a9e254a0f7c2cf03dd009e48d80268dd324bc37445738ae6252a4e8c9d11291081e00f820691970b3c465490d921a254a4b8c9710aa90b4e1698946923705e452d48878986242a408cae512fe242a344c7cf0d111cce5c889e312361cca374c8110dd11afe0aa82268d1b1a3434886be82f305e452b47d78e7625022bfccb50fad046629c8366822b2d6425d4103927e15fc08a826b0232040a013c027110e19c2549c47f1275093e10a824e951f19bc5d7484d89ea150a290c9e90a422132545c7cb0592131428b484d8f0221323a6c74d13d91f5e58d87d7162d29d60258b468897246c22549f38c261aaa280c501078d1be640986f8849f1d6412789f29143252c44788a080f7252414e807a94df25341ef842487630ec426f83aa8cbf))))) (q (q (q (ReplayFast.packedGroup 6 0x8f437540eb929a007448e894b003e190410a803912821b4449f8945048a346445c8ad30b4e2af45e88671168a0db407c889704aa2b9411d8b911652254c3608ba712e229cc52585b50e42130c39a827b04f2253c69483c507be18346388ab315ae1d440ae842b09022d6443582b3154a12b4551894919461304075878114f2198c65a8238856709ec4a285b5129609e40ae894d129e0f7c4a986c910be0594042808312f624dc02c8946847303a4430415d927e22e45698039128a169c55e8bd1048a19c45a2836d01f2225c12a8ae504762e4459489530d822e9c4b88a73149625341e28ab3129e34a400e891d1296057465a86ad03a905964a5893f128a16d44a9854f129a0f143b9801d129e183426783df1a52247401c89410da209142668d190d8222e456985a7157a2f443388b9103be219443180b711f210ac24087ed16b214e415984b304720df40b2894919461ab41f38946856724fc5b88967079e040213cc95309ee1e1a133c54f12a50916587867683ab25043688c5b168a0db455e8495112e1c842d88ad3127e22e412a872f17a22b944198c710b122ca404688990e8e07540bd877c83ab316c4a388bd125e32ec3ad87490ad61d94384848f0d72114452d41cf83b217a20ccc5a71289060e219811d0745059e086898e8263251c0e88491158503ae3c086b481d325246518687132501662d8893f0b4e02dc1db87b300b1037e37c86ea80b3253426c881506dd00e64a28059127e16c43a184d112a603a406f89470c162c444c583b7053e00e412f81df0d82250c09e84b101d60bf42e98621076a25244a584ef0752126a075c0df128e03a426889530d82250c0ef83b70072182c4c582cb14d2253206fc4d112a6016449f80df129a1b2413c8355129209b44a540e989a2016449f87430b62037c0498a8d01d61c0c4a1813107520e4c1d080e9137e2b244a4894f0f5e0cac50440e981d611641d083930752016449f81670a6e1d0c2d88a8d01be024c0748639115a19442758939129904c626880eb0262237c4a7825f06c20bf4381894300b224fc3a185b1151a037c04983a507260e8422c84530f5e2824017832b1292291c4a3898b01d20c040ea86390f7504c602c893f02ce14dc3a185b1151a037c04982850aba18e41d48393074203a44df83cb0f26249c4a487e10f4e059c02c893f0e8616c4584888b0f9a13444a980eb0e06250c06f80930f5e1784504813081d3251c0ef803b00e6097c0cc807d01d104c64a581310a7503ae02c893f01be03ac2be894a81d7059c02c893f0e8616c4584888b01d61f342688953030603ac02c893f02ce14dc3a182850c861f4c53b846b1295060e0c1879d1311060e49f853711161f843ee82bd04cd04c62be894a81d7016449f80df01d615f44a540eb84be016449f85b109a2254c36483a90e862a3453b85930b8a03ac1d2848311be253c49d894c81d71bec07586b70002188c16282b30f16194c1228731097a0c72075c8df129e13444a986c1128617dc1d2848307420ea406f809303be01cc1c98059127e1d0c2d88a8d058e1a241958947137e252204dc9b90591016602c84d112a501664a683a1093a02bc06f846707260e6c2a980eb039e272c12f814305ce23044a5891501360a54236808500b20b2c17e81df00a212c441588db04f21b241f6889d09de13dc09887d30b660bb42898aba80b3097c057803500b2068402a818288db097c37385e310850a5611b807d1085016612f8035021a01644e48228839f252c35b849d074a02bc233839301d6253c0e7844310d2154c26684cf09b60a5404d84e88887097c4a3803b132228da0e7c01f0286154c00b801b0712073c11a825f07be1334267846709a2127405785d70baa0a7c25884a712ce110c4a38b2b08d9110e4c38842852b253c42e89db09d903ae24e83a10aa6272c17387cf05a621a40a1825f08b21574266839b099e0e4c23380af01be024c04d84430b6a1e6c43385e703c6077c14a81050a7203ac28b882c8887154c1d082e70f9e00042a74295821a044427480511502160c258808508860a5450e455392861b022a5c22509c1078e0f381e3124513863df82ce893b1b0450f894304be2524041865912990ffe585866d168e16e455e40df81be127219bc1df0d82289a09bc947076e2b1a06fc4d112a6037c4a186c081bf154c4a3839b07420e4c268894b015e097c09b80df09a2252c1c983a10736154c4a3813712a61b240418949066e23bc487854a866f254c041894910d2026c04286cb0d9202bc49b85b50c8a144c236833709c1037e06f83ff15d90cde19b88e8826f254c35b825f0d961b240ef8035026e02140418949129a026c4348051096224dc2da8064826f254c35b82e7015e077c36486cb026e00d412f85d301360b2a09bc25f0b86042c532807d132211f409b8823007a00bc43882c710ce00044448a9d0fe9154e01d83a1099e0e4c2688953129602bc12f82e7129a026c14781df0d6e11b459586cd021e13a434281cf088623943e782910fb111b64a986cb0d92169c30d43e7996a252c34383e1174e250c11d891111c62b94261890b08121d5441084c10eca26fc118817b0bf232ec58d8a790946123c52d86b88723050c460417782ee02d42fe420d841a24b20b3c1671295010e05a8042865702d4017825f0106) (q (ReplayFast.packedGroup 6 0x7544a944e189c2254a2bec91912a508b611689528ae72b3c4a9454f8a9e254a2b4caf912a5159653389528ac722844a945538ae6254a28dc51b12a50f761ee89528a7724944a945179342254a1aac35512a5144e355895289ff1fdc4a944fb8d8e254a24cc49912a513de3ab895289db183c4a940098012254a273c56512a5138e303895289b3174c4a9445b88b6254a26ac6c912a51126224895287330e644a944bd8f7e254a25ac6f312a512ae5558952895327fc4a944a3933a254a250c8e112a504ae0958952893b17244a9449b8b22254a242c56312a511f644e895288e323fc4a9446b9206254a22bc6cb12a510e644f895287c71b244a943db86da02c451681a50da616721c0c625145a02c40e08b90859b254c3654205840a2d140ef81cc840b182c5c88945095a25244a882c300962d641f086d1099e33646518c5d0d5e09ec17880ef034a1354254883313761294102860b095a328c4a2894912a20b0c02586d1172212844a9827b18ba2d641f082f1034a03bc26a84a9094a26ec357883319b22f442ad86c102f62b9c361866f13da27e450189c10e12123c35c8a5b0656286a102cd2712a20b0c4a2860b095a252436882cd194612844a984a7132e12ac5e88b91128e119462e81df0d8205ec57386c30cde27b44fc8a0314f228cc384848f0d72296c69a891d088a1004102825b13f90cae1c0894a81df251407783e2839b0b344a8894705ae1194316860b099a0edc12f82d30ff200ec534813d15020c1446584a707ee01dc34487cf090a073447242c3859a251c16b84650c5a0edc305894104be1fe43ea807703b62a020c0c9470e86254436089430d6e077c4a689150a6e1de417b832b122a1de417b888f0a6e237c4a3895105ae1d0c36089430d6e08ec5d38b9103be253410d8bd10b7206044a383b70ad21e7c19f82f500961f7a0c0cabd0c4a0604305894714ae0f6c4ec418194fe1ac45978a4f087229cc0c0804b05e906062dc8abd0a6e1d0c46f821b0c7224543bc82f7111e251c0ea86c1174e250c35b8b9103be25343ef864f02ba1aac17a8a7105861ff442383db0d2e28d45a2867303021bea21ccca318ba26ec48a877905ee14dc3a188df04361bc41c986af10661b243658d19129a1a1c57385070cde1b0c4f684c1087224543bc82f70a6e1d0c46f821b12a2012c17a443998e210e455a8cd908a10cae4a087b704be050c534832b14f61b6a229c7cf11c911463c0893113da2c6c5718a1b1a4e28cc2ad89ae8747254402587430c721b0c62e85370745107e4a5857709f5101631c87430a9e14c427586910c0e1c7439484050d3623141c9894b02ba245434c84ef1106163c4af88ab1219106e40c89f30cf50f9e4a583c70d550f6e16b83b708ca097c0b9803b027e29a451b43cb941a2bdc55043878d9e275a10dc21b04420e1a1dac76f11be184c29e8537127e139c27143a5928e258c3df854e8747258c27f439b8032005c49f80af15290e4e2688950870332d43438acc80ff007403f85cb0c6d0df623e882886df13a4165802d01c90d860bc8abd083609fa18ec56f06390cd64a08175056d0cae2ae86390ee90c764a1858513b90b9e0ab83da858b252c3bc858e810f027c04342bd927e1d0c54642b79282097c4f342b5929a031c0608111056728ac352427b85e22d645e88945120e01ac569874307c509165a280f917222d6458584d514721acc510423d928a1b020eac91511ba1a620dec947076e232a0c9cb5916161b445c8817b066228f43728696829f284423882c880e701dc0a7886f00e505965d3860882bb22c44a540eb8036005c4a682910d5900a601484d112a500a601489430d822512014c0290b622512014c4d1005101664a38299066a1232014c9450b4e02dc02c8851005224fc45c8ad3007225142d38abd17a209143388b4506da03e444b825515ca08ec5c88b2912a61b045d3897114e6292c02c840f156625344a585b5016e0e4c0b3894709c2253c6948cb50ab60752014c949076623a41cd802880b334644a6893f11722b4c01c89450b4e2af45e882450ce22d141b680f9112e0954572823b17222ca44a986c1174e25c45398a4b0b6a153c39084c30e6a252c4328059076e0ecc4a38c5b1292328c3af8ae70e221b0c34387f713362a8c4a78d290982156c3b28cb519762c6c53c84a3091e296c35c4059929a24fc4a285b512a6153c360824512961c2c38285a704f6077c432885f10c602dc01c894100b203ac4a7815d02ca2ccc51384b1097212d44e882b5056e17c420f85ec82cb24fc4a680590072250405b886310ca077c13d89450b6a169c382870b129609144a9854f01d6253c0ae8949099e178c266885f059613a417d883b08fa23a4425825b007a05944a487690eba115c478858c82cb228c31a8661032611a41a486f50b1a0a7c3af89a3128e10bc16b81bd0919057626783df128a09142f184cd0b6a254c2a780010b4e077c05b879f010612b405c82cb09d2038c0e782c70f1a20ec1bc838104b6008c454897304ed03ae2f189150fee13dc3bb882b1666176c27488e903261a3c34586ec80b325344a285b512a6153c4a5886510c603ac47888ef00b21fdc3bb829f01be08e202cc95301d623c4258894d128a16d42a7894b129e05741ef81650ee6020c4bd894900b218ec4a342399226) (ReplayFast.packedGroup 6 0x63e2ab86130796146c26782cb0c2a0ad20a4c543127e02bc46f89510fd220e430983cb037903d602c8543127e25444a682a3128e188c23283b705ae237c68c80f50a6a0b3a07ac7e9107222143168621031e081416782ed1126145401e8a13045218ac07a405992a2251c16b8149129a25444a3846500b20edc2f584f3054607e40f6847d09fe09e436b81df1056243414f846b128612341ab82ff1622178c3ff87fb007a0d240d84149829214d4133414992a225344a3862308ca0edc16b877911be05243e28323059d05264a68951128e119416b80590546188c3bc88df123e1f7449f862104ba063c32b8951099e184c3038cd9196a069c11e8b91123e2b4c51880b1145a2e9c4a1823b0e2e2f445728887127e02bc45c894d099a0edc27982d70ef21a1c68c863911be31c4141860304de139c33d845d194610244fc8149138612f4133414998ba095c1178951123e24fc4a1894d08ca237c33c883900b20b2c0a4809d130a077a117c6fb0e4e2af41178671168a032c44c8673104208fc304425d92a2251c267891f127e253416b82a3015e251c23283b7099a077c1f184570fea00f412e812506022ac4277833d067e0a7c59984b1094e259c374463183de073a0c7c0af128e0edc4a0818f00ee11b2311c6470c722812310c9430479183e25e877914da099a189c2cd07c61bfc3fa87ad06251826501832b0bfd181e44280df059917fe68c894d143628cc4e6839289cf24fc086804709ce0d9a2fec99b10ae1d4a13dc6d104f517b633b850d14d2250a154c687055117a6252899a85e7179c54482f28bcf252c65a85228a57050c12f8a1702c1122e03e852a87cb24fc3a185370ade223c4b1814e85b30b641f24321803224fc13780af09d2122a0aec083053a0c8454040a1918a1a6c0ae4079814201e22f0c2150eb204f22ebc57110ae266a152cb59012e0a9453945d592821cec4a645d3928205cc15b45d195e2253208cc35b023115365d38bd11722293c06186bd01f22af42dc8ad28a5f14dc3a184ea834f254426881a688c713bc231852f0fe215321e4ca03079117264a482d109de1d840b143c987920dba290ccbb0a41053e0a7893e8b8b141c14245238e9e1d4c34385228b87346455985c50ea6170a2e2cc7115662b5c14242338eca08ca2e1c9f914060dbe68c894d129e34a42ad836e8b6b329465a857081df25045a2863901dd030e4a18ba701851636358858c8b5725241a086e280db283c165826300da0dca2c8c97f09221d022c6cbd1149d15de0ef8a688a7b1bec0ef82630d4d021e31580868a5b1f04517452b846e07ea294c94f099a0f7c54740dd904a171406e451d968e0db2119c9610725001e119800683c727e40f1436f8eca0dba0f1c76503c50dbe56e839283c72b7c1c94087810e0daa0f0c0ad06dd07760f081dd03c513e65878ad489332c3c50f8952872716441c98708891f24ac4a442439296090c4a9440194ee16aa1eec68912a10eb627c8952863b13443608952863715f41ee430d928a1b244a942f391a62afa013c02706150bae333895282ef0bac0bb4285952e252a13ac66b1185099627c895284971f244a9421794a2254a0e3c97512a506ce29585f883532c3455941a7942a254a0c7c94712821f54588416d8a66237c3228743050a07b418e895109e61de40ac894d05ee05b417a82c282db1e5442641598a661de444781590a66223c3bc816d129a1edc4b1818082db251c46f853c82b31d0c32288df09d60a143ef827502b905461db80830635037e3bc84f3044a15cc16782790f3a037a0a5c947129a11943678a8503d104ce38189430ef213cc53881df0292070411a82d7129a1e7c04e8528823f223c3bc82170a5a1474132853d0cbe235417940eb929a253c1ef8481029610d4213877b03820504186801f0036005c23d81df0a1a05444a18389096e2ccc0e389a701d609bc08885970aca0244309888f075e02bc3c685050202056412540eb8a1a253c4a689430036005c0a0801f07120f7c0ef8481029610d4213877b127e223c0d48564813b2524099894d08ca07043db8bd10ef2012c0a0818f0506006c00b891d1a321a1c65184b902921c9400f82fd1722077c286845716662e9c258882b0e2e09e423e857305da3364075894d08ca024c08f81c1129a1edc02584650282024c0a4823505fa120c240848708f2253c0ef850d08ae0274599850309620d6c13781a704f224fc0b685ad0a66223c2bb840110b20b441d68630823f140c0d9827681d7123c45c826f196a047c2cc859715a621240488a310de20b1c0588a2d15ca130c485840913f203ac1b0448f823e24fa1b0cc7112921a1c6518d270eca1c24247858d14b629e450188210eaa2bbc52785890d620d8462e413383821264258894d1666077a097c1c1026604bc4ca84b109310d1e1a389450a19169e4a2850c88972e44225459d81f2125456984fb1579099613288810ba10196014806488e711cc49a44fb928a1cfc27d87cb0f75164e5a2890686172d64336830a8b23123c2c6c3930d7106060c0895287470e8c4a9458592a61b2a202c40512a5106e20d895287cf0f9c4a943b5876a254a1d2c3a512a50e6e1cd895286c30d844a9431d863a254a122c24512a50cde19b89528b071b044a9454b8a96254a0aec15d12a508f611e895283ab))) (q (q (ReplayFast.packedGroup 6 0x51c4a689510f6e012c3bc8bd103822e44279868705da0564112893f15a604fc0578a31168a139c05880f9034a2044572850d129a01f448e8cd918ba07045c88083194601dc68c89430186052c3aa85e90c1a27e465a8d270465051e4a689510f6e012c3bc8c7117a211940e08b910106328c03b807d1a3213cc248854b097a063c09f8cd9127e2b4c5a288b9015e180c51880f9016216440d28ae5028e07ac273891d0a1a250c5d380c3047607a458c8755052217f465a824d13f20d820a3c4bd04cd04fe4a6846512f601f40a1803b0ba205cc09f82cb0532066c3d2413d82f6030c5258ab315ae1d444fc8cb51042280c2ff832b1522246c65181d105ae180c1d841299a6a34dc48e844f064104660d38943023212f429a82668233237c49f84bf087212f408c41139a4e044a08cc11916b203445a28b290f72099a08cc93f11722b4c585866d168e2af422b8a8a81a324fc05783ed129a25440b8817302b603440db82e103d1044e66c8ab30ea227e43b2839314b629e45018cb51041015e279894d10560fb435d84ad132e12c44a884cd0a96124468c868703ae07940f3830f08ee11d4222847903121b7463881a71a4e2d6402b82b9172218e4569839907c229745e8881102262124422869c82272e445ac83e115a629740d28ae5127e22e414f8ca319b21c6455e830b1632032c2fe89f90eca0e4c52d8a79140632d441040f3817e24fc05784f3129a20ac1f686bb094e25442668779031203cc30981d307a60f3c4be8a9b06cd03ce279894d10560fb435d8189090610e425684a709621de44a880f30a720c5c0d5862f059a13842628a6d0e3613d4277828110f503ce49f84cd0202133c4b340bf89e6253441583ed0d76120c21c84bd12a2015c244856880af10e425e816d059a0b22017c055005e0a7c068894d028623044a8846704be12f43bc88df09e614ac245841313ae02fc03b82b70f6a1a4c051863907ca14bc16586bb027a02bc001840f00ae106443c8613076a1bdc2474055805e03444a68951097a0fac1fb852b00ee0b1c1768266805f25344a884670286097c46f802f129a254423384f310560fb450e84f3129a20ac1f6895108ce1aec0c3843902862304651825f099a2e442a58cd9097a237c68c868704a60b341338ba704fe13144058535157a24fc56984bf070222e4057817917a2030c5728055099e226a02acb91157a18940588ad302f225fc39a823b092204045958317036e03ca017c52b09161034205807707da1b3c1ef84b502ee00bc5608055034103464a681431182328c4a8846704be133411d8b910a96336425e849111be3464279868707d2044c4a8894d07d2119c0a1825f051a034408c894d051a050c12f895101a226d42f18467033a05a45a3829118b60fa44608ca30476152c66c84bd11be13cc41584390d7606bc0a4829510860b345e8818d01a6099c262880b0a6a34641518abd0c022e445698a31016224fc45c8179034a2b94343897f0e6a17a44fc84a5129a2d6404b8ae70366114425d834b174d0466245862682270fc450e81b5105610e435d84cf022613442d34113830e0b345e88ba70252099c13f84c510161c5c29a8abd127e2b4c25f8381015e226c0bc810115ca2cac0618317036e221c079c89518b631c42aa85e9113229cc4fc8a91117a1142068c0fb129a0a4414f895107d2050c460846704be12f42a588df0d760a5406884b1059a09e41f184c51016270c29a893f016e1c1c25f821b13660e7c0a340d18c72253414680fb05220a7c4a882e907d2050c460877911be13cc29584af017e021420c87b503221bdc08940bf929a14ac03b895108ce050c206825f095e230425e854b09e602fc4a6895108ce050c206829f00ee02144eb825f0aba05cc0ba87cf0f1a23ec07d80d103160162068c4bd0ef2237c279819507ca02bc08982fd0d36195c1df84e9023102fe0d080d3027a03ec079877911be13cc4a886bb0342106406880bf0dee26cc2828315092e0ed4417887e822712f41f283990bd6067c1cf85050a2621e4114811308c5067e3778805109213bc231846f065e233c1fd413d929a25442338143081a0a7c295808504be122c4eb84af11821de446f87cf056e1aec20c86f7027a028c0c887b50e960b2c1f2822900060e7c2ee413d834200d4017862b0279063e4b184e080b3237c151894d12a2250412f814308ce14ac25789d70916103403b83bb0c4e1f542ae87cf128e016400080fb01e601940c7824109c1063e4f8818e80b30a8c4a689410a5601dc4a88467028610343ea825f0916275c31389470f9e000402c879504cd01664a689511282119c27982a302861034295807704be122c4eb86270f9e03cc07d80010faa251c1dd84af00b2067c29a8266833f1fac4a880650ef2237c0c7874305ee193202cc2a3129a2504295807712a2119c0a1840d0faa251c46f8543033e016425e853504cd067e49f84bf0fd220e41cd893f129a250412f814308ce0b042bb852b095e275c206833500ee0b2c16380a301f606540688610831f24fc05784bf0756067c068839d059505263e982cc81eb01f42954059929a254427982a3099a1de44a382d7076e119431180590a8624fc05780f503f207b423e84ff04f21b5c0ef882b053e204c4a18b3306ae0bfc5888941029214e40c787db0a25) (ReplayFast.packedGroup 6 0x252416e8a4081d3012c29640dd8032005c49f81ed0c7e14cc15a8807104a1caa01bc03701ba10e44a5403792a207043e386390032005c41387590f0a09245c880df15a228c40588a2d127e16c45d3823f048208ec69480dd009631c426582470072317455e8bd1168a252c65a86af02f22b943388673093e1a1c3a08b01113229cc0d48ab5123632ec58d856b03f200dc07440dd929225443e38639006f08fc06f893f0482222c2d88a7710ce0f0c041893f131a00dc00c8017127e16c406e82bc800f096c0e48123000d04262728093034213b206fc125049204244a7894b110a055406f894912a2180c13781df05ae02e4504812f129e282424089490786020c1d0815e825f0e64097877b06821ef2092c94b047e090453b8885015e254406f89490786020c01b85b702ce0b5c4338871024a2532084c0df12920f0c041826f047e090412481df14ee252c2098225073a0c544b7830b015e12c414f850306d60da4199808106fe13a41658047072e042206fc199129e252c0d080de833308fc120894b015e0aac0cc861a85570aac4a8860305aa0a644a842d5825e0edc0b3412f82aa09bc12481df1552165c19b8091025e0b1a155c249129605544a884810c0609bc11f824103be004c00082d507de09742d983f512821f2c53b8885044a0edc28889d3015e059c18d82ab085610cc4a6431b92962aa418d859705fa25b214cc01d0032253414c86ac84cf04ec1f58424826b18ac30c8077026a0b1a0cec3d101fd061e54c8a4b15fa1d320c0c9450e4e18e437d41778a0e08ba040c949010227120adc1a1030d05660d081770b7202cc3d083a4827b0684525874f13f21d941c98a5b14f2280c410850715ce12f462e41338342056a08cca2d070202c455e8a310b722b4a079c1a112960564270818081a30684099402f8342250c06881c1129a2544314804b1282097c0a18467005e03cc0ce40d1974e07045c8894304761c5c4a68bd10a9612f424884f3101e24fc5698267129a250c49f80af12a22f440e08ad314622e440588a2d15ca0a0c391854b19b2124468c868701a225045a2804b0da20bc46388119110e04f2133ca31105602c413381c112a205cc0174267945a2d145728887089e2594133444f98e2250c4a6895103820a0c5e88b91015e336468c868712822d1436882f1027911260d080f2817f068405f4445834200ba02cc1a100b105260d08148887306843034437834217b2050c1a101410b9e0d0815305ce254a20fc1a10b09106e0d082cc883306843814413834213ca075c1a101d5102e0d084bc825f0684097416d834205b2202c1a108a10f9e0d083e6848b068412243f78342106a1f8c1a108710f960d08ae2874706841d143d3834213ea1e7c1a10b390cde0d08336877706842c14279834209e2186c1a1061908f60d0823c876b068427043ad834215f21d5c1a10759090e0d08242845b0684116439d834215ca1cdc1a10a9d0e660d0856486c306842b142cf83420b3a1abc1a10aa5008e0d080228637068418d4355834214ea1a5c1a10a2d0d260d08354867f0684289433d834213fa151c1a105450cd60d0870c865f068427b400983420022196c1a10e050c8e0d084e285d7068417543218342136218bc1a10df90c560d08786861f06842b689528617068422d430183421352132c1a104c90bfe0d0844885d306841cc424b8342092a129c1a104a50a860d082a085c3068455742d9834212aa10bc1a1042d0b260d084a8838f06840e342b78342128a15ac1a1094102a60d080a88553068436b42a583421272142c1a109350a060d085bf12a509760d0826684af068423e4251834226b2127c1a115e909260d0850c8483068422b423f83420f8a119c1a10ced06a644c8589196a06a410942319292328c252819e842732d4109422f8cde16d2115cb9112862e9c11d858c836b25040258190822b316c0da8115125d08a649f88b915a6127c1188901168d084e14282131041087e55a892f0a4107e6400876b15c20e4a0f5c4090ae219042528725149d079e0f3821f0549079e55e8ad316b2025c3998a9e83cb31c44a38c5b092222642e241a9972201ac44c81a904a217120ebca5d14ea03e20eac6d514b502b605689fa83a7092432441b598b62b9c361892f194a012c0e841b195fa16d205ec25f1282251431c825b04c2098c12785db06920504436868b017906ae4d485e2834313444a8419f8552252a0cac93f07a22ab209cc94d08ce10dc09c881c8323164c4a0418f968e0db44a08b5914ae24f452e85f5157905ae00e8019099e02bc1e880ed809e03b421d8100807f05ac1d7803e81cb00f428f80e483131b3c21284d70b95061e4a584f3101105de3a1863912a20e942b7852f0d26194422986fb000228420adc2cf0e8618e4250871d0e52252c0ea84f30a62101427588d70d16140417a858f083e2294486895e8297250c1158a23039d051e49f804f01fd038631c8b590d520384196413f928e119431640df910a297c06f41338266251c03b894d12a21b3c17684bd04cd04ce03b897b129a13cc4a887b7027e0fb41f583e90d9e20ac4a88603127e04cc59a894d08ca07040ef850d031e052c4a1413f92a2253423281c100ee25ec0a3813f03be143422b8267128609e4000828303d212c459a8b330297146416c8066827f)) (q (ReplayFast.packedGroup 6 0x37c68c81c71722008c5ac83e1168a0db44a086d1127a069431c802d00b6328c0148c5d0d5e252c3438bd104f601c45728735094a1b0c2f4874d09820dbc58d8cb5197500a60168869005223b44a54071847a01ca034c3e106da24f40d28ae514962e9c4bf8735011601c4117819f0791016e4a5805b048200a401682a50c35016e55e802316b2071c5c88adb07c22d141b689410da224f40d2805b15a60f04261893f117208ec122873501be34640148639005a25445e8823d00e62e9c525808b00e208bc0cf84c103be1e7c034886b154a023a023c4ad010617cc44880470595016e1d98241038e020c4a08639005a1d0c4c681df02122a0418687bb1122016c1d3894b04da26aa084c0df129e00b44a88299137e251a083c19f0791037e016894b087102ae6388bd1156a21ac62e8abd08160d2c545409f85be02e4163407392821b445c88bd101de05ea012c1b3004a1dfc26484d303aa0e4a014c02912a101c655b8ab2805b00b44a1824880d324fc05784ad078a103c1e883cb059500b64a484ad010600b427c890503bd00b611e823b00462d640168ad312aa01a436886a900e22d1458588b512962b144a484ad194a254432d84c300e612641228735015616d404f841301be252c26d807281bf251c232829d07860b5c489876d06660c0c04082ca815702ac252409f804601a43688ba716b200b45698071168a2c2c039849917222b6411d8245129212b404f8bd114e5027e4a78d19196a252c6528951013e13041b780df1976023c58d89e50c8219242078c7109b620da06fc6c30157136c62e409f994a2524410874d13ca1b0c2fc84dd18b501ce0118b59005a2b4c3548ac512aa01a43688071168a2c2c45a865b09862e9c68c823b127e22e44a48ca5157a0d8c39a81c70cba292c57e85b500e6027c039894b066a104c01180690c722214112830f08de0aec17f8240813f027c45c865d17220d8c0d98bd10115027e3a6809f015e0ecc45c80230da22af45ac8b91047618e4256808312a22f4443583c5005214f204fc4c1011f32d465d894b0e920dba039c02d127e22e401180690da201c45a28abd15a62d6432e835b00e600b4569802316b224fc45c8071168a01a43688abd06c634644a58cb5194a2524047802d127e25441e280af06b628a420782ca811f31c42fc83b315ae1d3465d84c1015e0dbc58d813102ce1902039c94b082600b449f8949095a020c1d980af00e6103c51482cb10aa0cca039c02d127e02bc4a483b31296104c256808312d2237c3bc833310aa13a41b3853911ee0972038c949069101a64a88039128100b64a483b300d2254401c89410c7226340e38949076612b4041829d05360a4c4a38065005a252a034c3a10f6100b64a880391282071c016889101c6077c04f807080cb200c0ef81fc805b22242d78a490f320e6a011c94d12a2252c011894700ca00e44a088890b6200b412489430382132c493896312920ef43b184ad00e62544011894700ca07044938763129a16c42658949095a09244a1828300d20b7c40182e309020ef442d83a10e8624ec4d8853c80e7253c19a833f01be0d5c19781df010224141654069929a25441ef82491286252c011894700ca2f440e08b9100722d141b680b1145a2b9462d885b157a125406189bb0b62132c652802d174e08ec38b8551106632d435881eb129212b44a08793092234644448c7103ca22642608a91197601a417e805f147e0a7c23484f10a6e1a842848b1b061e0dba034c9511296008c4a38065196a16c42658ca50922316c124894317a207045c88039168a216c55e8495018631c444c8a9119760db40588a2d15ca00b45d3823b0e2e154441986b103d634644a489bb03ca13044a684ad124e0ef44a089631112190458d836f066a0cfc06f835705960cbc0404065929a09244a1893f04de00b40e089510506019424480731292020c256808f00d201cc4a484ad0212041a034c94f078a05541ef860d0bc60b2c034842702822ccc25984b7055e07ec1c4821d015609840e58ab8821309244a181c11666077a083c065011e01cc01682cb01bf252414d894b082622141d987790471023e49f80530492250c137808f033901ce0328951009600e44a040659296008c4a3895100ca252c0118947092232d46388249174e07045c8894304761c5c62d8ad3146202c4516872f0e82136c55e89170d622cbc2c48523110a1e4c49f826f117200b44a48ca5010612b41d9852b168a19cc115889903ca2a4465d8bd114e615fc55a856b0efe0dbc19f88550bc601cc4a58779110a092408481de80e7349c0fc83d50c820bf412140478bc604b2021cb45011500b60168023128e26fc4a4824912a225344a182830086137c37182c70c56200c039402d8492250c4a8894d127e043402380df1296008c4a384db015e0e3408388e9012200b40f48065072e1b8a06fc249127e250c0578100806f1024580804b1949008e01189430491008e4a881df0492090411f80df127e00dc4a687b7129622240978439129e055414c83df0e3e008c1d483a102be00f409280010ee607a41cc80750f5e088c23d415f847e090406f893f129625344a882d7025e10e44a783a107520a641368465006e077c558815f01d6273a0afc465050623f41488023058d04be1d0828e824b1f2c200412388ca) (ReplayFast.packedGroup 6 0x7c4a08639081e183439383d1015e04b406681010a72013c0028135047d04b603883df08fe0864216820f043a1a9207fc2cb06ca25441ef80ff00e20f7c0a08639081e1834234812d11a2233c51f8541134612c44a4829f10f21c642f883fb0b760602096c3df029903fe31a851f029903f6038801312821c9c49f80af14520f4440d81dd028e03f44bc8539018a0334088863901fe04b44a884cd099e0f1445388af000a0bac34180a310861a4c4d383270ab10536038800f128e346410288148273280c06f413586961ee454584c504f223cc19e412d80e224fc05783d1035625e406680c50546210a07fc071002624fc0578979019a03141e88147145203fc038893f015e25e408883d103ba28a4207860d094e20ac25c83ad044e0534165894b055a104c294895081ff254407f89410c721c9c00280a305c103fe048823281472864038400580e22504171813f0a3e0014207893f028a04ec2a2886d013e252c234824d1146252414f8b22812301c449f83d1015e103c0d5812d0595004e4a889cb03be01c449f81c71292103c0578a290582072c05181cd00261d1407f82ef04e2252c2588413062e095c1f8827e802701c449f82c10c72071c4a4804b027201c449f81810b8216ec0e382c104be02bc51483d1081e004c0ed8077012209c409a894b150203f40de88f5100a0f1429c870e82731b3c0c085bb0b4a168c0578a29081e0734167823f0002296409a82c7096204e416540a380e224fc0578a2905820f441618089014601c4233814307d605d45538169054e083406b40a382be01c4207893f015e28a416081cb1296104c051882b07ae095c1f882ef04fd057e1388386814701c449f8bd117222b4c51880b1038e25240eb81a515ca25fc651840f015e28a423382e3028624741f4815f051a030c39a8d19033609343d28d2718b612940ad408980e2071c4a482c310f224fc12f83d1015e103c0d582cb1502014406b84b1014a022405187d91295072e038894f078a00a416540ff80e224fc0578a2907a2097c0e3895100960034233840f0c721b3c07f800105a61ee416740ff826a1f3c31581bb037a0b2c35d815705d221e4002848301fe14e434188a30d1a158432540ff80e224fc057810101fe031410c415b82f2175c0cf81e280cf328c0e58b5917220f845168bd115ca238c1af80e101861cd403384a50bae056c0ac807282b705e465186c30e9a280c2b580df82f2037a07dc1790d861bc455a89310bfd019e0ad800f00e2316c1db8c5d0c722544171893f081e29f40fa800d04be00ec4c880fb00e207d412f8951001a103c62e8181069621e42d285bb04ba077c11f8001008624dc09a86cf0962275c03340fb8f421b3c46f846f0d020efc00282cb026a03ec4a584730b91056e31c88df077e23140ad41f5869601c45ac81cb00e62d1462e8b9117a2038406186d104762e9c0fc81f5047d07e60bc8ca303962d645c883e1145a2f4457288e306be0384061873500e6292c57e85d70e9a280c2b58179065617fa0fac93f11722b4c651894916b206cc045840b1079010e0bc807103962d645c883e1145a25245e88ae511c60d7c07080c30e6a18e43688ca304762e9c1778077129632d434384091a3227e40fa8a4b15fa067c50185ff06561b0c0d983a318ba316c49f8ad3076e11bc20588b9000a09fc2368abd008507d6038894b0826076c17786d117a22e445ac817b00e605641388339105606042d28250808301c402081db017224fc56881f51289010603881c7128225441d984cf095a020c26689450c7201040e38941128a18e40f3893f03d623140fc822108dd010631582c70d9e18c440681cf0df607ec49f840f0bc6001414d88a3008226f42d080e483f7003c4a8894b14221ddc0fa8ad10bca177c2ec834283f3252c20983b305a21dc42c7884f12260a7433a894683eb01c40bc823b03962d645c883e1145a2e9c0e38b4506da2504368893d0d622cbc47184c30d6628e439a81eb194a01cc5258afd0b6a16e455e8bd10c7223142ba894b082632d41d9879f03ea08843b885bd15e6163c410808b109e280c489856b053a316c25d802483eb071c4a0863908dd07b64a58413095a020c1d988550ef2163a0f5c94b0826071c4a0863905ea088423741e7838e25044a2863903aa001423741d580e2013c1d9894505da252c209808303aa01c40e389410f76077c3cf819483ab077c12e879f0eee06540f0858f070a20ea0e5c945049107264a28248838f0e4403841bf856601c20d4c945049106764a2824883332e444cf40f580e225340e0894101ea174a0bcc00f19b1046e08d891c801f003c4a2415f868e0a22098ccb5194608c420483c8820f252c3438cb515ce1c444f18106825f1b3c16386d9051104964a483c3010625442568465012a0c22086cc71163233644a38c5b09222264283822f1296084c1e440a59282097c233857880bb25044a6814308ce097c1d98083095a150402e8933014a275c0fa82ca82132e4455e893f11722b4c2aa81e681bf0cac2ff408f84ce2532038c943128a092202dc26306e5003e007894c80732b4c52e4023996a179c2e281e28023253c4a1814d037e289a007c9510072008a006c00d001e0044160812702b224fa016ca6903bd00a623f83df026a053421a8a448047008c11e89428047)))) (q (q (ReplayFast.packedGroup 6 0x2d14338873500862d6404b8027149606c44fc4027801e01c40bc8005157a24fc45c895117a22b4c0098949129a071c3388b45095a245c5188897172206945728cb512961794652823b081e025c5258afd004e280c0ef824906a22e9c04581b3197627a42ff405d815e0172021c00f00e22524256893f015e252c20985e50682020c05c83b304de206c3bc81e9166a1cb4049804710aa1662013c93f1296001455e88b915a6084c04583bb174d004e007807102f225445e88ad3000a2af449f88b91462245c44b8013168a095457287210986250402586d10c021cd45ac823b004e328c2f28353196a331c41d82a11722025c68c8a4b04922e9c045804313c627e2021c00f00e205e42078951127e252c4a6891d17a22b4c0028abd117228c448b889704aa2b945258d190bca0d7439084c30e6a012c3688b5901162adc1098a0301be045435184dd003d009e038817912a22f445698005157a24fc45c8a31122e225c0098b4504aa2b9439084c31282012c36886010e6a2d6411d8d1905422e4404b8a4b15fa175c4fc819f1406037c0d9808b174e06a200fcd270045004e0028abd12a208a45e8893f11722b4c009800f127e254416083590bc9004e6518013004e0702009c94d129601c4207823304be25445e88005157a245c5698a31112e2e440d28ae512fe1cd468c8295123a071c114823b127e02bc45c801318b61e8400f846705c611fc126829107b9007e6938095149629cc4b88ba70491004e03881791a321a1c65a840913f208ec1188a0301be1b0c1248164800b2544038800f127e0f4405782e3003e17941a28341129a00144c18273081e077c1198083095a02642f182090536010c266894d05c624fc1e880bb0026168422a84590829010e33d86cf02761b8422a840c803f08fc0ef8071129624fc0578005003e168c2d285bb04de0d6c4a680890c72252404880ad10fa000430580630b82260c482804300e2253400f85a5012208dc0de89490769010e04c804305f61e8c3af81bc815b01c40078d19129a12c452c8204813301c449f83d1039e080416380cd017502461328071129225344a7855b1a522b4c49f800504de29745ac8ac512aa007c04486d1012203bc45a8bd115ca130c6518d191722064439a828100e6292c04a406380e22b4c49f800504de29745ac8ac512aa253400f80890da2024407788b517a22b942618ca312923464207828104ca01cc1158a4b0e6a01f448e80c9001e01c449f800513060f4406280ad05c603545308063003e16944a6825d00020b1c13281df0d9e0a042d18251019e115404c814b03e60cbc0f740cf801e01c449f800504de253400f808905c603544c183d1018a02b453080630b4a097400082c70276103c03e891d03be1b3c5698a5d16b22b144aa86d1012203bc45a8bd115ca130c4a489571a4e03f2064cd2901290246038800f127e0014137835b129a007c04485bb0b4a168c17183d1015e0b042338091018a03540808a610a72018c36781df04ba00043e781bb02ae20d2048c07103be08cc11f84370c3205840de84b114b1022603882c3047e01c44a084671292050c2dd85a50b4621f452c80010962093c295897b00ee034c589401f842e01c40bc893f07a202bc4a6800506b609bc0c0894108ce25240a1894b012201c44a68949000a0d6c49f81811282050c139826b003e01c44a6800506b624fc0c0894108ce0b044c180af081e0e3c06c80d501b6065c2ae817503be17bc54086df025d007e161887908ce0f442ae8459003e077c2f785770c96022442589d7064a12c44d385f10882276a048c2a7020214e415c8687058621e45698b5912aa29745e88b9102d226640d2897f01a6316c572852b106612c447a8253045602443228131083609e2048c071127e0b04137835b081e15dc53d81ca80a7032c0ad401f8b8e16ec37d4005800a2532009c071127e0f44057804f020203240154005801e01c449f80af1452103c48e8ad314620f440098941168a03e444b8721000a253c693895105c62f44368805316b22c2c45a8ae5098603fc038800f000a253c4a8893f015e033c5e88ad31462004c5a280f9112e2504368805316b22c2c45a8ae5063a02341e889b31452007c4e580731496349c06280cd0e42130c39a809119462bf4207891d1a32056a07fc101125a013c049894b082603f44a483b3010612b433d82b70596215443d40fd80e205e465a894b16b225043688bd112a2133417183d1015e1a1c68c831d099e272c07e808d00e608d40e98735037a04f43dc82ce81fb003c0388d1912821b445e88951063a272c04680730e6a292c04a8ca3095a073c33d409595fa056a048c07102f2103c48e84ad06a602440518cb5198e085409d84df1a320bb409e825c803f254449f80cf099e043c06680c50192250431c84cd0e4e252425684470a3e08cc04880a3003e168414d81450a8a0254489886d08d20ddc349849280a701c4007893f07a202bc4fa805300960a0c0808949019217941a08258800b01c4009893f015e28a407e807112962504393840f0c7203fc4a8807102f2103c4a5801f0c82250465a8ad314622d1407c889717a208cc5c881a512fe2b9400280831292328c02581b5063a2d6468c82990e6a01cc62d840904621b0c4fc8138800b01c449f894b05c604fc1e2823307be) (q (ReplayFast.packedGroup 6 0x16a44a5825105cd004e4a5800508260ecc04184ad10aa0b12003c071038200644a08951128a00140258949129a0a0c26685ab1006133c0038345166a205c009845f03be009c0f683c4804f01c44a4879f095a020c1d985e305960a2c489843f06f22dc2009c1df00e207044a8801912822514025894d0b5625240038345166a0a0c4018817095a020c1d9800512961e7c00983df129e104c0f685e3059607fc1fc80810589004e4a8801912822514025894d0b5625240038345166a122435d4007801e01c44a880191282251402589490766253414185ab1006133c0748947000a1224171894b150e2de430983cd000e104c0138029001e01c400c894112a20b8c24489450382012c4a4894d095a16ac54382830766133c5bc83cd004e077c14d84cd07f20fcc2ed80130bc500a635d8b350f5e024c27e896304b9009e03881c1099a117c515828b03bd001e0078071038225444a68283003225044a2804b12920ecc2d582e316f20f34041855f150e200c26784ad099a12244a783df000e01c44a783df0382133422f83fd080e009c0f84007947e23f40be8b350c5601d40148a530806001c0d181ad03e100a604180a70bf5009e051825b035900664a880710382253401682e3128a00644a4804b02de0b944a585d5129e25340e08413105600fc2e940198382071c4a64013834628aa008ccb505e5000e007807112a20b8c1e880af129600144a680030bca0d141a08233038e25040088413002601c44a580110826000c4a68233038e2504041800503b21d0c31c880d03fa016c19185df0bb213f2009c67b004e004c0258779136e09640f6858f0bc6077c03884ad01060ecc3cf828b01ae0062013c00f00e2252c0088413000625344a88233038e25042f284ad01060d041a280af07660b8c1e880050cf6004c244804b0ef22cd44db825903da163c13b85e303be07fc06b879f07f2006604081e0802701c40bc80af12a2000c5e88233172225340e38b4506da02c40028941002210645168ae50e42130c009800f129a08cc0e3894107660b8c1e880af000a1194047867b00621d0c31c829703a9004e62d8833095a004c00c800f00e225444a682e3000617941a283411526252c00884130466071c4a083d1015e0014013800512a2000c3a1894d05c62a4c05783d10466071c4a080110832252c0ea81ed111e237c01780a0804f19ec0f482f90ce90066693823b1a322d643a186390a9a01cc0f381d513762b9c17d8019042a24740114013928e11940134011801e05e40388951000608cc5c8894d038e2d141b680b1128202bc5e885e50766133c256808305c60d041a2823b1a32252c002894f1a520f14549855b0e8616e41788abd008e14f40d2897f04c6177c57282d90646077c5d3854d0f3e1cd427488e90022003c4a684ad0bca0d041a283b309ba023c018807f02a100464a38c5b017a26ec0118ae714e622343b9826f02aa0a0c4db8398800700ac5c889511292010c4a7801316b20f844a682e3152600d40018b4506da26040d2855b1a52328c68c8bd104f625fc5728735012a094c0398a4a800701c40bc802b172225444a48043129e004c5ac83e1000a1d0c4a683df05c62a4c23f83c512961a1c05782c108ce097c0a18a4300522f4407085b90316061409b84e9034a25fc0088b2b15fe039c1c48ae5073e316c04280031066192c4028131109213bc1ec861d018500d64a8894d00e2253c4a085f704be0b0423f83c505c60f4405782950396012401a80a500c20c641578b0312ba01dc1c7846c808700ac4a58949129a254405780050e86010c025806710920a14099404392960014209802b129225344a882e312820b0401f84110086095c0b6825c808701c44a6841312820b0401f882b00b100fe1f681df15961b3a015c9511395009e038800f05c60ecc1e880af0c62295433d401380961752008c0af09d223a412f837c800b2534119807112a200441ef8bd11a4e0b8c5698a31000a2af448b8897127e0f4405788b9081e2e4411d84cd034a25fc57284cf08b2004c5a2867116521cd4013804f0a4e00ac0808c5b021e044408b80c1018e26ec1968ba712e229cc573817903be06fc4f08d190045009e007807102f225440088bd1000a2af448b8ad31462225c5c881a515ca25fc49f88b9002619c439a8b45128208ec1f583e905c60f44057867b0b9a25246518b59129632d415486d10d0e10245d380731a32022c52589f9156e084c0d98138802701c44a8801107be253c1f583e907da24fc16083d70c5609c44a5841310550046038895115a628c40028abd122e225c390893f117208ec009894f1a5200444a48ca30452253468c855b04922e9c53f8275165e130c1198b91045625c439a809514962f44539401180262544002823300e224fc05783d1004e06ac4a783b3099e25342568047039e096c04f82d9009e00440808195096604444548a3e804f01c42668083129e133c1568695087600fc12d88728023003c038893f07a202bc26685e5068202e44a7847f004e01c449f894f099e0f44057840f003603b40084027804e0b1c3158153084606ac4c2402780e2253c49f80af009e05ac0ca40138382254449f80131292001402e86d102f225445e88005157a245c5698a31112e2e440d28ae512fe004c6528949127e22e44a68d19038e) (ReplayFast.packedGroup 6 0x2b940398ad7030e2e9c38b8887019616d4501856b196a17e465d863901de12b44a8894b005a020c1d9894f1a520f7c0218031053a2d2c4b5812507ca03944f489bd0d1621d2024c1a700e225244a684ad166601c400281a70006002c0bc8007128a32940208bd1005e25240e3804501862d641f08a2d15ca01cc56b818716322e9c38b8887095a073c11b864902ee280c2b580ef12a232d404780468087000c0058179000e32d40208ba70085011e19d85fe805f001c0d3804117a200bc0618949008a071c4a6404592822d14178402f805e01144a6402f800a001c005800302f200bc0208ba70e2e2f440108ae5110e329406585b5163232d40f283c8808b00bc4a789510b561c7c03d8b3480870cec1f2402f80e22544017894702462532017c0070016000c002817900e2010c49f826f129202e40208ba70e2e25445e8802115ca221c65280cb0b6a2c6465a894b005a12444a68d19099a16ac141802f13f22cd44db8603009a316c0f28767069e22645018cbb123a008c2ff8d2713d2055424084cf06f60e0c32081c50371010e03889510086251c091894c8087000c407894a808325141244035928a0922017c02f00e100b64a8802d006a252c4a28071015e24fc44785370c721f444a080010bee200a01ac94b000600d44a780af101e24fa01ac94712a225244f78035011e200a01ac9490106080a016c945015e24fc3a1802c805f25442d581e8805b25340d3881f1292020c2d580648057001c5a280f917a2030a014c945069609fa012c071034e00140bc8007128a002c0018b5907c2250436880e101de22d42258b4504f6032c4108bd11022175c501856b11be0efc49f88b915a6156c27585950fca0d945d3807312522b5c0558024804f001c51880b101f206945e88ae48043001c51681190a3a02c200cc0030ee61e4441f401395ca22540ad4011928a01c40d383df129e068402a400d8b020b22005c23b00e1001e5c881a6800b31c4001c94d12a20b8c006894f002225244a28a93000a1d0c00187bb06922502001c011129225141a48071001a0f144a2800315a2001c5e88b59157a23645a2856704ca06640388011129212b4041800d078a08ec0ef8071000e25044a282651722000c5688b59157a29ac5a2856711b21b4445a8ae50016130c39a8ca5120a209c1988a4b15fa16d40bc800716b229ac5a2856711b2250436888b515ca292c57e800315a2252c0068249174e022c10983c88023077c038800716b225140018ad105c600344a78a93000a1d0c5e883c50026098c12f86fb12822d14077859f0da22af40108071000e25140018ad10026097c002874305c600344a78a9304c61bec1e2801104ca0062008c07102f2252c5e8800716b225140018ad112aa004c12f89410da21aa407788b515ca2b142618735000a1d0c171800d129e2a4c13186fb0b3e2af45a2868707be0f1411d855b1a52292c0088d19020e0f2404a8c5b033e328c3518507095a0b641258921174e2e44413808a80431aa44a584c7011a2ba44d283ad0b02173c15f4019928a167c55e89410da22d145e8894b16b20cc40398ae9134a16042e788450591004e038800716b2252c4a2800315a22554354800d129e00145e883df0ab634a400982fd0f06081c21a879719461a5425c877b0546163c5c88845034a25fc34b8ae504a60ffc061817b0e6a292c68c809480272514119807117a2001c5ac894500062b443548b91000a00341e2882707fe004c0c6806b003211540108071128a001c5e88b5900062b44354895517220694572897f0e6a00341e282e3129e156c6948a4b004e316c0ae8ca31a320252013c179020d0086009818d17222f444a2817b049100660388179001a0f14413800716b225140018ad10d522b14171894f000a2f4423f83070a1625045a28c5b0da216e41258551157a0f043388331106626ec083401380e2005403e8a80801b2514038800712a2004c4a08233038e2524006802107d21b3c315827112960062010c94b0042006600989410466071c4a48005000e0062010c0710026250411981c700b2252200cc241096205b413c40139296004c4a48005000e05643058179000e2d64009894901c22b1445f86d101de22d45e88ae50986000c5688cb51a321a1c2098ca30c7200145c881910e6a10244fc801917222f44368819d02f500665258afd033e280c06f86c3074631740fb8674802700144a882e30766004c1f483410526252c1588413010612b42d5838b06e9004e0098021003208fa010c007002600844018003129600142dc83b30c721d0c1aa86fb04c6020c07181eb0602212420f8605050a026a010c0710c7200143a182f900321bec0ec880c803300142d685a914220944142894b1032104c18b401380e20ecc00280070c72254400982f90496252c2568631082619d2009c071000a004c2dc83b30c721d0c4018083095a092c00c8005000e15bc401824b000e00144a584130e8628440208777111e20ba00cc6fb04c62d2c01084df010d004e00c880300260ecc31c80050e86020c25680290032004c00283ab004e284418040298df601c41aa82630e4e224402881de804f01c4041800712a2200c4a580050e860b8c10882850082214c17d890909be011416581df0f3d00660388639000a1d0c4a883eb03b2203454186fb0b5a))) (q (q (ReplayFast.packedGroup 6 0x7c00c8ad315a209bc0aa80eb0026005400e883b1096003455481de802725140038071003e12044a683df00322b4c447802b02aa000407585d51a52156c56880af19462f4468c801b168a0db417880b1018616041b0801308520f4c1db81670c190036447800c8037253423385d1003500ae00b8003128a006456980f2804701244a2401f80322b4c4a78945000603cc00b4019800e01c400b8003128a069c0008ca317a234644a68a3101621c8400c825f003e2514124401f8042030c572888714ba05cc2e8801f129e349c2098295123a03cc0ad893f112a05c416b88e5007e06bc473401f94ba1cec4a6401b80e212044a683df049a2dd41654013800e005c00181a51022004a00cc02b006900064a680190002254200cc1a7000e071c5e88019008a030a00cc945049100060078017129a000449f80af00320b5c047801f0046253423282ed05ba006a011c1510762212c309833e803f001400381a7000605e44a28017000224fc00c801f16b2253465a868717a2071c5a2836d01621c84569802706be1cd45808b19006a01cc559819f0791007e007801700e2023c16b80af01722534301826f02a20ec40c4884b0c261dec19f85870a7e1bac4a7809309721afa00cc1a7000e000c0028017000232d43438bd1129a071c5a2836d01621c84569802706be1cd45808b1918b6079444c8019034e001c0bc8005128a251c4a681c7168a25944a08a030922316c68c89f9196a2f44368824902f6087c2ff4019800e069c0028003128a005c4a681c7168a00045698027163232d40f289470d0e2f441b680b10e420d7c39a8b010032102c12e401982f20f22000c0190002069c00280070006003c4a38491129a071c5a2836d01621c845e88c5b0aa21d04022880f034a2b94086401995a2008c29b801e8003069c038800f128a02e4057894d038e250404183b305ae023c00081a7128a0a7423282d7015e071c4a08083076600c416e8b4b061218e419187f30031000633d82c701ee000430b86390645008e0d38007000600145e8894d038e2d141b680b10e42009c1af87351632023c4a38c5b101e2264011894e803f251400b8ad1111e253400f834d00820b5c232802f005a281c0a8884b067d01060d38007000a2b4400f8bd1129a071c5a2836d01621c84013835f0e6a2c644a38c5b113200b4011894e805f005c03881a7128a253414e846505ae223c0e38941095a020c1d9894f05320f7c4d1805f005e02cc05a880302a20624000884b0ef603c420e84170a7e25dc049822706b6077c03680dd04b900be0d3800f05ae13340e3894101060ecc0178395034e01c42178431099a12b404183b3077205fc2678b7103bd00be33d84cf023a16e4500402d834e000c4a280170ef2256c46a8009038e2504174888f005a1ce41f3402d834e251400180170ef2256c46a81c71282258c205800905d2223c0a7863d0f1e0f9a00fc1a7000e00144a2801717a225340e38b4506da02c4390802706be1cd458c888f0b5216b401681a7128a002c0bc8017000e167c55e85ad0b52277c447894d038e2d144a083b317a20b5c232829d003e2d64368802f128a005c0018639111e1de420988df05ee1b12017c94f14de0a6411681930282209c034402d98b622640168945002e16b42d4888f0046104c128831710320cfa016c94f0826094418b8819067d008e0bc8d29129a156c4a384911a32008a00fc945002e003c4a6846505ae16b42d4859f016e007c4a68a6f0282003c4a6829d08ca0b5c26683b313461c7c218842f02fa133c33d8151030605fc210401f929e104c128801b062e281c1fb401b928a0ed400bc007001600140d3894502f2000c4a4895100822e9c38b894b196a00bc5ac83e1145a005c49f8ad1111e14dc35486b1165e221c4a681c700562c6400d82d7011e119414e8a2f138e01cc248858b0b85006e0d38005000e002c0bc800300822e9c38b802f16b20f84516801715a21aa43588b2f110e32944a4894d038e00ac06585b5163224fc29b894b111e32d44a381e50b160f2200bc005034e01c44a28003001605e4003801b002e32940208bd1005e012c02280c316b20f845168ae500e62b5c0c38ba70e2e221c06585b5140615ac077894112a2252405c804303b21e3465a894d0b5618ac01680468037000c0058945034e0014003807102f201040178b5907c228b45e88ae5009601140618b1900e62b5c4a08951129202e402181d90f1a2e9c38b88870766253468c85ab0c560134018802d009e25ac00d83df0922247400f404f80e2010c4a685ab0c562524256804b1282254405c81d90f1a119414e857b005901360028945034e002c0038179000632940208bd1005e012c02280c316b20f845168ae500e62b5c0c38ba70e2e221c06585b5140615ac0778cb5067617fa025c1a71292071c4a6404981c2063a021c94d00e2069c00280030016001c4a2817912a2252405c80490f1a01045d38717005e2d641f08a2d17a22b944438cb5194a16ac25681c71666049c163804500e603bc0618ad7030e032c50185b50ad600b419d85fe805b251400180710086237c4a5877912a200b44a483b30062119414e896b0612049440787f3069608fc262855713aa2bea021c003001600140d38007128a05e4652804117a200bc4a481c7008a030c5ac83e1145a) (ReplayFast.packedGroup 6 0x2534004801900362e9c005825f1092005449f80af11be104c0098bd116b20f840068023034a2b9458c881100021a1c68c84b1105609e446d86450a6a02142b0867d12b20c8408488af123a1924089401f80b209c41f483eb024d00760028179128a001c00b8003001e253400480190036002c12f8849002a24fc05788df082634640008ca317a22d641f0800d0046204400981a515ca032c2eb89f916321a1c36881df04820074258882b04f2236c29a80850ac215244ac8321067222bc48e864902f6044a00ec071034e05e400b86d116b2328c2f0801f0e9a280c06f401b928a0922005c9450492000c0bc80070016251400b81a700e2001400489410da22d1400c8015127e22e45698d190002328c5e88b5907c2003401188110026069457280cb0bae27e4343894d174e01cc2fc84050e2a2af40c085a50b82077c47a83b5166631743804019834e000c0bc80070016001400b8945002a24fc45c8ad308261de468c800119462f440048b5907c2003401188110026069457280cb0bae27e4343894d0652006400d81c9174e007400281790006005c4a280070002328c009800916b20f840068023034a34645e8881115ca032c2eb89f9002a006429a802102f2005c54f81c9149a007c3a68a0301bd00864a3840b04b900764a08b4500e61b4431c846f0bf21e242028ab50e2a317400e8abc803f000c0038005128a005c5e885f9152205ec44c833918ba007611f840b0051006e0028179002e000c4a28007034e01c429c893f015e2f4457280cb15b634644a6835b0e7a19941b38b6d0036067c6938a0301be1d9c2fc83b7053201cc0bd846d018a0ce200cc003000e05e40028017129a003468c800119462f440048b5907c2008c4088013034a2b9406585d713f2006400e8003128a005c46f87790b16102c440801f002e251420589eb0e6e17ac0108945002e1de445182e9108a1d843f5859a804325040a1852506e21c1c287825c803f19fc27a87e30f2a097200ec94718ba293444c8a910e9a280c06f4019800a001c0bc8003128a005c00488df0ef234640008ca317a22d641f0800d0046204400981a515ca032c2eb89f90032102c0a488bb0f2a097200cc179000a005c4a38c5d149a2264548874d1406037a00ac0070006005c0bc81a7128a001400488df08261de468c800119462f445ac83e1001a008c4088013034a2b9406585d713f21a1c4a6888f0a6e0b6c40782f70fbe07244a38c5d149a20c41db8899060a2a4401d840500e62ad2006c007034e05e40018005128a005c0048b5907c2004c0008ca317a21a1c68c894d05f600340858121127e2b4421e888f14ba2e9c010831f10222b942cf80cb157a175c39989f915ae17e40c38a03080a0f240e888df101e188c62e8a3b01f50036003800502f2005c0018945034e01c400a806f109601f400e800916b22b6c009894d099a00046518bd10d0e346465a800d15ca221c0658b01033e27e45018019000e00140bc801700060004651801317a2002400a884b001a2b94065819f1406346465a868716b22b6c4438b0113f201bc4a6801f0ef2104c19f858f0c2624fc49680af06b6041429c8003128a005c0d38071127e02bc65a807d003a1a1c06f8767076e188c2368024803f000c0038005002e05e40008ca300262f4400480151096003457280cb033e32d43438b5915b6221c58083c88033253c693877908260cfc2c78613127e072449680af04e6006c06f81030bf20ebc2368072801b001c5ac83e1145a06940068038802b01c4003823700122d6456d83e1002600046518bd11a322534134883b012624fc568888f14ba02a40d2894f1a52156c00d4009800e00544a68009129e156c6948019002600046518bd11a321cec5a2836d01621c8400d8a2d034a0d841e7401b8006001400b8ae5110e014a00ac0091a52253c009800119462f445698007000a005c51880b10e4225342ad8d190e762d14013835f16321cd404a4009800e00140bc8017000601c44a28019002600046518bd10d0e34644a6877908260024693873b168a0db40588721002a005c4a2800301e5005649f8ad3015e009c65a802b06be1cd40658037033e27e450180df0ece0b5c14c80150342139a00ac2cb066e068404e40098032004c00d8b45003e001c001800500e2005c1b680b10e42104c3bc800119462f4468c894d07b62b944438b19012a00b44a28017000634d469b88c9119a0ba400a844d0056002408f402d86520bdc094402b80e2005c49f80af04de20ec506884b0c260cfa00fc0070006001400b801b168a0db40588721002600046518bd11a32253462e889907b62b944438b19003e00ac04a8a91002a22da015c005002e2c6444c800119462f4468c894d003e046c04a401f800e005c0bc8ca30d0e32d41ed840915ca27e41188138803701c40d3894d04be119c0b9801b00e2005c4a28173129a119c2098779099a007c253882b0056068402b402b817e0fb449f86bb015e09bc2438967036e0d9a00fc071128a005c0d381730889006e4a383b705ae239401d82950e25006603881a7002e25144a689410baa1edc0a1846702e6253c4a382b9089203d4068852a8027001c0d3807117a2253400980191282006c4a282488037030c0118a6903bd0066003894517a203840618248802701c400b89450056)) (q (ReplayFast.packedGroup 4 0x2f440048b5907c2003401188110026069457280cb0bae006c0388003128a005c00087790826005449f80af003221240058241047e1c1c00884b1001e236c042827d0ac221042308947098a068446f8779123e24fc057894d034e12f438d860f0f86007430f88df097a1f0c00f87ef0c3e12f44a684f30bd61de446f873713d6008439b8847078e19542358312804300842358877062500862a38471118e0c4409584850fae0a1a00fc21b129a25040a188df12a20b341f187d30fea070c1b8401d89de00740d384b107c6115c09587f512821eac3d481431182082c295401d859a0f8c09587f5128200f43d4825f028623040b1400f800e005c4a28005000605e4004800b0e7a34640008ca317a22d641f0800d0046204400981a515ca032c2eb89f9001d006e0cf83c8802300140018007002e05e44a281df0012002c39e835b0032005420987791a3200046518bd116b20f8400680231022004c0d28ae50196175c4fc800f00e2069c00b894d1666212449f80af08ce09c400d83e907d61f3c3c680110c66110a00dc1a7127e02bc4a6825f028612bc4eb8079105e21ec3098032801f069c00281790006251400b807315ae17e40c38a0301bd002e4a28071002e069c00e800b129a077c00f8007000a25140d380170006003c120801d168e) (ReplayFast.packedGroup 0 0x12962544002800702f2005c00180011946))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041000048000000880000000000008000000084000000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041000048000000880000000000008000000084000000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041000048000000880000000000008000000084000000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 86, 91, 123, 175, 179, 207, 210, 228, 234, 250] 0x400041000048000000880000000000008000000084000000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
