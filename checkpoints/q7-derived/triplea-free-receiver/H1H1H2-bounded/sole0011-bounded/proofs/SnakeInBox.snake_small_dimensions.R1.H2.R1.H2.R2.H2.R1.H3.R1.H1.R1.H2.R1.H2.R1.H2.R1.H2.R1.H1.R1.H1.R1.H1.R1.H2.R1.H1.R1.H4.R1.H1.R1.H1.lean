import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1aa33462885)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe2043f877) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1021fc3c877)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ba3346588d)) (.fork (leaf 0x1de1fc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a22442883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762dc59833) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc958b240)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 7 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1131c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17626c4581b) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021fc3e879) (leaf 0x105603404))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c236464899)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc257d23c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1e43b857) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229451885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x18e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb7567236)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1021e420839)) (.fork (leaf 0x1d62b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13e2644b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd0599244)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1d21e434829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4988b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd216428849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x78070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x19623c45883) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb45612c0)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x15229c14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10c15f) (leaf 0xccd92242)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3a05406805)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x11d633270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc5d84306)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15224444885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba15429815) (leaf 0x11c808)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2b45582d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2644b887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23d46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1ec3783f) (leaf 0x130830))) (.fork (.fork (leaf 0xb212423845) (leaf 0x19231444885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x43)) (.fork (leaf 0x16e2a453887) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623c4688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11a804)) (.fork (leaf 0x17a2d459835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xcb58f240)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x14621c42883) (leaf 0x106605408))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1e2304588a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10a20c02803)) (.fork (leaf 0x1d22c4548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222443885) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a2d2)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x19231c24847)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd1d9c336)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17627c4d81b) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1f21e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x7e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xb65652c8)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225442815) (leaf 0x124641274))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1d636c6584b)) (.fork (leaf 0x10a16d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda17426845) (leaf 0x119882)) (.fork (leaf 0x1762d459833) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22a444829) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xc7d8830e)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x42004)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13222442809) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1ca38c32863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1181f7)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd45a1246)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13225444885)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b45686d)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1fc3782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2d459895) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1a624c29813)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f23846c899)) (.fork (leaf 0x1f22043c859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x19a2b446885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f2fc)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e238468891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14e25c47887) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xb8569236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xa213424845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd159b244)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1151c5)) (.fork (leaf 0xf61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1762744d81b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19216424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23646b899)) (.fork (leaf 0x1f22043c875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf3)) (.fork (leaf 0x16e29c51887) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc057923a)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c629c51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x10c611420))) (.fork (.fork (leaf 0xa213424811) (leaf 0xb55632c4)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf21a41c829)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a885) (leaf 0x13a844))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1c237c6e8db)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x11e21c07807)) (.fork (leaf 0x1622a444829) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8630a)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444885) (leaf 0x13583a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbad6e238)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x123896)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1aa31442845)) (.fork (leaf 0xd219424829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23244c889)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe57523a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a2944a885) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb3d60234)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x720d414825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2644a885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10815f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c42883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1e22c454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x9211404805)) (.fork (leaf 0x1d22a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13e23c4380f) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15226444887) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19a32c2684b)) (.fork (leaf 0x17a2b45588d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13e2644b817) (leaf 0x128649276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x104e02262))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23646a899)) (.fork (leaf 0x1f21e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x15a24446885) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1f43a835) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x12e23c44887) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151dd)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf21dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1141f5)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x122814)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1181cb)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ea354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19226448889) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fe2043f87b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd4da2246)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ca33462885)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc74879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1e23b46686d)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbcd722e2)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1fc3784f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a29442883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x16e2cc51893) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3e841) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c236464859)) (.fork (leaf 0x1f22043c869) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1131a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a27446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762ac5182b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13225c49887) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1131c5)) (.fork (leaf 0xde1b435863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce39471863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b4548a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x73)) (.fork (leaf 0x15e29c51827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xbfd7823a)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23c474869)) (.fork (leaf 0x3105209411021441004) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d622c2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x820e418829)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a2644a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1f43684d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10f1fb)) (.fork (leaf 0x13a2544681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x14624c42883) (leaf 0x132834))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688cd)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x6a0940a805)) (.fork (leaf 0x15229444829) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6585308)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ca2a452885) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19224444885) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c888)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45588d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c43817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x123816)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb214424847) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f22043c877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19623c4688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a25446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11a884)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a25449885) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xcbd90240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea394718a5)) (.fork (leaf 0x10e21441803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822c454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5209404805)) (.fork (leaf 0x1622a453829) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc458123c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19222443885) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb956b2d4)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1d43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf21a42c849)) (.fork (leaf 0x1622b45588d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x127e48276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd259d244)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x19231c43847)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17626c4988b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1822f4588ad)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42c839) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e80c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11e22443883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0xb6d662ca)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf21d41c835)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1111f5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x10c16d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb0559232)) (.fork (leaf 0x16a2cc51893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4c018)) (.fork (leaf 0x1ca2b452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbbd70238)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1181df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ce38c33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd45a1340)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19a31442845)) (.fork (leaf 0xd219c24829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d474879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15229444885)) (.fork (leaf 0x1da2b44682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x60040)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1da394668ad)) (.fork (leaf 0x117189) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13225449885) (leaf 0x139842))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xcad8e240)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x11719b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f43c841) (leaf 0x106605262))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23846c859)) (.fork (leaf 0x1f22043c839) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15a2344280d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc3d8023c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e238468851)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13222443885) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb85692d0)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xca12422805) (leaf 0xda19426845)) (.fork (leaf 0x1622b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c49817) (leaf 0x13b846))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d434839) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x7c078)) (.fork (leaf 0x16e29c51827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a23445885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10c159) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a464869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb5d642c6)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xce595242)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10616d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0x108609264))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x119802)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd212414809)) (.fork (leaf 0x1d22c454829) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba354698c5)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0xbb56f238)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x112a23)) (.fork (leaf 0x16e2644b817) (leaf 0x12964b494))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd3da0246)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a424829) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453827) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbed7623a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c629451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4561234)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3846e89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x720dc14827)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1b63346584b)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x14622c42883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11221404805)) (.fork (leaf 0x1d22a453829) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x340580a012223044010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13224444885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba56d2d8)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2644b887) (leaf 0x128649490))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e244)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xf61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1622b454891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a839) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc1d7c23c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131e9)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b886)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x15a2ac4582b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1161f5)) (.fork (leaf 0x1aa2744a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x14a22442883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1762dc598a3) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x54028)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1922a44c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbc571238)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1021f43c875)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd4da2342)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c63840198032081e62f8c6c8033077c00cc01918b5077e62681df83be313a00cc019040f0814103c01b040f3124103cc4b040f30cc103cc35040f081c109cbe70427300c109c20b042730ac107cc19041f2b2460d420b98123052103cc35040f30cc103cbdd040f2b1c5ef401b840a006e00d8bec840b0814103c20d17ad0816102820784122f1a102c1d5040b081c5db401981ba00620eac0dd03ab08145d240dd81ba07561088b9081bb075406ec02101bb080c06ecb7b01bb2df406ecb7101bb2dcc06ecb6301bb2d3c06ecb4901bb2abc5a540198032037610280dd840e037600d80dd841a037610480dd9862037660480dd982a037661780dd9836037660c80dd974a03765db80dd978e03765eb80dd97da037660180dd97ce03765f480dd97ba03765ef80dd97aa03765e280dd976a03765d180dd973603765ce80dd81ba082e3148a7c8037006c105c20d17b1006e00d820b84122f2200dc2070037006c5dc4207840a081e1078ba8840b0814103c211172508160ea820584162e020eac02103ab081c5b2402196ba00860ea8b5e80330064010cc09182d00660108019841e006600d8019841a00661048019842200661038019980a0066603801997e600665fa8019840a00665c98019975200665dc8019979200665ec801997d600665f6801997be00665eb8019978e00665db8019974a00665c880198032084e5b2821396f6084e5b982138bf629ea00ccb5d003300645af420584160816103820596fe08165c0820596e608165b2820581fe2d7a010c20500430834010c2090043006c010c20f00430844010c20b0043081c010c20300432fbc010cbf100432f74010cbd900432f24010cbb900432e9c010cba900432e6c010cb9300432dfc010cb8100432dc4010cb6700430084109cb49169d083e108820f841e2e52108cb89042307645c54205841a08161028bda841b2f34106c003179d08161048205840a2f2a104cbbd0413076c5df4205803608161028bba8037084c00dc20f00372eac00dcbad00372e6c00dcb9500372e2400dc01b17150816102820984262eba102c209040b08145cc4209841a08261048b86841b0844106c20d16dd084610a821184222d6a10acf51042b3d3c5a34213840a084e1078b96840b0824102c20517090826106820984122db2106c211041b08345ac42119e9e08467a68b44841f0814107c20b170508161048205840a2daa104c20d041308245ab420d9e9a08367a58b4284170814105c20716d108161048205840a2d52104cf4b04133d245a04207840a081e1018b52840b3d24102cf47167d080e7a382039e8a2cf20fbc1f71e15080678481f795263c1a005c00b1ba507d60058dd083e7002c6e741f1801637320f7c00b1b9507b66e4800b9512371a004c00900172bf400541eb801207ae57d800a800f0024003caf900150016002800795ea001a0f4c00503d32bcc00341e5800a0796578800683c700240f1cacb0015000e0028003958a001a000c00100072b0c00141e180020786560800283bf00040efcabf0005076e00081db957a000a0ecc00103b32ae400141d58002075655a800283a72a540e9ca8b154d072654981c995122a920e3ca8b038f2a5455141c5951207165498aa0838325b400541bb92d6002a0d9c969001506b64b3800a8357258c00541a992c2002a0d1c93b0015067e49b800a832f24d400541939262002a0c1c92f00150606494800a82f7248c0054177923e002a0bac00b02eb24740044173801605ce48d800882e3002c0b8c919001105ae005816b922e00220b2c00b02cb2454004415b8016056e4898008829b22dc003414b916a001a0a4c8b1000d051e4578006828b22b400341439112001a0a0c887000d04fe4418006827b21f4003413b90f6001a09ac879000d04ce43b8006825b001c096c86d000904ae42a80028253214400141258e2a000a090c7110005047e3878002823b1964005411b8cae002a08cc6550015045e329800a822b194400541138c9a002a088c64b0015043e3228002821b190c001410b8b76001a084c5b1000d041e2c88002820b163c00140ff8aba000a07ec55b000503ee210800881f3107400440f788320022075c4170011039e20a800881c7104c00440e187fe002206fc3fd0011036e1fd800881a70fe400440d187ee0022067c3f3001103361f8800881970fac00440c987d2002205cc3e7001102de1f28008816b0f8c00440b187be0022057c009015f0f7400540ad801202b61ed800a81530024054c3d90015029e00480a787ae002a052c009014b0f5400540a38012028e1e9800a81430e9c002409b874a001204cc3a30009025e1d0800481230e64002408f871a0012046c3890009022e1c2800481130e0c002408787020012042c37f0009020e1be800481030dec002407f86ea001203ec373000901ee1b6800480f30dac0024077800a01de1b1800680eb0d3c000407386920002038c1c500010196090800880c3047c004405d823a002202dc11b0011016608c800880af045c0044055822a0022029c113001101460888008809f043c004403f8122001201ec08f000900ee04680048073021400240378106001201ac081000900ce000803380f2000a018c001006301cc001401f8002007e0388002803b0154000401b80a6000200cc03d0001) (q (ReplayFast.packedGroup 6 0x10a65388429964a29da211c9b7152110864248a8e883f29c454d43f78c0a29ea155c2ab07ed1076431890488371c9c20dc72305a910663c58a82882f02f420bc0c30389105654b8415914a10561878a1088272604208c85f136d00f6542803d850e00f601e828a82bf057c208c15103910ffe4c283fd89e22a62155c2ab07fb1f2454243fb951e0fee0a283fb829621321fcc60307f301341fcc58315190ab645e82ad91ca2422153c2a7055b0ab41fcca8707ef1f4454143f592120fd609f890487e7055c1f9c15d15390fc653c83f18ab20fc6584855087ab0f541f8c9f315050fbe4de83ef963a26d21f6c98507db1c844d943eb94fa0fae03480ee84a32a0c128c1fd04a10fa654883e987360fa64da83e9936e0fa649f83e792ea074a1f2c85f07cb219c1f1c33f151d0f864dd83e1965a26da0b6c16d03910f7e53d83df8afe0f7e455860287bb26141eec43107bb0eac4d943db87b20f6e2668a9a87b328bc1ecca9907b3131c54243d794262a5a1eac30f07ab11b454b403594f200d601a83d58076009a07ac0f514f90f4e3068a7a87a300d41e8c03b07a308b453d43c995060f2612783c98e720f260fe8a84878b283454b43bf87360efe1c482f0849f093c54143bb92b20eee4a883b9895a2a5a1d9c72f07671cd41d8c28915090ce619c8a98875b0ef41d6c3b7075b24141d5c85f151d0ea62ba86ba857b113c15ec2bd152d0e9e16f833e874b015c0e4429f95360a7e14f83a588c60b321d1c0f703910e8654b83a1929e2832076c0ed14f90e7e2938a9886af0d5c4da4317862e2a321cec527059d0e6e4c9839b9316074a1ccc9050733241c1ccc8c90733239c0e3424d849a2a0a18ac68306290e5e2cc83978b3e2a7a1cac30f072b27941caca83072b0a44125438d95320e36291838d897a0e2e27a838b95de13ca1c4c995071326440e9438792a20e1e4a98189831229fa125c24b15050da64a8836986d229fa10ec21d152d08ce5478233951a08ce3fb823286ff0dfc740437d86fa3b5a1c2c37f1d050e0e1bf8e8487030df476c437f9cf60dfe0f48e7c86fb3b4c1bec1eb1da90dee54c837b898a13ca1a8c3511d310de61a88e9a86ef0d4474e4375800e0fba129c25315050dce46b837395320dce1dc8a8e86e307941b8c44b06f10dbe433836f90c60c7e18f8a8c8317062c53f436d939e0dae2768a98863b0c74546431b86362a321b4c95106d3254c0c541938586064e506819383260da64a381d286cf2a6c1b3c08106cf021428d436589e62a621b1c9cf06c313bc54c435f962a1c221a9ca8f06a72a441a9c98106a703dc21a41698d1a05a60b48a8286a33a4c1a8c0051d290d3e53f834f8aea0d3e33086c4869b10441a6c95914fd0d2e5088a96869323a40e3434794fe0d1e093834782a20642090ca9b024329d4090ca73024304841a3c12b153d0d0e5398a9a8683018c1a0c05f15390cee4528a108673112c276414d95360536537814d829a29d219bc0d303910cd64a38a90866726d4548432991c2071a192ca83064b1cc4192c6970f150c860e383218e660c862f28788862b1a2c0e943138da60c4e36e81d286232384188c8c112150c3e4f6830f93ce0c3e541830f88ea2a6a186ca91061b255c186c86313650c2e2bf86ba861319dc184c66303a50c1e25f8307945e2a6a0cac195060f06640e442fb94f60bee2f282fb8b921822178c51d15350bb60f581c885cf2a44173c99305cf24fc4dd404d94f60136022804d809a0b9e53c82d98baa180a166c51b15350b2e54182cb8d060b2e398878a8593218c164c86705932a34164c38f05930bec15f42c590c60b1610c82c5871e2a32161ca11152d0afe1908a8c857b273c54042bb9e863d4a000c0011ca90ae60008e52856f000472842b38002393a105c20b1a0d0aa61058d04854b082c68142a38416340214ec20b19fd0a6e1058cfc803300646484207840e31ea147c20718f109fe1038c7684e3081c63a426f840e31ca0efc1df18b109b60ef8c5684d7077c62a426783be314a132c1df18a1006e00d8c4684c7006c6224205840a30a212dc205184d07560ea8bfe84b307545fe4217842e2f8a12bc21717c108361068bd2848708345e8420984122f0a11fc2091781037606e8bb28427084c5d0423d84262e7a108c211171d08ee1088b8c804300845b1423980422d82101c20316a108de1018b4e846b3d1459d423395120bc209dc13b046722f40e3422f920a08be483822f827608be59a81c6845b15d4116c581005f00bc53c422b8e5e08ae39c822984a22a0a113c7bb15010896148825084472a44111c863136906460c88a7e844315dc53c421f952e08764f28a0e84371a1410dc68f03a50866546821990be08664338219951e086616f8316842b2a4410ac85f042b26044d940019c9200060008e4a841733e4105c1e119f5006e102801b985a006e00d820a840b0754102c2050429006e102801b8036300a0eac21703ab07545f2420583aa08161028be8842f2f7410bcbdf013f027c10bca7d042f174c53d409f813e085e53c82178bb229ea10acc01042b302460941d583aa08561068bd483ab075410ac2091789075606e81d583aa2ed206ec21301bb03745d142139736084e5ce806b80d6084e2d58a7c80d701ac109c5a714f100661038019803231f2103cc6f040f) (ReplayFast.packedGroup 6 0xaae155838485530aa41bf44cb9cda1442155ce6b0a250aa673484ca83db36c40f642a58a36140a151c51d0a290a762908516853714f429c426f8a7e0aaa132c53304cb35e429d42579aa21502105c20b0a09090e154852e847f0a94298423d8546151a11dc29d0a9108e6266823999c60a6a10bcc6104dd083661b826481bb037410b42098412095a06ec0dd0419082611c824281bb03741044239847e08e65d88239847a08e65ba823a846b08e411ac2351699167e4518a8c8b3b0af454c43f987f229ea1ccc3110731064e0c98a9685330a5c14c45998afe29ea209c41315210e761ce8a8689271e9c540433b86762a5a10cc863043100a60148a7887b3124c54b43d587b20f521f7c3ef1521024e0018092851b0a345424287850e2a12124c249150516564de8a9086330c6454644ab89562a5a2c9ca6f153500ae0158a78804f009c53c418f831e29fa0c6c18d14fd061e0c38a7e8b231e14541458f941e2a5a2c6ca15152d162e3ae8a808b131e3454145878f162a0a2c2c7871505160e00288ba8a33146454d4285850a2a122b9c84b151d15c6003892c8aa3154453c42d785ae2a1a16ac2d5150d15ae3618a7e896b12d454b44b389662a5a2b4ca0d152d0b3e1678a8685a70b4c54344f589ea2a622b2c6bd14fd158e3628a7e8ac31aec53f455f8d7e29fa2acc55914f103c60788a7c8abb180c53d40f381e629f21a2c345151d03be0778a7c8ab7182453d402d805a29e2012c02514f1155e4dc8a9083b7076c2d741ad90462a320d1c1ad034515562bc8a7a8aa72a5c2a9c9cb0aa7251c1eb454f908e2a3a1edc52307b7149c1edca9b07b72a5c1edc9e1141d0c1e1ed8307860e2a122a6ca910a9b1c842a6c4db0a9b0fbc2a6c97b0735136e54884db9366136e26d89b68a97079444044e7932e139e4cc8a9e88ff2a4423fc86308ff25544d941a38346139a200ca7f08030c54361430f861e11fa0f0c1eb0801072e0f081ca867f01ac19fc5a5067d00860108b76899b13346864549899a343a2a3c4cd1a2115166b38d6a8a87359c6b645419ace35a229fcd8f1b2514f66c78d948a77363c6c842ab8556368a29cc2ab1b4914ce1558da08997132c73a44c989923a92263c4c71d9d13062608ede897f12fc773428b85163c4223cc4791e3114c62668d128a5f133468a452d9ace35ba295cd671ae114a66b38d728a43363c6cb451d9b1e366228dcd8f1b35145e1558da68a2b0aac6d44513899639da288c4cb1cf1143e2648ea68a1b1324754450b898e3b42284c4c11dc1141e25f8ee88a0b133468b4503855636aa257c4af1e59006e00d8c8c8a030a2c78944ff88f23c6a00cc01919550c2e1858a7e88cb1b84232c6d503a50c3e232830f861e2a5a27eca9709fb22945084441887a110622081c88513105c14444b189622a5a27dc8a114f50bd617a8a9089f326cc54844f394fe13ce33783a889e315ec278c56d153d13be39089b289db068c276c11903a508961128a8289d3119c25b429985220a6614c84e9953613a654184e993ca29ca273c11503a5139618a86c489c31cc43ae44db92960e6a1eac3d509b7141c53b44d58a0a135654d84d58542114a1d4c3a914fd134e42f84d3951e134e03484ce89a31414268ca9b09a30f54268c2a114e5133e42f84cf87ca133e16f8a8e865719c4195c65f07350c8e39683238e520b52150c2a106471f8c5414263952e098e1348263881e12aa11bc7271521081e191820786562a72101c0c70389077e6048c108033006400dc2070037006c0efcc5f18d5008601081df8406077e11a81df9672077e59b81df846e077e5a481df95522d2a00dc1df0037006c131c25b04c7306c131cc1904c7098c267cc33099f2b2461a44cd9522133668584cd8e4e3422155c4cd05572a14155c2ab099f2a1c267cd9f099f0a646ce44cd899a133e54d84cf9b3e133e3ee8d9c8557367c155c2ab1b3913366cf84cd854e3672265ce6f0997079473844c99532132626484cb94fa132e74f84cb877a3a82264cea109930dcc74f44c79d96131e0038ecc89833b74260ca9109830bd476d44bf9dc612fe0048ee4895f12bc25fca85097f2a6425fcf29097f0c1c79344af9e5212be1ed8f2685170a2c54c44799e2a11e678b847988f211fe1ea8a9a88f311e423fc47f152d12b615e84ec805300ac014cab10051129e0b184a782b22a72252cdd5094b1fdc6eb44a38cce1aea250c9e5069512560af8188892712d4249cadd095512463c48a8285a30b445434489800a071a240c735090307f4541447f9e2a11fe2328f1688f73ce479d44799e2a11e61878f1685173c34145c2bd1e1d054e1458a84829f054c0a7c14f15390c061808a9c82cf05540b3c167039111de2118475962e26f2216c42d039111ce548847392a2114222ac455153511c65f984718bee2fd2237cc9308df1a3464a446d952211b617a845088bb2a7c22ec68908bb15b4362445b8a9e29e222cc29708b30a4422cc29908b32a6c22cca8308ab279422744539536114e1ea844e869b254453f42fd86320bf655682be85eb254c17ac34d152d084e17a821385fa2a72108c211042511464dd8a90889f29d454d444d9baa11364038dd6888b379c222cde9088b0be4222c30515390f861f08a90810f021c12744338bca10ce2fa81c6885f29dc54d44299536))) (q (q (ReplayFast.packedGroup 6 0x50c11745d9999217662328cc6892b2aac24ac1370929175e5b885d7808e2dca2e9cd190ba7120468d45bf9c3a16fe70d85bf8b7e174e41785d38bc2174e2f581c68b7f38742dfce1b0b7f16fc2e9c82d153d174677a85d187123bca2e5c2f50b97253c2e5c18d0b9701345464161992a05860b08c92831b061c0c6cacf03190c0617b830181a2072a171c45705c70b8c1ba42f785ee0c022bbc5d50aef15dc2ae432991ce0ca22e3c55b015702cc055c0ab038904ae42c812b920e04ae09589be82db05a40b6406d951e01b603681128b8b2a5c2e2c9cb0b8b25341e241db8b42076e43081da8b87166c2e1c3130e11170660d85c1818a30622dfce1d0b7f20d470d43039bd20c0e1818de6874f242c1d3cb31120d044e1d38a8e8223044c088c1110b0d058e0b184508b7b253c10f4117822e16422ddc9e50921159618a8564835b2a340d6c577035b1fd40d6457394fe15ce4aa830a8acf116c2b3c5730acf15442b3c5670b77041c54f45b988d20ee22dbc97303a516d654b85b591560e822d9c2e10aa1023e0478252880f1034203c4070391129e77a84a793363bca0b1cb33066505661cd8422829f053c0acc4a70391018e0318159829e05660e4815982c605660ac8340803b00742d9c00d153916c670e85b1905e386a2aacdfb0aab37dc2aac5ad0aab384c2aace0f0aab38ac2aace270aab14cc296c5310a5b3984296ce5f0a5b16bc296c5450a5b3afc29e419f9522067e49f819f88a2067e0cf858e8a0b12f4282ca9b0a0b0e6c227450194fe14060c6850195aa064227fc04514f108861108a8c808f011c27fc55514f112fe04a84bf813a07120a0c907028305041174393872612fe4538a9688fb381c71244799c0e387a223cddb1bd909966ed8df283e309940f8420984ca082221dcd390a09095e69c8256847308e468f427184e233321e7ccb319990e161388cd284df32cc6694217990a3262106cc85193d037606e821683df083410b41ed897e07b60f681ef83de09be137823b88fa08ee23c823b888e08ee11d8383887609c61e78267870a099e1c1826784e203760ef82668043008406e4259804209620eac02103a9133601085b2897f008429641ed804207b20f7c02103dd09be010826e88fb00842804479804213fa223c021099908ee010823a8877008425f43cf804211e21c2c02107090e0e010838284e3008413842678042099a108c0210421077e01081de86bb00842d842af855e10ea1adc3cf06b90bce223835a840b11f417941d583aa08122d9c1d5184516c60ea85b284b309642d842118422307a06ec0dd183d16ce1088c248b63037461241df81ba077a257c4af1e6915062a08f3483ef3be40fb453f9df614fa2a3cef90a7d0de61bc8ef08a7b14f4778435186a2151a29dc53b0a8d16be1a88eb6800338c400045399c6214e22d6ce2f0a7116ae6ff8e168b5337f470b452b9bfe3862005c00b1bc914462958de4854b1444152451b8a22146a287c50f0a35169e6978d48899734bc6a5420b99be082a1c0ccdf0995006600c8cc484db0064661425b84b609b2102c205070108461088c0c81bb037460645a39e6e3cea11acb49046915265a5823485172d24145454396960a2a1bbc3771ddd0aae15585428a8f0aac75c454585563aca154c2a91d5d150e1548eb481bb03745fc41d581ba0752108c0dd042112be79284ae8a833c8c25741f79e0a07da29fcf0303ed0806780820086f33b141bc453d9d860de21a8ce6506a114ee73183508003391c00045399c8a000215cce43057114ce72082b8856f38fc15b45319c7a0ada159ce3b056514be71c82b28a5b14b46f741ed83da3772296c1ed1bb1002e6e2800a8a57370c00541f59b8207d2294cdbf03e907ce6de81f28a4336ec0f941f19b7207c228ecdb703e107be28e81ee841336cc0f741ed841207b228ec2091b690a966c682a48a37362c15242a39b120a8a28bcd8705450a766c2829c8a2b360c14e429b9b020a6a289cd7f053509be289826e84cb35ec137420984120992289c2091af914466b285288a1f358c294450d9ac214aa285cd5f0a5514266ae852c8a0f356c29645059ab2150a281cd570a851406280854484af354c2a242098412095a280cd550413082469b44ff9a7608261048d1c899b0824690420b99ea082a265ccf70415090e6798242899333c4121423f99de08fa263cced047d08f6675823c898333a411e423b898208ea11ccce50475082610482388983339c104c209199512fe6678209841232c223cccb50413082464b4385993608261048c8287070824643428f98d20a3a13fcc6704fd09c61c18270842f318c13842098412085a1c1c20918c909b6621826c87033104136426b987e09aa1bfcc3d04d5099e1bf8266841b30e41334209841208321bfcc3b0413082460e41df841230820eac1d503bd096612c81de8413302c104c20917ed08461048bfa8043008410842bb9e7e0aea1becf41057508d659b823485172ce411a41f783ee13fa100c20108f107de0fb850084030804145437986f2141a1bbc377097d0de61bc850886ef0ddc260437986f20e021bbc37706f90de6764850a86ef3b1c263435186a21432155c2ab0a1d0aa615484c886a30dfc1bb42ab85560de2154c2a906a10dfe1bf8e9085570aac74742a985523a321bfc4cb0705) (ReplayFast.packedGroup 6 0x14f2368cc950da3185464941098aba042608483f68ba734642e9cd1b0ba7174c368c73915091b3666486cd998e1b2e36d86cb834e2a122c4ca830b131624365cb250b091b2623484b28d8b10c41b546c39d7e1b0e29f86c39d7a0dda336c16d1925180e4318a908913179c24445fd88c20ee2244c5f90913122405545dd90c62a422c0c867152110b6213842c821304242c045d78212175e43185818bba241a19bc057066d15de17a857789320f122aac57714f50cbe336832f8bae0cba296c5d70a5b19b429643858bae0e1633685548707175c1c1c66d0c050aae2eb82ab8cda17f20f6c66d055504e609c81ed8b0207b211dc1390477160411d42678b02099e09c8382841704e4105c58104cd006600c820a870300641c040218b02008212cc58104b108462c0821083bf16040ef435d8b020d72147c581051f04e41c2420d8272083206ec58101b907560ea828e899b1604266453b8cda14ea1a8c66d06a10de62eb8378842f04e410b453d8bae14f21bbc5d706ed15163368544855319b415442718b0209c609c82708d8304e464446bf8272322a00dc01b194d1af6024856089170c3c245c48b0b1d1aee54886bb92a2085210dc3150437086c11242bd857a1aee18383648d6f216c48646b5952e1ad644a86b593d60b0a357c0690d5f0edc076433781f20cda355c9870ae1173653d85cd8b9a1aae2ba855c8637023418d412f94f604be09786ab95021aae2bb8a788d2f387434bc8331c351a4e486869388421a4e0a186938296071a16cca7b05b315d416c467d8a5e19f615984798c9a11e2318c30707f909b602881c884b72a5c12dc26304b70e44349420f813e083e035820f8c6203ba00cc01b003309b400cccaf003332b400cc019041f324c107cad1192907562c081d583aa083e61a820f9866083e107825a8c9b38cc326c64d1c6919b6743866d8cda19f6546867d87263a22336ce870cdb228c74445d79dda175e33f8eea8037006c09cc66d027329e409cc5d7027329fc09ccc81027304e463f466d990219b633e8c7e8baf31fc2ebc66d1901160653d858196e616065b885818bae16062c08a7e8033329400c425b899a096a323cc950c8f1a5c64946058c0a191e3238a8c8d5315fc2ae466994fe19a62ba86698cd215820c7c18f0d532adc0c846a594be241a351c9e30b1d13f64f284fc8d432bac259469f95321a7e183869f876e0ff234ecbf30d3b02ac5fa434f862a0d3a089c113151d1a4e1c781c485d33754174c2e91bad1a4616f8a7885130a24542411380d2044a347ca990d1f0edc1b5440d8fbe2a7a1bac40d06e91a361e7823886bb30241ae46898b021a262ba868594f21a1616f80248d03086c2b5461b876a07122c6c58d0c37297c1f74591953616462c8861a87b72a441edc52707b72a5c1edc93f07b5070e03781c28cff261454844d5860e1352153c3b7151d0a8615382a088cb1194142467b89a62a32335c30706c1190e23482288817102c32146658392199617b83188cc3149454d465d92121976595890a8c1b1834541465b83420a1a32cc44105e1193e211864f94ae24222dcc4030b7116be20185af88be0ee2197cdfb065f384c197c539065f1884197cebb065f37dc197c64f065f383c197ce1d065f386c197ce2d065f0cbc2d7c5330b5f07242d7ce610b5f0c0c2d746579202195e2c98657861e195e50283b88c9f3aec32741998332054a32ac2e10ae1194e6f4865395d2379a177cdd505df0bbc6eb45f385220b4a2d7cdf10b5f16bc2f9ce0b0be714f42f9ce290be51826289860999a2182630485028ca3348c69e46098c1234f21e3c46103890f0675583c19d5a0f061e383c187820712327c6210aa911de23b8a908c9b3874326caed1c3511d6548847582ea11d64c5847588ea136a325c3291211192654d864983a619261cd864993de113a323cdd50c8f1ffc6eb43198632191e572831a8c8b3874322ce1b0c8b0cc4322c3271539190e20281c889cb139453f4641928619064a581d28c7b325431ec21b19250bfe6f482ff85fe379a29bc28b0a6f14dc11a463981f2072231bc403039118d653f86358ac618d62b0863592960c522afc5630abf2c5c2af463387361142317ce1d0c5f0cbc70d45878faa161e4f285868c5734f4315462d843618b6004816c8c57140c315c5130a3914b6132852d9c2214b6716852d8a6614b6223852d9c1a14b6714852c8c5307a40e34627927e1652312c93f0c4b27a41eb46219d5618864788eac8c3f03ac1a2461d928a163a30dc329068518664f0858c85430a8454d46158d3a1852196ce1d065b0cb470d4617992a185e0b38c928c2b1a5c0e9461382321562308cef50c231104779460f913e1072306c2911509182e30b860b8c26071a304c4c11a4516462c886098216161a303c5470a8117f654785fd9c6a17f62fe86059baa18161708dd6833733240cdc19b198d180e54686039c06180e16d86039c26180e6ea86039c5617f66ef85fd8a6617f66fb85fd9cc217f670785fd8b5e17f671385fd8a7a17ce29885f39d7e17ce72f8544845708ac2f9c251150917c653e85f1882e03ca091c1310247048c2f8c15f0be3101c0c445ed813e15721bac2dd06e917ae45283ac85fb0bf454645e386520e9a2f0c3291215177e2c0855c81070c74041c083062d172e4a885ca8bbb)) (q (ReplayFast.packedGroup 6 0x80e6fd82039c26080e53f820386a2080e28982038a3a080e6ef82039bee080e70782039c5a080e00082038702080e6f882038c9a080e705820286a30bbc1a8451f95ee147a1c0c1d50703006c1c0c01907031dfc1c0c2e907030bbc1c0c5a7070333641c0c4c9070334ac1c0cd450703146c1c0c511070316a41c0ccaf0703328c1c0ccbb070333541c0c4c70703349c1c0cd41070314341c0c517070314a41c0cde3070337e41c0ce13070314e41c0ca7f070308341c0ccb7070333441c0c4c10703348c1c0cd3d070314241c0c515070314841c0cde1070337d41c0ce0f070338b41c0c533070301041c0ce5f070314c41c0ce290703382c1c0cdf10703377c1c0c51d0703144c1a8c50306a310ec1a8cd4d06a308e41a8c16106a3085c1e7431986322a3200cc01b00330e0400cc01906a30d445424019803600661c080198032174e0cd8ce08037075400dc01b0ba732842e9c5d30cf32a0c33cc6790f47058465645d383aa174e00d85d39942174e33c84a588de32ba177c5d315010ba625282e9951a0ba617782e985d22a3a1c0ccd9070105d60ba87a382d61e8e53f87a3862a157a3d0c18d0f430d1c20541d598be0752328c2590ca30dfc328c26b0ca330cc328c5c1004111363bf844d950211362e9844d9a661136668844d847e1136693844d9a821136283844d8a2a1136290844d9bc211361c2844d9bbe113628e844d8a2611361e7844d8a06113611e865087ef29ec1fbc1c707ef10cc1fbc89307ed0ba622682e985d229e2179c2f306b11e7e016879d807607123cbc76b0ab51e5654b8795913e0f123c3c78715211e4e3988588802f152400bc0170a851e3e755878f86923ab2062c0c501dd188e3118a848f1b118425a478b898e1e2e11f878999c21e260cd8cd08ca737ec329ce130ca73854329ce010ca7194c6fa478784d21e1e53d878786162a02369c5450da70aa4369cebf0da51da623082cc8ebf1da43afc75f06851e1627d83f68d8b1b1454c478188621a3a084c4fb02110c2e53f830b92aa0c2e390830b8cce0c2a32cc6591535080e71382039c46080e15c8203856e080a3bfce590eff160472b477d85ea1df620785688ef70c3c3bdc9e507711dde18783428ec7103c3b1c76315211dd654b877592a208723b9ca7f0ee7061c3b9ca910ee7103c3b1c86315191d76187875d85ea1d7650184b28c3f29f430fc1010c3f02ec07843e38c3e0f8a3adc25d0eb709a43adc21f15051d666f887598a621d667088e268d031a0453f4757897a13d23aac2f50eab281c25545f38be62a1a304ca850c1335d4304c3510c111bfe58a858a8d0b105c3424337950a0cde54d83378dfe0cde25e8337866e0bc2342c4c507610e961d2825289ff13fc3424751869224322c6c58d120d1d2e3a0874b919a1d2642f89048e8725440b14741914a29ea0d7ca85035f1bfc0d7c4bd035f06bc1fe473f95061cfe114873f82be1cfe0b6856a8e6b00bc39acaad004d1cb633f83fc869b2a5c1a6c3c5069b01341a6424f9506093e2e3824e8e5729fc395c0450e1d185630a81668e53011454645798af21ca62ea83d28e4f2a44393c9930e4f0e6c393c5b70e4f251c27c471f952e1c7e20783b88c0f022c20b437395360dce2d18373894e181a180c37306030c0453e471d81be062a38dca7b0e3710cc2ad47178bde1c5e2f483968c2b002430a4125824a2a7a07dc28d01f703ec1d841979c06065e3298e00830713e40c1c1830845046654881198232065e1cd819783a6065e0cb84508e2b19fc347471394fe1c4e2b087138ae61afa388ca9b0e232a0c388c4910e230c94388c4330e230e6c0a6470f881e061a386ca7f0e1b1584385c2370e171ca41674455897a1152383ca9b0e0f139c383ca9f0e0f23ac2c946bf8d122a3229fc94f09f10dde1bb853e8037006c6604679803632fa0eac1d50d7d0ef633c8a8086030ef454c412381c20c02031c12314fd017e02f80628df31be45484495892a29fa0cfc19f152d00ae0158a788dc71b8c54b460584d21812357c6af14f9161e2c38a828b5f16bc54b45778b3a15da0c7c18f14fd06360c68a7e82c7058c54845378a6e29e2381c48102a51c064e68701913a1c064a8870193ca285a37fca850dff0a5c37fc4bd02a5157e2af8a7e8dfb25442b445b792f216da37cc85f0df3136c37cc9790df325cc37cc39b0df319040b146f59c161bd670686f58dea380a1a4c8e50691129617784a5894a2a3a27ec4fd152d1bd670086f58ca6111a379ca830de710cc2c242039cbe010208bca83022f279408bc1170b7502fe05f82028de30b7419f46ef85721bbe02086ef9cbe1bae29886eb856e1bae3268e228dcf081421b46e583420bb2371c9e30dc722541a545bb8b762a0a36ec00303891b6e65b86db99721b6e65686db82c2085a069c0df01a7034c17846d9914a29ea1bdca9906f70ebc1bd40f594fa03d607680f581ea1b661da8416810b12ac042c08509650bb62ec82ed8d9a0bb2346c5130d1b0a6c346cd770d1b095c346c3510d191b4e75e86c186ee3bda00aca79002b152400ac0150a8509fe13f86c08127004c049435199920d4636d8cc680833984020c35100831514369402b808200ae006802a8daf224436bc899038d181654b860584ba1816541860589fa29ea177c2ef0c0b181453c46d39d7e) (ReplayFast.packedGroup 6 0x2403ec667080100be300802f8ea21462013c2d3004f10dc013c5d5004f027c013c02f004f0724013c02700b70d9402dc0b507f9009e54c802781b2009e1d78027876a009e07480278bd6009e54b80278892009e27a80278172009e05b80278162009e013805b810a016e0e2805b807e016e1d88492805f0754017cc5f005f3cc4017ca99005f173c017cc35005f2a1c017c2d3005f3024017c471005f0964017c37f005f09fc017cca3005f0aec017c5c9005f176c017c85f005f192c017c47b005f1e3c017cebb005f0b54017cdaf005f1754017ca79005f027c017c1e3005f01f4017c3b7005f0364017c3af005f0ed4017c0e9005f38cc017cc19005f0084017c1ef005f0834017ccbd005f2604017c5eb005f2a5c017cf1f005f1504017c0d7005f0bd4017c0a7005f3534017c233005f1744017cefd005f151c017c33d005f049c017c389005f016c017ca79005f049c017ca9b005f13ec017c6b7005f0d24017c2cd005f1184017c1c5005f004c017c02f077f009c1dfc047077f1fdc1dfc3fb07ed0e2653c8389824e0e260c2838989260e26017838980ca0ec219ec01b067b006419ec2ef067b0ba419eccdb067b078c19eca7f067b32b419ec30b067b11bc19ec943067b190419eccb7067b380c19ec217067b176419ec697067b335c19ec26f067b0f3c19ec243067b08fc19ec23d067b34ac19ecd27067b348c19ec4cb067b351c19ecd43067b142c19ec507067b0a9419ec2a3067b144419ec529067b378c19ec5ab067b124c19ecd77089908ce17a823394f208ce4a58233929208ce119833d94fe016e546805b808a016e017805b80b6062a06bc98101af078c06bc5c901af176c06bc85f01af192c06bca9b01af08dc06bc5d501af29e406bc09f01af035c19ec33d0713049c1c4c55707130e241dfc3bf086b146421ac461086b0d2421ac1c5086b243421ac013086b228421ac729005d0cf654d833d8baa0cf653c833d8bb60cf62e4833d813e0cf653f833d8cce0cf6119833d8ac20cf6116833d8c020cf6009833d921a0cf60e2833d86921da206bc98101af29e406bc67701af1aac06bc7f301af201406bca8d01af08cc06bc0d7067b0114012423380a208ce249828680fb0b4c03ec43700fb0b5403ec36500fb01f41fe40d794fe035e53c80d782ca035e33880d78ae2035e31a80d78ae6035e40280d7951a035e024802480fb1cb403ec5d500fb027c03ec43900fb06f403ec7a700f9029e54b80a79536029e23180a7853e029e1dc80a78692029e454890c80fb029c03eca7900fb08cc03ec05d00fb019403ec28700fb035c03e4233814e08ce53c8233876208ce0a9823381ae08ce030807d804e01f6017807d955a01f619e807d80fa08ce21a82338dce08ca21cc0cb0873124c1adc1c906b301441acc05302a506e629181b98a4e06e627e8a9a80eb07a403ac6b500eb112c20b4023950e008e548802382fa008e0eb80238372008e11b8023813e008e077802381e6008e143802380d6008e163802394f6008e1b2802387fe008e1fe80238baa008e2e480238bb6008e065802386be008e53c80238392008e36a80238dc2008e1f58023804601d60f5807583a601d65478075886a01d621b807590be01d621c8075827601d61ad8075912601d635a80758bc601d654d807588be01d61788075859a01d632c807580ea0d6606883598aae0d661ac865b92920c7221bc85f086f29ec21bc5c9086f176c21bc64b086f29ec21bca9b086f1d2421bc741086f228421bc8a9086f16bc54642058892081622f820583920816249805f8cb62a12006ca7f001b29e4006c067001b01d4006c0e3001b0d04006c05f001b10d4006c18b001b10dc006c40f001b102c006c205001b00343dcc23300511ede54d87b789261ede54287b787621ede14387b7834e1ede02e87b78daa1ede37087b783921ede32087b788be1ede32c85568f6b0edc1f5479d81ae1e7604b879d8f3a00ba3cfca790f3f0ca43cfc5e30f3f241c3cfca8f0f3f08643cfc2c50f3f0b7c3cfc3910f3d1d663bf87599bf61d666fb87599c2a1d6671587598a661d66000875980821d661c287599cbe1d660cb87588f67118c114408f82be023a348c69106391ebe54687af9c061ebe18182028f5b05340e343e792f60f9a047c08f04511eae44f83a08f533aec3d4c6210cf119b63368c948f4b226c19447a39c1619e63bf86788cfb11f433e46ef83aa1bbe62f86ef85de1bbe17486ef8efe1bbe65086ef99761bbe66a86ef898e1bbe69386ef9a821bbe28386ef84b21bbe1bf86ef84fe1bbe64e86ef996e1bbe66886ef89821bbe69186ef9a7a1bbe28186ef853a1bbe29086ef9bc21bbe54286ef9aee1bbe2e086ef8a261bbe01086ef8a3a1bbe0f786ef9bbe1bbe10b86ef9bee1bbe1e786ef9c1e1bbe11c86ef9c5a1bbe12b86ef80021bbe10486ef84ca1bbe70586799c521bba2e9ca850ba702f41d8445d88ba29fa1c0c47107031a74541420383aa080e00c82038036080e177820385d2080e3bf820399b2080e26482039a56080e6a282038996080e28d82038a22080e65782039946080e65d820399aa080e26382039a4e080e6a082038a1a080e28b82038a52080e6f182038b56080e1068203996e080e66882038982080e69182039a7a080e28482038a2a080e29082039bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x17e397805f859a017e18786f2803b0c0400ec365003b2a6400ec59d003b172400ec13b003b01cc00ec6b5003b112c00ec8bd003b176c00ec3f7003b224c00ec5e3003b0ff400ec1e9003b016c00ec72d003b217c00ec237003b040400ec103003b175400ec5cf003b027c00ec557003b007402fc05f014f01d4053c4931509017e180805f841e017e1af805f8f4e017e54d805f950a017e143805f80be029e0d380a7840a1962052c301014b124c052ca85014b105c052c20f014b1edc1af401d9536007653c801d83a20076033801d839a00760db801d94fe0076077801d845a00761e8801d838a007604b801d8a320076221801d803a1102039c5c900e7176c039c13b00e7224c039c5e300e70c04039c36500e71674039c85f00e72a0c039c3a700e70504039c34900e70a7c161403594f200d60e8803580ce00d60db803594fe00d6077803592aa00d64a88035951a00d654b8035889600d614f80358f3a00d604b8035955a00d601a81c4804f2a1c013c85f004f0b54013c02f004f01cc013c753004d022e6fd808b8a561d6203ec8a100fb22a403ec263151901ce54b80738b9201ce2ed80738c9601ce54d8073846e01ce5418073814e01ce2318073853e01ce17a8073869201ce4868073914201ce45480738c0201ce54680738e3e01ce2b080738cce29fa013c027005f1d043a44027804e00be004802f8baa00be2e4802f8bb600be2e7802f986a00be0178073950e01ce16a807385a601ce11b807390be01ce039807d83a201f6670807d81f201f6368807d9dfa01f617a807d8c9601f654d807d815e01f6052807d8c2201f6798807d953201f615d807d88f601f6604807d9b5e01f654b807d9e3e01f6053807d8a8201f66a6807d8a8e01f603e808b86ca022e1fe808b8896022e07b808b81c6022e28c808b85e2022e1a4808b8116035e48680d79126035e0e380d7800a035e0e280d78f4e00f203eca9700fb1b3403ec2f500fb2a6403ec47100fb172403ec5db00fb217c03ec64b00fb1e3c03ecebb00fb173c03ecc3500fb175403ec3af00fb0ed403ec07d01af0d2406bc90d01af228406bc8a901af224c06bce0301af0ee406bc1c701af022c06bc5b101af071406bcd3301af005406b407d953201f61da807d875e01f207cc2d301f32a1c07cc85f01f33bf407cc2f501f3192c07cca9b01f302bc07cc0a501f3184407ccf3101f32a6407cc2bb01f311ec07ccc0901f336bc07cc94b01f3252407cc33501f332bc07cce0301f32a5c07ccf1f01f3029c07cc54101f3353407cc54701f303e4119c36504670ff4119c44b046703dc119c0e30467124c119c51904670bc4119ca850467181c14340f9803203e60ea80f9803603e617780f998be03e617480f98d9a03e666c80f9899203e669580f988e203e612c80f986fe03e613f80f9994603e665d80f999aa03e626380f99a4e03e66a380f9899603e628580f9854a03e628880f9952e03e654c80f98f1e03e675d80f9876e03e606c80f9875e03e61da80f99c6603e660c80f9804203e60f780f9841a03e665b80f999a203e626080f99a4603e66a180f98a0e03e615180f98a5203e66f180f98b5603e603e80f9869203e648680f9915203e644980f9877203e60e380f9811603e62d880f9838a03e624980f9802a03e66bb80f98416113203eca9b00fb0b3403ec51900fb118403ec0f900fb071403ec03d092501ce17a80738b9201ce2ed80738c9601ce53f8073929601ce3208073862a01ce4a880738cbe01ce3988073814e01ce27280738bf601ce30080738b0a01ce4868073861e01ce1a482cc805f1724017c5db005f0b4c017ca87005f217c017c64b005f2a6c017c027005f02bc017c0a5005f1844017c009005f3cc4017ca99005f11c4017c2bb005f11ec017c78f005f3aec017cc09005f0b54017c237005f0404017c103005f36bc017c5cf005f30d4017c5d5005f29e4017c09f005f00bc039cce100e72604039c6cd00e701f4039c51900e70bc4039c34900e7022c039c90d00e71d04039c8a900e7224c039c60100e72a5c039cf1f00e7071c039c54100e70014039c5b100e701cc119c8a10467118c119c6d104672a34119ce0304673534119c0b50467098c119cefd0467112c119c547046734cc119c1c504670054119c0d704670ff4119c0f704671e9c01e40d78032035e00d80d783aa035e3bf80d798be035e17480d785de035e12c80d786fe035e13f80d79946035e64e80d7997a035e66a80d7898e035e69380d79a82035e28380d783be035e0f780d7842e035e65c80d799a2035e26080d79a46035e69e80d78a06035e14e80d78a42035e6f080d799b2035e26480d79a56035e6a380d78996035e28580d7854a035e28880d78546035e29480d79bc6035e2d580d7876e035e06c80d79c66035e60c80d7870a035e13880d79bbe035e11c80d78a3a035e12b829a816b128c53f4073952e01ce11b80738cee01ce35580738fe601ce4028073951a01ce2b0807384c601ce0228073881e01ce2258073862e01ce249807380e602d654280b5879602d620b80b5879a02d63da82f280fb02bc03ec0a500fb08dc03ec4410aad00be2e4802f8bb600be42f802f8c9600be54d802f846e00be0e8802f94fe00be03e802f92f200be338802f8aae00be2b0802f887a00ba03eca7f00fb) (ReplayFast.packedGroup 6 0xdde12b837784120dde053837784ca0dde19a83779c520dde298837782960dde2a283779d7e0dde1bb83bf9d7a0efe15483bf83fe0efe33e83bf855a0efe09c83bf9bd20efe6f383bf860a0efa265ce0b0f51008e54280239536008e25e8023859a008e28c802388be008a251c51d09470814251cdf70929008e23080228023083c008c4c1002308f4008cce10023066c1e7400f94f2003e2a1800f8a92003e007801180222a7224ac265092b384424ac335017f38b405f4017802e29e205fc0010cf1019e60c8067817e019e033862880bf017c541434181da0d06079834181760d02226c057089b01640a944478a5e07fa221c50708871424221cd4f088734f4221c46f0887083c221c217088709bc26042f38a42069a05fcc1b017f02fc60c408b995e022e53f808b99a2022e260808b841e022e69e808b8a12022e1a8808b8a2a022e289808b8a42022e28e808b834e022e102808a814f0bcc053c265014f065c053ce11014d0efe66483bf998e0efe0d283be887b1304107443794fe10de1308494886b00840f743fb99920fee3728cc687ef00841fac1ef04050f465f983d18bf22fd21e6c463079b09841dc43cb8a3a08121dfc19d15390e26699838984b20e261bf838984fe0e260ea838999760e260ed8389993a0e2665b838999ae0e261218389836e0e266a2838980320e262858389854a0e261388389950a0e266bb83898b820e260cd83898a2e0e2601083898a520e260f7838982ea0e2610b83898b560ba21c2c06718310e0e1e7823886e31cd453c433d85ea13e202fc1c700bf10cc19e400d801a017e2ed805f8b92017e3d8805f8f4e017e543805f950a017e14b805f80be2a6a19ec9f109210ba6174844c85df0bbc304433585d21bd213fcc5f04fd01063bf8040865f0bbc34643158efe0cba179c2e905e71dfc29642e58efe0e0a155c77f055504e6177813998be04e6174813884770bbc11dcc5f0475099e62f82668417317c105428f98be0a3a06ecc5f01b907be62f81ee80170ba400542ad85d2111a14fc77f0a750996174826484e30ba4288423985de08e200cc01904e30bbc2d3423385de08ce00c84ca841f0bbc691420585d2377a0ffc77f1cb9006e00d8cd883ab075465141db8036336a0e6c2ef1a4d06de1778d2a834f0ba46f0417585d2378a0a5c77f1cbd04ee3bf8e6081f3075465040d79dfa0dca057ce0f015f37c4053ce2d0f45029609380a5826e0722006c00d014b1724052c5db014b017c052ca9b014b2a64052c4bd014b1e9c54240978722025a03ac38f0f1901ce35084b080cf306c033c5c10c4500363d8800d950e00362e4800d90be00360068067952e019e452806780ce01ce0398075828201d616180758b3a0d92039c5c900e7176c039c05f00e72a6c039c5231531019e3d88067801a019e54b8067914a019e42f8067950e019e2ed80678b92019e18080678c96019e48780679536019e1a480679532019e2918067859a019e3a98414801b1ec4006ca87001b0034033c5db00cf1724033c26900cf29fc033c06700e7199c039ca8700e7097c039ca8300e709a4039cae100e7217c039c05f00e701d4039c2cd00e7121c039c36500e70c04039c0e900e701cc1684075855a01d61a48075838e01d6449890680cf1ec4033ca8700cf0034033cae100cf2a64033c85f00cf173c033c5db00cf1724033c09f00cf017c033c06700eb01d4052c0ef014b0d94052c44b014b105c052c4931509025e172837080eb172403ac5db00eb1ec403aca8700eb003403ac26900eb097c03aca8300eb1d3403ac85f00eb2a6403aca7f00eb0c0403ac3b700eb0eb403ac90900eb0fd403ac60100eb071c03ac55f00eb05d403ac14b00eb238c03ac8df00eb1a1c03ac68b00eb16dc03ac42100eb1bdc03ac1db00eb166c22e407390be01ce3258073846e01ce53f8073921201ce4828073869201ce30080738a3201ce31a8073932201ce4b9847680cf2a6c033c1e900cf1184033c1c700cf0ab4166405f90be017e325805f827600d644985e2804f2fcc01040238892008e2258023882e008e0e280238762008e143802383fe18e200ec08d05f900363d8800d801a007600e8023950e008e2ed80238b92008e09d80239532008e44980238a46008e2f18a9a803b2a1c00ec5db003b172400ec85f003b00bc00ec64b003b198454b400d950e00362ea800d8b9e00362ed800d8b92003604f800d85a6003616a800d846e003642f800d804e0036180800d917a003609d800d87fa0036396800d80b6003654c800d86ca00360f4800d912600362ce800d8bc60036039800d87ee003635a800d8896003600e800d806a0036052800d94fe0036023800d801a008e03a80238f4e2a12006c301001b0d94006ca99001b112c006ca9b001b1674006ca87001b0b4c006c05b001b0ff4006c2d5001b08dc006c101001b083c006c35f001b017c006c00d00470bc4011c20500471b2c011c493050d003604f800d8b9e0036077800d953200362ea800d94f200363da800d950e003653f800d839e0036071800d801a008e09380238926008a02fca9b00bf0b3402fc51900bf038c10240358b3a00d635a8035889600d60f4803594f200d60e8803580ce00d60db8035806a017e53f805f81de017e1e8805f8d5a017e03a805f838a017e542805f812e)) (q (ReplayFast.packedGroup 6 0x1d04040c7b50103149c040c3b701031724040c26901031ec4040c2d5010308dc040c08101132a34044c40f01130114044c09701131e9c0444081801a020654780818b9202064a780818102031643180c58b3a031638a84f881431ec45434089950a022620b808983d20226162822e8103253c040c86300c3050450b40238e062a12007c549001f003c011c5271531003e3a6800f8a92003e78f800f8baa003e53c800f801a003e547800f8576003e54c800f9e62003e1db800f9812003e548800f801e008e36280238862008e225802387fa008e01180618636018654680619c06018626980619dfa0186656806194fe01860068061951e018604f80618b9e01862ea806194f201863da8061814201861c080618bb601862e480618f1e018675d80618e9a018671a8061986a01863d880618f4e018638280618df601866d78061950a018620b8061897a01860f48061953601861b98061838e0186325806189b60186117806188ea01860a3806182d6018630080618c6a018631e80619c3a01866a7838880471ec4175400f8b92003e2ed800f8baa003e53c800f8b9e003e61a800f801a003e2a4800f8e9a003e699800f951e003e04f800f9532003e357800f8f6a003e548800f8f1e003e604800f9d76003e081800f8202003e1db800f9e62003e00c800f80d2003e71a800f99c2003e3d8800f8f4e003e6d7800f950a003e6bb800f8b82003e062800f8186003e266800f86fe003e13f800f83aa003e011800f94fe003e656800f8616003e390800f9976003e546800f9c06003e0ed800f812e003e264800f8702003e20b800f836e003e010800f83d2003e17f800f9a8a003e0f7800f838e003e28d800f841a003e138800f996e003e2d4800f99ae003e263800f839a003e6a0800f8a1a003e221800f8a2e003e28a800f8a52003e290800f82ea003e0d3800f9bf2003e6fa800f9c26003e707800f8a72003e716800f8a66003e030800f801e02063258081845e02060a380818c02020670e80818ac2020671380818a6202060a5808180820206040808984be022654180898c6a02264ba847481032a34040c38f01030aec040cf1f01030eec040c46101ad003e1c7800f995a003e53f800f9aee003e542800f9e62003e54c800f8576003e78f800f9536003e23d800f8112003e1c6800f897a003e230800f8a82003e1e1800f8892003e1fe800f85e2003e77e800f884a003e1a4800f84be003e541800f9a9a003e237800f847a003e00b800f801e020621f81c880c3176c030c5c900c307a4030c1c700c30c2c030ca8d00c30e3c030c5d500c329e4030ca8f00c30b7c030ca7f00c31c84030ca8500c31e3c030cebb00c3027c030ca9900c33cc4030c2bb00c33c7c030ce3500c31604030c4cf00c30f8c030c34500c310ac030cefd00c30204030c14700c33874030ce2700c314c4030c14b00c30104030c37300c30e34030c4bd00c31184030c34900c3125c030c2c900c310e4030c06103910d2653f834987760d262d7834986b61c4a040c5db01031724040c1e90103071c040ca8d01030e3c040ca7f01031754040ca79010302041a4c08906930ca41a4c2bf069315841a4c2f50693252c1a4c01d0693097c1a4ca83069313941a4ca29069320e42c1402380462a6218dca7f06371e1c18dc3230ae50bae13482eb83a20b5215fc6010bc1022654d8089897a1da2040c34901030224040c90b01032424040c60101031604040c56101030bd415f40238a4e008e13480238836008e04f8023951e008e1db8023950a008e0118081881e02062cd8081951a02061ff808189f6020625e80818b4e2a6a011ca85004709a4011c09f004729e4011ca8f00470edc011c3eb0047149c011c0230103169c040c8a9010313ec040c28f010312ac040ca8d0103112c040c2df01030114040c31b082d008e54280238186008e13480238a4e008e54d802385d6008e22580238046020620b8081810217f2175c4bd05d7030c175c0bd05d709a4175c52705d70edc175ca7905d701a4175c09f05d713dc175c4b305d70214175c4ab05d7096c175c42505d7117c175c41705d722a4175ca8d05d70294175c2eb0ba3175c2e8c0250ba3011c3c241098c0604262bf81088b4f0ca42d3ca790b4f2a3c2d3c0690b4f241c2d3c3eb0b4f16042d3c8630b4f1d8c2d3ca8d0b4f0b7c2d3c0450b4f0d142d3c09b0f3d166e3b1833c8b0b12cc2c2c07b077115263d88a868a77035c548452d86c214b657f83fc89132fcc244c48917e900360068a90877f2a141dfc3bf051101861b8806180ca018603081528a33036402e4511914a178a265c20f099718ac10243bf83f607121bbc1a706ef14741bbcdf506ef08141bbce0f06ef37c41bbce2d09950076546801d871e007600e83b8851f22a4147c8a50771099e2a2826785521b0a02ec28700bb01741d8423d81f208f665d823d83b608f612c823d86fe08f613f823d993a08f665b823d99ae08f6121823d836e08f66a2823d8a1608f63c5823d839a08f66a0823d8a0e08f6151823d8a5208f60ba823d851e08f6133823d847a0dde10783779a7a0dde2818377853a0dde2908377834e0dde6fd83779c260dde28983778a3a0dde10283779bee0dde70783779c5a0dde299837782760dde00c8377854a0dde13883778b560dde29c83778472) (ReplayFast.packedGroup 6 0x2604053ca8f014f0edc053c3e7014f38d4053c37d014f3c74053cf31014f14ec053c621014f3aec053c35d014f0bac053c333014f2a34053ce03014f134c053ce13014f29e4053c537014f0004053c2d9014f32bc053ccb7014f3344053c4c1014f083c053cd3d014f140c053c513014f1474053c205014f37dc053c0a70a9308242a4c2570a7308e429cc3cf0a73085c29cc1ef04233024108435d95220d7645284f682633384098c0f9026332ec098ccd50263131c098c1cd02633504098c50702630d74098c37f026309fc098cc9d026332dc098ccd102631304098c20f026334f4098c50302630a74098c5210263069c098c31502630814098c51d02630bbc098c32f02631704098c131042d14be2f4855a89ff23bc48340098012057a27bc9a309ef269427bc6a50b1d139654884e58bba14fa232ca7908cb01a427f4443952e110e49f8618887f2a4421fc527087f2a5c21fc94f087f163c21fc523087f2a6c21fca91087f149c21fca97087f177421fc6a505d510e6548843994fe10e64a88439880210e64ba8439931611ca20fc1050ab1000629c80018002107e3268e2a880b1b5c1a54153952e054e45585bc811f2a0c047c153011f0a24047c0f7011d0f8e2128a8e87872a441e1c8630787252427c43bf99a210f21c4c21914f10e0e548838387360f821bbc26506ef0cd41bbce1106ef38a41bbce2306ef1bac1bbc52f06b7052c1adc1ff0da50d262328708864f35dc193c019064f006c193c4c9064f06dc193cd45064f146c193c271064f2a14193c5c1064f1334193c37f064f09fc193c1d5064f3274193ccbd064f3354193c4c7064f0734193cd41064f1434193c517064f14a4193c175064f16ac193ce35064f32dc193ccd1064f1304193c20f064f34f4193c509064f1454193c521064f069c193cdfb064f384c193c539064f2a3c193c503064f1bbc193c513064f1a74193c51d064f0cb4193ce2b05550c6e2ba831b8c261b1a175c94f05d7218c1f7422f952208be431822e859304142a842bf917a0afe46281c685772a1c15dc7b115010ac654b82b1912a1a8a013c4cd004f0dfc013c27f004f3274013c20d004f324c013c1ef004f08c401342a994be0e9a141c3b5077d030e0618ebc80bf07bc02f424d8a66093615c824d8c9a389a0d0c1a11501069654881a5952e069643181a5929e16320cec19d034b0694126c4450141092e547824b9c6a092e3228758847b325411ec6151925053e70e814f9c36053e317814f8662053e193814e845f250419941cb86fe09fa0d0c00d14f5066601f85d2828310d410b4131842207ba093c4c30331035e53f80d78312035e0c380d78262057a062c7ab152d030e22382a8814309bc050c4c10143083c050cd3d0143140c050c29d01430cbc050c52106ed027e0a38e1c813706840e440898496022656c824c80f70f0403dc0030f1d017e10b805f8706095a01dc5310295003e0f78216801b027c006c5d5001b1724006c5cf001b29e4006c00d001f2a3c007c069001f003c01dca9700771d4c01dc7b100772a1c01dc8a500772a4401dc5b500770b0c01dc3c500772a3401dc2f50077254401dc2df007729fc01dc04500771e9c01dca9900772a1401dc3b700771abc01dc7b50077187c01dc0c1007702f401dc0c30077040c01dc1410077160401dc21900770f8c01dc083007700ec02fc07b038900ee53c803b951a00ee16f803b94fe00ee022803b89fe00ee093803b814a00ee203803b863a00ee17b803b81c200ee068803b839e00ee149803b831200ee0e5803b858200ee1418364801f0034007ca8f001f1754007ca79001f01a4007c00f007700ec02fc2a100bf2a4402fc09f00bf173c02fc0c500bf2a6402fc3b700bf149c02fc6af00bf0ac402fc5c900bf176c02fc08900bf29fc02fc10900bf2a3402fc0a100bf025c02fc7b500bf2a6c02fc32900bf1d1402fc7a700bf2a1402fc29100bf105c02fc05f013707a404dc1490137107c04dc34301370c3c04d40c5852e03163d38a84813729fc04dc32b0137176c04dc5c90137175404dc7210137026c062c8a9018b1804062c3bb0169026e0e3809b800a026e53c809b951e026e16f809b94fe026e04f809b845e026e2c0809b899e026e4d3809b87c6026e04d8560814329fc050ca9b0143176c050c5c90143192c050c2bf01431784050c8a901431c84050c0b501430bd4050c9a70cad022654d80898652022653c8089813e02262d380898112028645480a1914a028627d80a19126028654680a1838e028638f80a182921dda04dca7901370b7c04dc04901371a2404dc02d01371e7c04dc0b90137015431b40898652022632580898bc2022632e80898ec602264548089951a0206022821880c31014052403b8f622a1a007c5d5001f29e4007c00d001f2a3c007c069001f173c007c5c9001f027c007c00f00772a6401dc3b70077028401dc52700771ed401dc74100772a4401dc081007729fc01dc9510077042401dca8d00770b7c01dc0970077018401dc425007710ac01dc3ed0077160401dc66700771c8401dc34500771c4c01dc6bd0077026c01dc02d0077015401dc03b01130724044c1c50113100c164406186da018626780608103003c040c00d01032a3c040ca990103027c040c5cf01031754040ca7901030284040ca910103))) (q (q (ReplayFast.packedGroup 6 0x636102818d9bee063624a818d9c1e0636104818d9c5a0636091823a808335dc020c01900833384020c2bb008329ec020c8a500830f6c020c9cb00831764020c01b00831324020c1b700833514020c51b008309c4020cc3500832a14020c5c100831334020c37f008309fc020c1d500830584020cc9d008332f4020ccd50083131c020c1cd00833504020c50d0083145c020c529008305d4020c4e50083380c020c5ab00832a34020c29100832734020c52300832a6c020c62100833aec020ca910083353c020c50700831454020c5210083069c020cdfb0083384c020c001008301040c6c2f5031b25440c6c9fb031b32bc0c6ccb7031b33440c6c4c1031b083c0c6cd3d031b140c0c6c513031b14740c6c205031b37dc0c6c495031b383c0c6c209031b38b40c6c7a9031b095c0c6ce0b031b08e40c6cdf1031b0f3c0c6cde9031b379c0c6c303031b0bfc0c6c217031b0be40c6c305031b07bc0c6c211031b048c0c6c045031b07840c6c1b3031b38cc0c6c759031b386c0c6c0eb031b13640c6c3af050503ae075818d814a06360c6824d858e09360e7834081d7130c075c0eb06c507866bb81e18036078626481e1836e07866a281e1950a07862e081e1899a07861bf81e184fe07860ea81e1993a078665e81e199aa078626381e1839a07866a081e18a1a078628b81e18a5207860ba81e18a0e078628a81e18a4207860d381e19bf6078670981e18032078628d81e184e207862d581e1813a078660481e189121bba0d9c3b7036701a40d9c61f036709740d9c6af03670fac0d9c2c70367040c0d9c0c103670fcc0c441239c06048e54681239536048e31081239522048e53c81238a6e048e1458123846a048e1cd812383a6048e29a81238826048e19481238556048e217812383663872020c01900833384020c2bb008329ec020c8a500830f6c020c5d90083006c020c4c9008306dc020cd450083146c020c271008330d4020c5c100831334020c37f008309fc020c1d500830584020cc9d008332f4020ccd50083131c020c1cd00833504020c50d0083145c020c529008305d4020c4e50083380c020c5ab0083353c020c50700831454020c5210083069c020cdfb0083384c020c00100832a34020c29100830974020c52300832a6c020c62100833aec020ca9100830684020c2150083122c020c451008313e4020ca8f008338d4020c99b00830e6c020c58100830edc020c1e300830c6c020c0690083044c020c2df00830114020c61f008310ac020c42500830d14020c15f00830724020c40700830894020c30300830784020c083008337d4020ce0f008338b4020c24d00830104091c14b024714c4091ce2702473874091c32d02470cc4091c4bf02471abc091c3eb02470b1c091c103024709e4091431b83c60c6e266831b86fe0c6e13f831b83aa0c6e64e831b997a0c6e66a831b898e0c6e0e6831b9a820c6e283831b8a2a0c6e290831b834e0c6e00c831b80360c6e264831b836e0c6e6a2831b8a360c6e138831b8a1a0c6e28b831b8a520c6e0ba831b8b560c6e310831b9d760c6e53c831b8a6e0c6e18d8559842215660f785598db6156666885598982156610785599a7a156628185598a26156628e8559840a156618a855988561bc2053c161014f2a04053c7a7014f2a14053c5c1014f0aec053ca7b014f2294053c3db014f272c053c5d9014f1eec053cc35014f35dc053c7b1014f36bc053cd33014f0df4053c523014f3c74053cf31014f14ec053c59d014f2a6c053ca91014f3384053c1a1014f19fc053c981014f0f9c053ca8f014f38d4053c3b7014f0d8c053c307014f029c2acc9510ab3253c2acc9fb0ab3268c2acccaf0ab32a342acce030ab3113c2acc5490ab3353c2acc7790ab5152600d8549899215260db85499a8a1526266854986fe152613f854983aa152664e8549997a152666a8549898e15260e685499a82152628685498a2e1526294854982ea152665b854999a215262608549841e152669e85498a12152628a85498a4215260d385499bf6152670985498032152628d854984e215262d5854983c6152631085499d76152628185498a26152628e8549840a15266fb8549862a152624a854986ea15261048549826e152612b85498a6e14e21aec00f079d0c6e00c831b80360c6e264831b836e0c6e6a2831b8a360c6e138831b899a0c6e1bf831b84fe0c6e0ea831b993a0c6e65e831b99aa0c6e263831b839a0c6e6a0831b8a1a0c6e28b831b8a520c6e0ba831b8a0e0c6e28a831b8a420c6e0d3831b9bf60c6e295831b8a6e0c6e108831b83de0c6e36d831b842e0c6e668831b89820c6e107831b9a7a0c6e281831b8a260c6e28e831b840a0c6e6fb831b9c2a0c6e24a831b84120c6e12b831b84720c6e1e7831b863632ba053ca81014f1ec4053cdaf014f1e9c053cd77014f34cc053c019014f3384053c2bb014f29ec053c8a5014f0f6c053c9cb014f1764053c01b014f1324053c1b7014f3514053c51b014f09c4053c7bb014f30d4053ca85014f1704053c4cd014f0dfc053c27f014f0754053c161014f3274053ccbd014f3354053c4c7014f0734053cd41014f1434053c517014f14a4053c175014f148c053ca9b014f2a44053c21f014f353c053c507014f1454053c521014f069c053cdfb014f14ac053c67f014f) (ReplayFast.packedGroup 6 0x1ec400fc7a7003f1d3c00fc7bb003f272c00fc019003f0f6c00fcdaf003f35dc00fcc35003f176400fc01b003f132400fc1b7003f351400fc51b003f09c400fc01f006329fc018ccad00630c2c018c43900632544018c6bb00632a34018ce030063353c018c669006315ac018ca8f006338d4018c50b006329e4018c3b70063145c018c529006305d4018c5ab006300c4019c473006713e4019c98b00670e6c019c4ed0067134c019c63d0067078c019c543006710ac019cc09026100c60348031876e00c654880318cfe00c6267803189ee0fba00fca81003f1ec400fcdaf003f1e9c00fcd77003f34cc00fc019003f338400fc2bb003f29ec00fc8a5003f0f6c00fc9cb003f176400fc01b003f132400fc1b7003f351400fc51b003f09c400fc7bb003f30d400fca85003f170400fc4cd003f0dfc00fc27f003f273400fc747003f1d3c00fc37d003f148c00fcf1d003f3cc400fc53b003f167400fca9b003f188400fcebb003f2a4400fc01f00632a0c018cd4d006311c4018c15300632794018c21d0063142c018ca8d0063380c018c2f500632544018c517006332bc018c529006305d4018c5ab006300c4019c03300830114020c041014f029c075c3b701d701a4075c6af01d703c4075c09d01d73024075c41701d70084075c2ff07e9029e6a680a799c2029e2ec80a783aa029e65d80a799aa029e26380a7839a029e6a080a78a0e029e28a80a78a42029e0d380a78036029e26480a7836e029e6a280a78a16029e28b80a78a52029e0ba80a79506029e31080a79d76029e54880a7951e029e71980a78826029e42f80a78b86029e4c580a7932e029e4cc80a78736029e27f80a78da2029e64e80a7996e029e66880a78982029e10780a79a7a029e28180a78a26029e28e80a7840a029e3ac80a78b62029e37980a78d2a029e08a80a7953e029e2d0835e808335dc020cce10083006c020c4c9008306dc020cd450083142c020c517008314a4020c17500832a14020c5c100831334020c37f008309fc020c1d5008332bc020ccbb00833354020c4c700830734020cd410083141c020c51500831484020c1a7008337ec020ce1300830064020c51b008309c4020c5ab008329ec020c47100830aec020c52300832a6c020c62100833aec020c2c700830b04020cc090083061c020c6ef008304dc11e4033953600ce541803393ca00ce6a68033952200ce53c8033824600ce64a8033992600ce32380338d3600ce34c80338e2200ce1f480338fc200ce432803390b200ce54f8033862600ce2cb835e80631764018cce1006319fc018c97500632604018c3e700631b44018ca8f006338d42a4401f9502007e3dd801f986a007e3d3801f950a007e2e0801f899a007e1bf801f84fe007e15d801f94f6007e452801f87b6007e4e5801f8bb2007e6bb801f8f62007e6d7801f939a007e3a7801f9a66007e1be801f8a46007e78e801f9e62007e29d801f9536007e310801f9d76007e548801f99c2007e0d0801f814e007e272801f951a007e701801f8082007e238801f93ca007e10e801f85ea007e4a8801f995e007e0c6801f803e00c604a8031813a00c66048031804200c60f78031840600c617f8031838a00c6002871a803f010400fca7b003f11c400fc4e5003f2a4400fc5eb003f0aec00fca7b003f229400fc3db003f272c00fc5d9003f2a3400fce03003f007c018ce3300632a14018c5c1006330d4018cd77006300c4019c1ef006730240104031951a00c60228031986a00c62e08031899a00c61bf803184fe00c60b08031993a00c66578031996e00c6701803199c200c615d803194f600c6452803187b600c64e580318bb200c600d8031899200c60db80319a8a00c60ea8031997a00c666a8031898e00c60e680319a8200c628680318a2e00c6294803182ea00c600c80318a3600c613880318a4600c654d80318c4200c675d80318f5e00c61018031811600c66f480319bce00c670d8031860a00c617c80ea803f011400fcc35003f2a1400fc5c1003f133400fc37f003f09fc00fcd77003f0aec00fc523003f2a6c00fc621003f3aec00fcce1003f0edc00fc069003f06cc00fc61f003f00cc00fc01f006300c40f0cc0903c311141fb418d85760636542818d82c206362e0818d986a06366bb818d9b5e063675d818d8a460636604818c82470064091cce102471764091c01b02471324091c1b702473514091c51b024709c4091c4cd02470dfc091c27f02470754091cc9d024732f4091ccd50247131c091c1cd02473504091c50d0247145c091c529024705d4091ce03024716ac091ccb702473344091c4c10247083c091cd3d02471424091c51502471484091c1a7024737ec091ce1302470004091ca9b02471884091c5030247144c091c51d02470814091cdf702471254091ce0f02470824091ce2d0247095c091c1230a71063600c818d99c206362ec818d80360636264818d836e06366a2818d8a360636138818d899a06361bf818d84fe06360ea818d993a063665e818d99aa0636263818d839a06366a0818d8a1a063628b818d8a5206360ba818d9c0606362d5818d996e0636668818d89820636107818d9a7a0636284818d8a2a0636290818d834e06366fd818d9c260636000818d95360636310818d804206360f7818d86a20636289818d8a3a)) (q (ReplayFast.packedGroup 6 0x1066bb804199c2010637480419992010600d8041899201060db80418e42010665780418f76010661a8041950a01062e08041899a01061bf804184fe01060ea80419976010666a8041898e01060e680419a8e010669980419a82010628680418a2e0106294804182ea01064e680418466010628d804184e201061be80418a46010678e80419e62010629d804194f6010653f80418e4a010638c8041914a010654d80418c42010675d8041834201060b08041993a010665b8041887e01062ad80418aba010660480418082020e07f8083951e020e71980838a22020e2df80838bce020e045808397e610d2025c2bb00972a44025c01f00971c8c025cdaf00972a04025c7a7009735dc025cce100971ba4025ccc90097006c025c4c9009706dc025c23300971c84025ccaf00971eec025cc3500972a14025c5c100971334025c37f009709fc025c1d5009732ec025ccd50097131c025c1cd0097351c025c51b009709c4025cd3300973504025c50d0097145c025c529009705d4025c5ab00972734025c9cb00971d1c025c37d0097148c025cf1d00973cc4025c53b009729ec025c8a500972a6c025c62100973aec025c1a100972a0c025cd4d009711c4025c9e50097141c025c51500971484025c1a7009737ec025ce1300973024025c6ef00973254025cc9300971c44025c7710ab5010639180419b5e01066bb804199c2010637480419992010600d8041899201060db8041846601063908041995e010654280418b820106266804186fe010613f804183aa010665d804199aa01062638041839a01066a380418a36010613880419a82010628680418a2e0106294804182ea010670180418b560106546804194fe010653d8041834201060b08041993a010665b804199a201062ad8041981201062608041841e010669e80418a12010628a80418a4201060d380419bf6010670980418082012e4d8804b920e012e019804b91c2012e38d8d4e808335dc020c01b00831324020c1b7008308cc020ca8500831704020c4cd00830dfc020c27f00830754020ccbb00833354020c4c700830734020cd470083146c020c27100833504020c50d0083145c020c529008305d4020ce03008316ac020cc9d008332dc020ccd100831304020c20f008334f4020c50900831454020c5210083069c020cdfb0083384c020c00100832a34020c62100833aec020c21f00830ac4020cd4f008300cc020c50300831bbc020c85f0083144c020cbf300831224020ce3500831474020c5e700830b94020c1c70083027c2f040338c4200ce75d8033920e00ce48280338c7e00ce61a80338dde00ce5f9803397ea00ce2f38033865200ce0f28033918a0c9a018c56714f1007e53d801f8576007e452801f8a46007e54d801f8c42007e75d801f9522007e78e801f99c2007e1be801f8342007e00f803189fa00c622180318dfa00c654180319a9e00c653f8031995e00c60b0803184ba00c607c8031997600c60ed8031899200c60db8031846600c654080318f6200c63d380318f7600c619d8031882a00c606280318ad200c66d780319e6200c654280319aee00c661a8031951a00c6701803185ea00c64a380318a7600c62e08031852200c628780318bb200c6266803184e200c666a803186fe00c6263803184fe00c60e68031993a00c66a38031996e00c6285803199a200c628b8031898200c62948031841e00c60ba80319a8600c62d580318a0e00c628a80318a4200c60d380319bf600c67098031806200ce69980338dfe00ce69e803384a200ce281803382a200ce28980338a3a00ce10280339bee00ce24a8033841200ce12b8033847200ce1e78033842e00ce0f78033842200ce0198041951e010671980418826010642f80418eb20106393804194be010670e804182360106487804190820d7a019ca7b00670aec019c8a50067148c019ca9b00672a44019c0330083104c020c85f00831c9c020ca5f0083046c020c90f008321141af4033876e00ce10280339bf600ce7098033800200ce6fb80339c1e00ce7168033857600ce2918033953600ce3d480339c1600ce6f880339bd200ce6f3803385f200ce17f803394fe00ce31080339d7600ce71a8033855600ce18a80339c3a00ce1968033885600ce16e8033806601060228041897e06ca019ca79006714dc019c1d300670fa4019c1c100671604019c33f06bd00c66bb80319a9e00c66708031950600c60b0803181f200c665d803199aa00c62638031839a00c654280318b8200c6266803186fe00c613f8031993a00c665b803199a200c62608031841e00c66a180318a0e00c628a80318a4200c60d3803183b600c62648031836e00c611980318a1e00c613880319c0600c66a380318a1600c628b80318a5200c60ba80318b5600c615d8031852200c6546803184ba00c62918031953600c631080319d7600c65488031834200c633f8031930200c61f38031951e00c671a803183c600c669980318dfe00c669e80318a9200c639e803184a200c6281803189ae00c60ab803182ba00c62898031876200c628e8031817600c61028031862a00c6125803188ae00c60648031809600c61aa803181060a2200fca7b003f0aec00fc8a5003f148c00fca9b003f2a4400fcf1d003f338400fc37d003f3cc400fc53b003f2a0400fcd33003f) (ReplayFast.packedGroup 6 0x9c4013c4cd004f009c118c1cb04630754118ccb7046307d4118ccd704633514118c26b0463142c118cd410463145c118c507046304c4118c51504630bcc118cdfb046314ac118c21104633344118c43d046334f4118c5030463144c118c3cb046337dc118ce1504631254118c2090463095c118c23904630f3c118c00f0463082c118cc93046308c45f9438783c60e6a117c993045d0e0e070831886ff0bd41bfc58109f10dc61b88a7a86fb189454b43798e2e03c21b9c2f500e90c861908a8286e3156c1b8cb0d07a50d8e2408a8486b72a5c1adc73306b710141adc9eb06b71ccc0e3434f94fe0d3e1a78242819f12ac067c0cf0961046e12883508223046c088c1110e110d5629d837c86a30dcc1be434d88f60df21a3c5a306f90d06548834183a60d061cd8626867f0cc419fc61b06c90cee66a81b6866b32740ea40af9bf202be28a80af8a2602be70980af85e602be1e580af800202be6fa80ae86630ebc198c4bb06c900fe01f837083db11f40f6432d99920cb6663832d8d9a026a193c3dd15210c6e38e81c883471c540d1c981151d046e1cd811b8346046e08d8418862b0e4425b430d871e13a2185cc3503950c1606c830589be0ec217cc947142d0bbe54782ef8552104a15cc3fd0573038c178426584ca0cd215bc44107c10ace03982b389660ace1868a8c818f1334063c259018f306c063cc19018f031c34e4243848629fa14fccd1053f09bc14fc6cd053f185c00741ad835a29e2109c38f0427084c18c407580ea2a5a13fc65908e509b617a826d92a212aa121c6410ac9080e53f82038ac2080e101855e83ff014414640879506021e54b808788d6021e04383b883db052c0f6c1ff03db3afc0f6c1ed03b7111c0edc47903b503ee54280fb88d603ea11fcc35023d03ee23480fb882e03ee07d823f84da0a3210bc3930b3d083675d86ee818738d4061ca8f0187053c061c0e10187389c061cde7018700ec061cdf101871514061ce0b01873afc061ce230187030c3604205853e0de20ffc29f0a79076e15981fe836f076c0db401b803608fa0fac1db047d07560ea8cbc83e7075465d40f981f232ea0f7c1ef0419037606e821683e307c4102413b857204ea0a5c2b7029505d60fa8174834f07cc0d341b7848606da11fc4c9036d073611f81cc84d7131c0e6426184d609fa0d7c523035d04561308114803b007454b420f841e29fa0abc15714fd0bae37e8a9685cb14bc53d42dd85d62a4216bc3cd152d0b1e3da8a7c8583147c17842bb8af229ea158c5230ead011602286bc83bb08dc0ee408981122a0a155c52d153101ce0398a96851716743aa42838dfe2a0213cc3010959094654682519c06094617f80ae849b34f4126ccb7077d087644d81c681530064054c01b01531324054c1b701533514054c51b015309c4054c1d5015332ec054ccd50153131c054c1cd01533504054c50d0153145c054c529015305d4054c50701531454054c5210153069c054cdfb015314ac054ce1301530004054c0a9043b0c0c10ec66d043b37d410ecc9d043b383c10eccb7043b38b410ec7a9043b334410ece0b043b130410ec4cb1be1083e4a5820f8ce61582101c94b0c59078653d81e187a607862ae81e1913610ca0d9c08b07010676709819d8ca6380a0c6c951031b229410f415d93c218720abc7210cd104de299813a826314a40ba412394be165205fce0b017d0486548812190c614fa00fc2bb003f007c090ca970243149c54c411f9aee047e542811f8ca2047e13f811f83aa047e65d811f83b6047e264811f836e047e119811f8a1e047e138811f9c06047e64e811f996e047e66b811f898e047e0e6811f9a8e047e285811f8a2e047e294811f82ea047e2d5811f9a82047e283811f8a2a047e290811f834e047e6fd811f9c26047e000811f8b82047e010811f951a047e310811f9d76047e0f7811f8dde047e10b811f9992047e0ce8cc6822b0d1c08ac7a1022b102c21b40eb87860e0a064ca830193057c064c643039103160408a78803f0aec00fc01f073d02ee37580bb8cfa0d6a053c5f9038d007e00f8a98813f338404fc2ef013f0cbc04fc5c10281022e0f2808397e6020e5fa808387a2020e2f381c680970c4c025c5970e1101064d38428806723bc019c8eb00672a7c019c11f0241007e78e801f94f6007e15d801f99c2007e1be801f8342007e291801f9522007e54d801f914a007e00f8033846e00ce39180338dd200ce38c80338e4a00ce39080339b5e00ce664803394fe00ce6578033803600ce2648033836e00ce1198033950200ce3d380338f7600ce7988033950a00ce6bb8033986a00ce29d80338b8200ce266803386fe00ce13f803383aa00ce65d803399aa00ce2638033839a00ce6a380338a3600ce1388033808200ce27e80338c0a00ce06280338ad200ce54180339a9e00ce54680339c0600ce4d8803382c200ce14880338a1600ce27f803385ae00ce28b8033820200ce08180338a5200ce1a680338ab600ce2ae8033920e00ce604803382ea00ce1c3803381fe00ce47580338b5600ce0ab8033953e00ce0ec8033888a00ce6fc80339c2600ce0198d3280830aec020ca910083148c020ca7b00832a6c020c04100972a0c025c1530097380c0254041857601065488041803e010639180419b5e010654080418f4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce41b14385860e14121bec38b15310d6e06d831c8677003454042b995360ae654c82b989720ae2094c42b151d0496094812483731ac40dcc3bb0373085c2ae403f807200fa0cdc2970995051e0a3819b87ba2a1a0a3ca83028f2a040a3ca99028f149c0a3c523028f2a440a3ca9b028f10d40a3c9e5028f154c0a3c14703371d1c0cdc73303371cc40cdc35b03370df40cdc3290337074c0cdc39b033728a421441479532051e54881479506051e54081478a4e051e29181479536051e4f28147886a051e79881479e3a051e1aa8147878e051e6bb81478996051e0d081478b82051e53d81479812051e1ee814788e2051e452814782a6051e10f81478372051e01081479b5e051e3ba81479c06051e2ce8147995e051e24881478ab6051e6a681479a66051e2658147803e051e0cd81479506051e2e08147899a051e130814788da051e19d81479a8a051e28581478a2e051e098814799aa051e54d81478c42051e54c81478ee2051e2f281478bea051e2198147992a051e1948147993a051e65b8147828e0e1642f838587560e164d38385951e0e162148385886219aa0a3cd33028f00640a3c50f028f09c40a3c5ab028f3aec0a3c90f028f102c0a3c2bf028f051c1c2cc35070b38d41c2ce1d0709124654d84919506124624884e58bca139621984e5865213960a684e5868613964d384e58292243a205c63f12110f1e54183c795020f1e26583c78e5e0f1e3c883c78f320f1e54c83c78a4e0f1e29183c795360f1e21a83c793ca0f1e2dd83c786860f1e47083c7886629ea18dca7f06372a6418dc68f063710ac18dc4250637102c18d433186620f1a270c59d0b15136654084d994f6136600684d98ab6136617d84d987b6241209eca8f027b2a0409eca7b027b003409ec55b027b0bec09ec3db0279135e0a2871a827b2a0409eca7b027b003409ec55b027b0bec09e44cf92a20c9a0a2c905028b051448344cb9502132e3d38a84812f0ed404b44c98f022a62263ca81098f1574263c00d14f5130600683f2832f37dc0cb44a58d6612921cec1d1073b09a41ce44bb93d212ee49f84bb914a163a256c7410ab9129653f84a584d21c3a1d5c3b70755128e33384a38cea128e53f84a394f2128e2078080887710ec54843cd8eca0f32064c269019106be0d78a98886b10d454b422f845e2a42054c0a30151030e05180c2822304441cd40c98e620322159c237056500ce0198a9a8943085c32b433f867e2a6207ac0f514f905c60b8863487d70fac540407d914a01f2198c331153105760ae8a968917128454b4115822a29fa22bc4571501121e1868a8685630ac454c447d8cce2a0223dc667150111e63338a8088db07cc236c4a50669115e00684e088ab1e9c54244478c82111a1a7c259069f072c1a7c261069f0d3c61a435d94fe0d76337835c888f29fc223c721088f199c200400d8b9e00360068a7c88870ca43af444184d21106540844194fe1106337844184be1106541844194f6110600684418aea11061ae84418b1610be3b383d2873f10bc48242c7858e0e7e1db839e81eb03d4220c09d088312fc220c41708830ebc078443b89b610ee37c843b854e134a217c89b0c9504260848a7a871301241c4435d8aea157a126c1ef049b09341ae434f885e0082107ca7f041f15d4107c20f069d10e61c78439881212da036ca8f00db10c4036431f811a0c7a133c5b9152d076e02381db8bbe29fa0a5c47d0297052c0edc1db04cd10de023843785ea10de35c8186886b273421ac899094103f622d80fd81fa1542217cc1b085f182c60c40bf9bf202fe6f880bf9c2602fa0cbce11032f383c0cbc1971be1101654b84058816101636481c88537082414dc29b09450f0e2bf86be824f049c542430d8f622a020b4c2e1062d05560aa816982d229fa0cecdfb03390a063d98a828487100c186417194fe05c632f81718ce2090a0adc15b02e305c4140c1730c91032654180c983c6032639b80c9950a032624080c98986032614880c8828713f454d413f827e050e0a1855a84ef2a4413bc97b078508a6140822984ee08a21fbc9cd065101262ba8049809229e21faca7f07eb09741f743f38b3a0a0a1f7ca7f07df061c1f7c18907df02e40af43eb8cbe13821f4c461051d0f763d88a8087b717d415f413d8a9e04f609e869287a30c041e8c3b707a30eac48443cd95360f3653d83cd8eda0f363b783cd8ab60f363d28342870f2a6c1c3c731070f1ccc1c3c39b0f590e1600782e885b70b6c18b420388da080e1c3840682830c1c22a40c79812031e53d80c78a06031e21d80c79a9e031e11c80c788e2031e0a083ce81173024045ca7b01171334045c0c701170964045c385011502ae54180ab87a602ae05582038492080e0af82028493094c124c48704910efe10084ae812f027404b439f812e105a04dc6cb01350e4e53d839391421aa2013cc35004d0d76281835d88760d766a7835d84720d76237835c84631e5c1a5405f8036017e6a2805f8a16017e28b805f83e6017e66a805f84d6017e6a0805f8a0e017e28a805f82ea017e00c805f8a1e017e005805f85e6017e6fd805f8a56017e0f7805f996e017e668805f887a017e69e805f8a06017e289805f8796017e6fb805f8eb2017e70a805f892a017e34b805f8412017e368805e804f0064013c50f004f) (ReplayFast.packedGroup 6 0xf040efc2ff03bf00840efccd503bf145c0efc5a903bf003c0efc24d03bf09ac0efc13103bf0f3c0efc32f03bf35040efcdf903bf08e40efc3cb03bf141c0efce1303bf095c0efcdf103bf14540efc6ef03bf08240efce0b03bf0bcc0efc2ad03bf065c0efce2d03bf38a40efc13b03bf3bf40a541958892065654d8195897a065614b81959502065653d8195801a065601c8195832a077e1f981df8926008a0e6c42f0ac506e613581b98f1207320dac4bf08c906c654381b18a4a06c60cd82d4814f179c0534199950206660068a7a82e30a840b8c19b0c91058e65b81639972058e657816388de003a069ca7b01a700341c940cd9532033611d80cd950a033654080cd801a03363dd80cd94fa033606680d383fa034e0fd80d387e603461bd81c4819b2a14066c685049d028e00c80a38a1e028e07c80a383ea028e6a280a38a16028e28b80a38016028e2d480a384b2028e0ef80a384c2028e64e80a3996e028e66b80a384d6028e6a080a38a0e028e28a80a382ea028e6fc80a39c26028e00080a2815b27542a540a38142028e00780a381ba028e2e08c328123156c048c3db120901d653f8075831601d602380758676157201cca9100732a6401cc0ad0073028c01cca9b0073184401cc45f0073149401cc1eb007308ec01cca8500730a5c01cc4bd00730bc401cc0d30073196401cc0cd0073034401ccc93007300e403ac16300eb024403aca7f00eb01d40b8c4b302e316140b8c3b902e30d9c0b8c17103332a3c0ccc19903632a040d8c217036303440d8c0cd036302b40d8c0a303630adc0d8c42303632a340d8c581036329ec0d8c2d9036300340d8c5df0d21066654c8199950206665428199897a066633f819987fa06661db81998f7629f20b8c21702e329fc0b8ca8502e312f40b8c45f02e3217c0b8c17103331cb40ccc301120905c642f8171950205c65428171897a05c62ab817194f605c60068171837205c6270817186c605c614481718f7629f2048ca9b01231494048c23b01232a14048c297012307ac048c45f012302b4048c0a301231844048ca9101232a64048c4bd01231964048c2f101230334048c0d10123034c048cc93012300e4048c163012302440b8c4b302e316140b8c3b902e30d9c0b8ca8102e31eec0b8ca7d02e30a240b8ca7b02e312040b8c00d07e5058e11b81638fde0b52048ca9b01231494048ca99012312f4048c09102c713d40b1c38d02c719fc0b1c411151d024624e8091950202463a0809194f60246006809187f2024616e80918826024618c8a8e80eb2a6c03ac23b00eb2a1403ac29700eb149403ac1eb00eb117c03ac0ad00eb028c03ac61100eb2a4403aca9900eb12f403ac65900eb0bc403ac0cd00eb034403ac0d300eb324c03ac03900eb0c8c03ac95100eb01d4048c49d01232544048c2f101230344048c0cd0123028c048c0ad01231964048ca99012309fc048c16301230ccc048c67f01232a3c048c5810123218c048c3fd01230bf4048c3b7012329e4048ca7d012329ec048c28f0b9901d627a80758cfe114201cca9900732a6c01cca85007312f401cc525007309a401cca81007329fc01cc03900eb127c03ac95100eb13d403ac36500eb19fc03ac7bb00eb1c8403aca7d00eb0eac2ab4039981200e653d803984be00e6541803988e200e612c80399a6600e600c80399aee00e66a680398a1e00e61348039995a00e607c80398f0e00e6701803994fe00e654080399bce00e677e8039953600e62928039950a00e614b8039953200e625e8039859a00e67988039869a00e678f80398a8200e62a38039807201d66708075861a01d63dd80758e4201d60fa80759b5e01d653e8075986a01d66a2807584e201d62e08075839601d628580758b5201d60108075993a01d628b8075801e01d665b8075826201d61378075802201d666b80759bf201d60e680759a8601d669e80759c2601d628380758a0601d600080758a2a01d604f807585e601d61e580759be201d60cb80759c1601d671680759c5201d609d80759d7601d605f807583da01d67568075855a01d6476807591e601d6104807584ae01d611c8075879e01d66648075998e01d636f80758d9e01d6370807589e205c201cca8100731e1c01cca8d0073097c01cca83007309a401cca7f00732a6401cca85007312f401cc525007301d401cc03901230aac048c67f012310c4048ca8f0123217c23b4039812200e203ac7bb14f900e653d8039953200e65428039897a00e614b8039875600e61da8039876e00e65478039853600e62ce803989ea00e625a803980ea00e610b8039838a00e61448039833200e601e8039807206c60da81b1836208b611684c6853729ec14dca810537003414dc3eb053716dc23b423b8f4e2a020eac01b03ab13340eac1cb03ab00840eac1ef03ab075411dccd5047709ac11dcd470477082c11dccb90477334411dc43d0477350c11dc50d0477145c11dc131047708cc11dc51b047709c411dc3cf047708e411dcd3f0477142411dc51504770bcc11dcdfb047714ac11dc19d0477093411dc29b0477082c11dc3cf047708e411dc257047708ec1e3c46f1a9d0dc61de837186e20f1e1e983c7878e2a3225cc30f0973118c16144a5950e12960e882d488170a4419043c7808e1292169c19b05a50e2e18682d286c7)) (q (ReplayFast.packedGroup 6 0x70610781c186ba07062ba81c1928607064a581c188ea070634381c187a6070602581c190b2070643281c18bd21172022ca8d008b052c022c38f008b0944022c351008b3c7c022c4a9008b2544022c3ed008b011410c414b829629f20caca91032b09a40caca7f032b1c840caca81032b199c0cac03d032b29ec0cac00d032b1e1c0caca8d032b097c0caca83032b16740cac49b032b125c0cac3f3032b0fac0cac441032b07340cac38909b502861db80a188de028607c80a184b202860e580a1993a02862e080a1804202860b180a199ae02860db80a1837202866a380a18032028600780a184de028600880a19a86028628680a1854a028613880a18a0e028615180a1826202862d580a19a7a028628180a1853a028617980a1833a028600080a19d76028679880a18d1e02861fe80a18892028624f80a18926028625e80a19e3e02861aa80a181420656377819586060cb20c0c139030329f40c0c3b703031e1c0c0ce030303097c0c0ca83030309a40c0ca7f030311bc0c0ccad030303e40c0cc35030330240c0ca7b030311c40c0c2590303072c0c0cc9d0303132c0c0c5c1030300840c0c1630303335c0c0c1b7030306e40c0cd47030334cc0c0c0190303003c0c0c26f030300440c0cd43030314340c0c2a5030309c40c0cd4d0303141c0c0c2a3030304c40c0c5ab030334f40c0c50303030a740c0c2f3030306740c0c00103033aec0c0c52703032a440c0cf31030300f40c0c62103032a040c0ca8d030310c40c0c4c903030ff40c0c59d0303127c0c0c4bd030313140c0c44103033c7c0c0c355030329e40c0c7a7030335dc0c0c51303030f2c0c0cdf7030309440a5c4bf058d04e63dd8a8081370bec2f0407b885201ee227807b92021e5a01ec4cb007b2a6c01ec527007b0a5c01ec4bd007b065401ec03d00f700e403dc36500f70ac403dc42d00f701ec04dc3dd013706f404dc2d1013708ec28c407b950201ee3dd8a7c807b2a0401ec269007b29fc01ec667007b065401eca9b007b0a5c01ecebb007b29ec01ec00d007b34cc01ec787007b380c01eca8d007b302401ec25f007b353401eca83007b149c01ec039007b0e3401ec2b1007b2a3c01ece33007b0c3401ec1df007b162c01eca91002b38cc00acdaf002b29fc00ac46f002b32b400ac0f9002b338400ac1f5002b351400ac50b002b08ec00acd77002b145c00ac131002b1eec00acc35002b11c400ac259002b072c00acc9d002b29f400ac5c1002b008400ac163002b335c00ac1b9002b003c00ac26f002b004400acd43002b141c00ac515002b0bcc00ac19d002b34f400ac503002b027c00ac3cb002b065c00ace2d002b04dc00ac019002b0a9400ac271002b16ac00ac001002b2a6c00ac4bd002b0d9400ac3b5002b19fc00aca8f002b0c0400ac667002b0d3400ac721002b217c00ac6bb002b005401ec6ed007b026c01ec421007b153c01ec03d00f7070403dc18100f70cfc03dc3730801005653f80158e420056237801588e200560108015801e00566708015995a0056664801586be00561e780158472005612b80158412005613280159c52005603d80158b4a005600a81ec80f73cc403dca7f00f71c8403dc6bb00f73c7c03dc54100f73bf403dcce100f711bc03dc47100f732b403dc54700f73bd403dcef300f7264403dc20f00f7005403d409b8daa026a03dca7f00f71c8403dc66700f71aec03dcf1f00f7150403dcefd00f7151c03dcef500f73bcc03dc99100f718d403dc57b00f7265403dc13900f7052c03dc5c300f7275403d413994fe04e639081399dfa04e635d81399e3e04e62a08139829604e62a381399d5604e675681399dea04e6779813991e604e64768139933e117200ac021002b003c00ac3cf002b08e400ac257002b082400ac2ad002b04e400ac2ff002b005419f41df94fe077e23781df995a077e07c81df99c2077e0fa81df9a8a077e00c81df8a16077e15281df9b5e077e13881df9536077e25e81df86ca077e79881df869a077e23881df84b2077e70181df951a077e39781df86c6077e39881df8766077e01181df9aee077e28b81df8262077e2d581df83be07ee16881fb846e07ee3dd81fb94fa07ee61a81fb8b8207ee1da81fb8ba607ee20b81fb839607ee01081fb878207ee17f81fb993a07ee00781fb82c607ee6fc81fb84de07ee00881fb99ae07ee0dc81fb9c2607ee6a181fb9a7a07ee54881fb9dfa07ee00081fb8a0e07ee28181fb8a2a07ee04f81fb85e607ee1e581fb9bea07ee6f881fb832e07ee12881fb9c1607ee71681fb9c5207ee09b81fb813607ee66481fb879e07ee11c81fb84ae07ee10481fb855a07ee0a581fb8a8207ee35d8f1e813729fc04dc09b03f71b840fdc007088d077e06c81df8f7629f20caca9b032b12f40cac297032b3aec0cac34d032b30240cac25f032b2a0c0caca7b032b11c40cac259032b34cc0cac019032b09a40caca7f032b11bc0caccad032b03e40caca81032b00340cac787032b380c0caca8d032b35340cac449032b112c0cac49f032b3c7c0cac19503bf33840efc3f303bf124c0efc7b103bf089c0efc1f503bf0d8c0efc3b303bf35dc0efcdaf03bf29f40efcc3503bf3cc40efc03903bf35140efc5d303bf105c0efc50f03bf09c40efc5c103bf072c0efc54103bf0cb40efc50b03bf) (ReplayFast.packedGroup 6 0x2ee1aa80bb8a8e02ee09d80bb9e3e02ee25780bb828202ee14c80bb824202ee4f280bb840202ee4c580bb91c202ee47380bb9c0602ee05d822d819e08b6156822d942e08b6181822d934e08b64a3822d839208b60f18340841f0084107c00f041f1eec61a41fd847607f654281fd8a4e07f601e81fd871607f610681fd898607f618381fd852207f66a681fd950607f614a81fd87ba07f653f81fd873a07f616781fd83ae07f616981fd953607f615081fd94f607f679881fd950207f622481fd893a07f626081fd9e3e07f606481fd86aa07f60fe820f82b60f9a106c3dd041b149c106c03d041b0e2c106c23b041b2a14106c291041b3534106ca7f041b0e74106ca7b041b2a0c106ca81041b0a54106c2cf041b075c106c2d3041b2a6c106cf31041b0d94106c2ab041b0ffc106c05b041b1274106c4c1041b3c7c106c363041b0d54106c285041b03dc0feca7f03fb185c0feca8103fb29ec0fec4c103fb1cc40fecd3303fb11c40fecce103fb32bc0fec23703fb0f740fecdaf03fb30240fec0eb03fb047c0fec7bb186907b653f81ed877a07b633181ed8cee07b60c581ed873607b60af81ed88260f8a0ddc3b5067106a62c081a990be06a64d381a9862e06a632a8a8e832b2a6c0caca81032b11440cac423032b164c0cac17b032b12840cac329032b23fc056416982d2152a067c2a1019f2734067c40b08a902d601e80b5834602d639080b5950202d653d80b5842e02d645280b5914202d603e80b584da02d625580b5896202d606780b5951a02d633480b5816a0656204819594f206560248195812e06560168195842a2a3a016ca79005b0dec016c68f005b1094016c069005b0b7c016c1c9005b13e4016c36f005b0234009c1c5002712fc009c013005906360c68a9681db0284547409f829629e203bc85f013d0076540801d8a4e007601e801d87160076006801d8336007654d801d83fa0076265801d85220076541801d8b3a00761f5801d8cce0076270801d81da00762a6801d9e620076293801d807a00761c5801d83360076540801d801a007654d801d83fa00761c7801d89960076148801d950600762ce801d87d60076385801d88920076333801d8df20076547801d89c20076076801d835200761cd801d832a007678f801d86aa00766a6801d9a66007600c801d83f600766bb801d8a1e0076399801d88de00762e0801d899a0076225801d80ee00761c0801d85fe0076310801d8b020076431801d934a0076701801d8ae20076170801d83760076218801d99c20076186801d844e00766d7801d859e007661a801d84e200760e5801d8b52007619a801d83ea00766a2801d8a16007628b801d826200766fc801d9c2600760f6801d94f2007600e820d88060836207820d98120836196820d995a08320f6c70b03db15d40f6c3a903db07b4107c185062d06ee54d81bb887606ee31881bb94f206ee2ba81bb901206ee22186c68353066c0d4c2a103530ccc0d4c451035319fc0d4c69f0353134c0d4c453035311640d4ca7903531c7c1d440ed8a4e03b601e80ed871603b60cd80ed953603b638580ed8df203b654780ed871e03b60f480ed854203b617a80ed92aa03b64a580ed8c8203b61dd80ed8ef603b61cd80ed870e03b604680ed89aa03b622980ed913603b618c80ed855603b60dd80ed835203b602480ed886203b638480ed80d603b631d80ed8bda03b20fec4cb03fb2a040fec66703fb16740feca8103fb00340fec52703fb00f40fec38b03fb0a440feca8303fb0fac0fec44b03fb105c0fec1fd041f2a3c107c70b041f0a84107c4e1041f07ec107c363041f089c107c0f1041f01ac107c069041f01bc107ca79041f15d4107c3d3041f1d9c107c76b041f1b1c107c943041f252c107c3e7041f0e141a441fd8a4e07f601e81fd871607f638581fd950207f600681fd8b3a07f60cd81fd953607f654081fd88f607f637c81fd83f607f61f5860c83f72c8427041ed85ea07b6207870c807b00f40f6c30d1b5d0656452819483bf0a5c0efc4bd07650706219855a832b27940cac9cb032b253450b4181950606063418792808b2384022c8e7008b217c022ca7b008b0034022ca83008b04b4022c733008b1794022c3d3008b1624022c6a7008b1ab4022c683008b1a2c022c5b7008b26fc022ca67008b297c190403d807a0116134804584be01160228181951e060654881819502060653f818194f6060654181818302065637c81958d0606563988195814216220c0ca9103031c8453f413991261362050c85f014317d4050c5e5013f0afc1cf40458f0e0116701804584be0116541804584d2011653f804588de0116656804581f2011609c8045986a0116604804594f60116238804584b201160e58045993a0116265804594fa01162e08045804201160b1804599ae01160db8045837201166a380459a66011600c8045801e01161378045802201166a180458a1a0116152804584e201166a680458a0e01161518045826201162d580459a7a01162818045853a01161798045833a011600080459d7601162938045952201167988045807a011677e80458c4201165408045801a01165468045830201166708045813e011633380458e4201161e580459bee011605080458cfe01160ca8045871a01161bd8045808a070653c81c18cd2))) (q (q (ReplayFast.packedGroup 6 0xc653d80318062031643180c589f2031614580c581d602ee33180bb88ae02ee54180bb8522020611d8a8480630074018ca7f0063103c018c67f00630f74018c39d006300f4018c0370063149c018c2d300632a6c018c2cf006308dc018c38b00630a84018ca7b00632a04018c0bb00630a44018ca8300631dec018c03101030d94040c26301030c1c040c27501030504040c2990103265c040c999010301f4040c8e10103239c040c0cf0103285c040c94701030e14040c1110103045c040c06b06f100c61ee80319b5e00c62938031807a00c61c58031817600c61488031950600c600e803194fe00c61ce803194f600c65408031806e00c62ce8031892600c66bb80319a9a00c667080318b8200c62668031981200c62388031804200c6130803188da00c60fa80319a6600c66a280318a1600c628b8031826200c6006803185a600c615080318cfe00c62078031953600c63bd8031889200c626080318e6200c63998031818a00c633b80318f7600c661a803183de00c60b1803199ae00c60dc80319a8200c628380318a2a00c61798031833a00c66578031853e00c621e80319a7a00c628180318a2600c61e580319bee00c67018031846600c628d803184e200c62d58031800200c614a8031859e00c60eb8031846e00c679880318c4200c60ca8031932e00c64cc8031810200c627c8031928e00c60bd80319e3e00c61aa8031823a00c65478031806203d609c80f5857e03d62a780f580d603d607a813b9d760942018ca8f006329ec018ca7900631694018c45b0063153c018c56f00630afc018c0310277224c172411d87ba04766d7811d98120476212811d8c2e047a040ca9b01032664040c677010329ec040c00d0103020408ec865023b06a408eca79023b011c08ec3d3023b17bc08ec5e9023b1c1c08ec597023b107c1af40c5881e031654d80c587ba031616780c5846e031654080c594f6031600680c58736031620980c5884603162c980c5951e03162c080c58942031619480c591fe03161fc8168817708ec542409589f202562b880959012031200ec4cb003b2a0400eca7b003b149c00ec03d003b0f7400ec2cf003b08dc00ec38b003b003400ec291003b2a0c00ec095003b0dac00ec59d003b007405dc3eb017711e405dca8d0177255405dc59901771b1c05dc0bb023b1a2c1f340958a4e025601e809587160256148809595060256540809594f6025601b809587ba02561698095953602561678095846e025600680958cfe025605d8095951a025608e8095860e025626e8095812a04ee131813b853204ee380813b816a04ee470871a8177180c05dc95509f102561ee80958a4e025601e8095859e025633f809587160256540809594f6025601b8095846e025613a809589ba0256136809589f20256279809590be025653c8095951e025603480958f7603c201bc037012b08ec54240378a4e00de01e8037871600de1488037950600de540803794f600de01b8095801a025604a80bb834602ee4bd80bb92ea02ee1ff80bb8b3a02ee18380bb87d605c204ac527012b00f404aca81012b00dc04ac217012b0f7404ac0bb012b0b3c04ac237012b11fc04aca8d012b0e3c04ac391012b047404ac4c5012b071404ac7bb012b03cc04ac09502770b6453c411d94f60476293811d86ca007205dc3dd017700f405dca7b017700dc05dc52701770b3c05dc23701770e2c05dc27501770d9405dc3ff0177007405dc47f151900de2938037807a00de1ee803785a600de54d8037859e00de11b8037871600de53d8037950200de01b80bb81760476225811d89960476148811d84ea047620b811d950604761ff811d871e0476260811d951a047639880ea817700dc05dc03d0177149c05dc38b01770d9405dc275017708ec542403787ba00de53f8037873a00de01e80378a4e00de1698037859e00de11b803794f600de0fe8037806e02ee54680bb834602ee54d80bb950202ee00680bb962a02ee3dd80bb81e602ee07880bb80d602ee55880bb86be02ee1f880bb823a03aa01bc527006f07f401bc36b006f0f7401bca7f006f0e7401bc1a3006f36bc01bc23b006f35dc01bc03d006f0e2c01bca85006f0a4401bcd4d006f338401bccaf006f306401bc4cd006f302401bca7b006f2a0c01bc471006f008401bc261006f07cc01bc1f5006f083401bc273006f331c01bccd5006f09ac01bcd47006f142c01bc517006f04c401bc4c5006f08cc01bc50f006f09c401bca81006f085c01bc2d3006f2a6c01bc2cf006f08dc01bc2a1006f3cc401bc38f006f0e4401bcebb006f071401bc621006f34cc01bcd41006f141c01bc515006f0bcc01bcdfb006f067401bc52b006f1eec01bcc35006f17c401bc0f1006f07bc01bc095006f00dc05dc06b017732dc05dc2350177334405dc20b017710f405dc3cf017734f405dc2390177140c05dc257017702ec09dc513027707c409dc2090277001c09dc42b027737dc09dc49502772a3c09dc3550277085409dc41302773c7c09dca03022102ee14880bb950602ee18380bb854202ee54d80bb8c4202ee26180bb94f602ee54080bb9a9a02ee77e80bb894e02ee1a380bb87ba02ee6d780bb9e6202ee69e80bb8a0602ee28980bb879602ee0cb80bb9bee02ee71680bb84ae02ee10480bb84ca02ee24a80bb9c52) (ReplayFast.packedGroup 6 0x52c08bc37f022f13e408bc38f022f03c408bc08d0775044653d8111950204460068111827e04464708111819204462ba811194f204460698111951a044644d81118652044639d843a819329ec064c3d301931574064c10b0439031654080c594f6031600680c58cce03160fd80c5950a03161f980c586c6031622480c58a4e03160dd80c5807a03161e880c587fa031631880c5897a031626180c5898a031606280c994f603262ba80c994f2032654080c9801a032633380c983f6032654280c98892032639080c98a4e032606980c9951a032604a80c9807a032625e80c989be032626180c99536032626980c9920e032610b80c98e8203262ff80c9887603260f180c98302032613381c8818b0f4c062c0c501932a0c064c29101930c8c05540c58ed603163b08342812b0254062ca9b018b19fc062c527018b2604062ca8f018b0edc062c3fd018b12f426540958996025629380958cfe0256064809587fa025604a80c582ee031617a80c5806603160dd80c59502031653d80c5801a031601e80c5898a03160628111851e04462ad811181e604461f980fd8ed603f63b080fd8e620e12079ca8101e72a0c079c29101e7171c079c3c907e5031653d80c58a4e031633f80c58376031606480c587fa031626280c58986031601e80c5812a031617a80c5935a031606280f3860e03ce4d180f3806603ce26a80f387aa03ce22980f391c203ce47380f381e603f620b80fd838a03f600180fd838e03f644d80fd807a03f622480fd950203f653d80fd801a03f62ad80fd87e603f61b180fd8f3603f63b080fd851a03f654180fd88d203f62e383a481e7149c079c67f01e70324079c3fd01e70254079c9a301e70f54079c8e101e700cc079c48501e726bc079c2f501e71124079ca8101e729ec079c00d01e70234079c46b01e7119c079ca8301e70724079c1e101e7078c079c98101e72a3c079c0f101e708bc1f340f1951a03c618c80f1808e03c60248a7e81930edc064c981151d03160dd80c5897a031615580c5875a03161f4809e812b19fc04ac095018b132c062c4bd018b2604062c2a70555027e180809f875e027e36e839e812b19fc04ac033012b112404ac527012b06ec04aca81012b29ec04ac00d012b00f404ac981012b2a3c04ac3b7012b0ff404ac095013f042404fca8d013f031404fc1fb013f138404fca85013f0d8c04fc4c5013f130c04fcb1d013f089c04fc0c9013f2a0c04fc291013f1cfc04fc0ab013f11ac04fc575013d032604a80c9819203163338a80812b149c04ac67f012b260404aca8f012b1a7c04ac033012b2a0404aca7b012b003404ac095018b2a0c062c0c9018b0fcc062c6630189032629380c98cfe03264c080c9951e032634f80c9806603262ce80c99502032653d80c9801a032627080c988ae031654080c58e66031600680c592f603164ba80c58736031632480c5885203163b080c58652031644d855a812b29fc04ac527012b19fc04ac981012b2a3c04ac3b7012b0ff404ac033012b112404ac1bb012b2a0404aca7b012b003404ac03d012b2c7404ac97b012b0fcc04ac363012b032404ac3e7012b0e6c04ac095018b07ec062ca85018b0a44062c4c5018b130c062c15f018b08bc062c333018b2a34062c763018b134c062ca79018b0314078c18b01e303ec078c28f01e3171c12a40c58ec603161b180c594f6031600680c5808e031602680c58576031605580c58ec2128204aca81012b19d404aca79012b08bc04ac67b066501ae42f806b950201ae53d806b801a01ae26c806b912601ae050806b80ee01ae1b8806b8e66138201bc3230df100ce2938033837600ce53d8033807a00ce540803386d600ce3478033860200ce1d78033875600ce1d6803387a200ce2f58033951e00ce1cf8033842e00ce03e8033896200ce001803394fe00ce0e2803188d6011200ec01d0063149c018c03d00630f74018c2d300632a6c018ca7b00630f44018c8e700632384018c3b700632a3c018c3ab00630c04018c2cf006308dc018c38b00630a84018ca810063104c018ca5f006300c4019c291006708ec5424031864200c6096839e803b149c00ec03d003b0f7400ec2d3003b0b3c00ec237003b0e2c00ec2a1003b29ec00eca81003b00dc00ec01d006329fc018c39d006300c4019c36b00670ff4019c44900670314019c4c10067124c019c0c900672a14019c275006700cc035c30700d72a6c035c3dd00d70b3c035c23700d701ac0754033950200ce26080338e6600ce1838033953600ce5468033881e00ce3bd8033868600ce1948033806601ae0ad83e680672a6c019c59d0067103c019ca81006700cc035c45100d7264c035c98b00d70e6c035c309012900ce1838033870a00ce1a18033950200ce00680338cee00ce0bd80338f7600ce078803381e600ce0358033956200ce1af80338aa200ce07e803394f200ce22d8033820a00ce2b7803281eb227407ac2f90709031629380c5807a03161c580c59506031614880c588aa2a02018c3dd0063149c018c03d00630b3c018c03700630b4c018ca9b006308dc018c38b006329ec018ca81006319fc018c031018b2a34062c863018b13e4062c28b018b02ec07540318cfe00c61ee8031807a00c601b80318a4e00c61698031953600c61678031846e00c61c580319502)) (q (ReplayFast.packedGroup 6 0x52c015c2f70057081c015c1c9005702940154031950200c61b18031851200c61c78031858a00c62418034805b2a04016ca7b005b0034016c013005b0fcc016c55b005b042c016c02d00630e9c018c13f057d00b6540802d94f600b616c802d94f200b6006802d802600b6062802d87e600b62ad802d8bbe00b6333802d83f600b6542802d86c600b600a802d89ba00b6225802d889200b6069802d951a00b604a802d807a00b6293802d951e00b6212802d87da00b616f802d88a200b62c0802d91fe00b60168031806200de1448037871e00de18f80358e7e00d63b380358e3e15aa018ca81006329ec018c00d0063004c018c1fb00632a14018c59d00630254018c2a10063066c018c29100630d0c018ca9b00632a0c018c2cb006306ac018c1490063264c018c1c10063074c018c1330ae100b6187802d8ed600b6541802d85221cfa00ac013002b031400aca81002b29ec00ac00d002b127400ac741002b126400ac5df002b0b6400aca79002b08641f640139502004e00980158f4e2a12009c527002700f4009c015002700c4009ca810027034c009ca8d0027004c016c073005b1d04016c02d006b241c01ac581006b031401ac4e3006b0e9c01aca7b006b0b6401aca79006b2a3c01ac069006b0b7c01ac345006b026401ac095006b1c8401ac473006b266401ac2e7006b10ac01ac4cf006b254401ac12b006b003401ac4ad006b15ec01ac56d006b156c01ac111006b039c01ac307006b0a6401ac035006f285c01bc343006f272c01bc10d006f049401bc39b006f0c4c01bc1e3006f0d7c01bc1c9006f0e5c01bc243029500d6333803593ca00d64ff80358e7e00d61b18282805b2a04016c527005b00f4016c0d3005b2a34016c013005b01cc016c0c5005b1c84016c667005b2544016c095005b0054016c741005b0b64016ca79005b025c016c031005b039c016c7a7005b2a14016c37b005b00b401ac329006b273401ac473006b297c50b402d94f600b6006802d8ab600b6001802d85f600b62f3802d838a00b6541802d811200b621c802d82be00b60b6856a8027149c009c03d00272a04009c0d300272a34009ca7b0027004c016c391005b025c016c26d005b29e4016c2d9005b01f40ab4013861e004e2938013802a004e540801394f6004e0068013802600b63a0802d891e00b64a8802d891a00b650b802d8bbe00b616c802d939a00b653c802d843200b6483802d89ae00b6194802d950600b6001802d88d600b60e2802d86f600b63d38a8480270314009c527002700f4009c015002700c4009c0e700270c1c009ca810027034c009ca8d002729ec009c00d002700d4009ca830027132c009c37b002700b4009c03700272a3c009c42b00271c84009c0b50027177c009c2d900270bec009ca790027004c01fc2df007f090c01fc403007f036c01fc14b007f0c7401fc581073100de5418037950200de42f803789b200de050803791fa00de0c0803789a200da016c035005b0054016ca81005b29ec016c02d007f2a3c01fc85f007f0e7c01fc045121100b6265802d818a00b6293802d807a00b600a802d806200b6073802d950200b6069802d951a00b653d802d801a00b6215802d8e4200b605a802d8bbe00b616c802d920a00b653c802d8b0200b616f802d802600b6201835a802729e4009c2df002701a4009c52700270dec009c095002700f4009c1c90027004c016c085005b0e3c016c2f50059004e0098a78806b149c01ac03d006b005401ac031006b031401ac0e7006b2a0401ac469006b11ac01ac035007f10ac01fc1c9007f00fc049c0b501271e9c542403f950200fe53d803f801a00fe16c803f94f200fe3d3803f950a00fe1bd803f882e00fe0fc803f838a00fe2e3803f897e024a01ac527006b00f401ac015006b025401aca7b006b2a3c01ac03f006b231401ac09f006b00d403b409f88d6027e293809f8006027e0e2809f86f6027e11d8a84807f2a3c01fc85f007f241401fc217007f09b401fc72109f100c6540803181a600c6546803194f600c61b2803186fa00c61808031876a00c61d58031813e00c61e880318bd600c65478031873e00c60188072802b031400ac01d002b2a0400ac0d3002b2a3400acebb002b0f7400ac03d002b149c00aca9b002b066c00ac1b1002b044400ac365002b0df400ac301002b03a400ac0d9002b2a3c00ac02f002b01cc00ac4cb002b02d400aca9b002b118c00ac4cb002b353400aca83002b0d9400ac3b5002b0cc400ac45f002b2a0400ac0d3002b380c00aca8d002b29ec00ac3dd002b302400ac2d9002b2a0400ac3b3002b0df400ac00d002b06f400ac23b002b0ec400acd33002b0a0c00ac03f002b05fc00a4111897a132a062c527018b0314088c4f5022300cc088ca9b022312f426540c59502031633380c58e42031653d80c5812a031600e80c5801a03161f980c583f603161b180c5818a044608b81118556044618081118756044618281118336044654d81118222241208bca81022f29ec08bc00d022f031408bc13f022f199c08bc1fb022f2a1408bc227022f0fcc08bc721022f034c08bca8d022f025408bc03d022f149c08bc4bd022f137c08bc4c5022f2a6c08bc8e1022f032408bc575022f29e408bc4d3022f044408bc55b022f042c08bc077022f2a3c08bc113022f) (ReplayFast.packedGroup 6 0x404015cdaf00573024015cf310057156c015c55d0057076c015c76b00571d9c015cc95005700ac018c9b1006326ac018c863006301ec018c7730063285c018c69f006306fc018cf1f00633384018c7bb005b08fc1aa402b87ba00ae6d7802b846e00ae00a802b950600ae540802b94f600ae006802b8a4e00ae009802b951e00ae01e802b85aa00ae265802b87e600ae397802b9aee00ae6a6802b981200ae238802b84b200ae2e0802b804200ae130802b88da00ae002802b995e00ae00e802b8ab600ae3b3802b992a00ae64e802b996e00ae66b802b836e00ae0dc802b9a8e00ae285802b8a2e00ae098802b9a6600ae00c802b8a1e00ae138802b9a8200ae283802b8a2a00ae179802b9bf600ae295802b833a00ae392802b854200ae3b5802b836200ae54d802b8bde00ae38c802b85ca00ae383802b8aba00ae0ed802b8e6600ae224802b9c6a00ae310802b894e00ae1a3802b94fe00ae04a802b9d7600ae081802b820200ae798802b873200ae1cf802b89ae00ae61a802b826600ae007802b853e00ae008802b9a7a00ae281802b8a2600ae1e5802b832e00ae6fb802b9c5a00ae09b802b802e00ae37d802b8dd200ae37b802b99c200ae664802b879e00ae11c802b84ae00ae104802b892a00ae015802d86ee00b670e802d8c5e00b60a7802d820e00b60c4802d8a0200b60308550805707dc015c4af00573bf4100401587ba00562938015807a005616a8015800a005604a80159502005653d8015801a00561488015950a00560fd8015877a005633a801594f200563958015951a005627d801590c6005a009c3dd0027149c009c03d00270b54009c005002729fc009c09500272a04009ca7b00270034009c85f0027004c00aca83002b0a4400aca85002b0054015c1fb00570ef4015c0170057085c015c74100572284015ca8d0057063c015c2450e3d005e1de801787ba005e0d880179536005e53f80179502005e53d8017801a005e2ae8017886e005e2ca80179316005e4c98308802b004c00aca83002b217c00ac03d002b0f7400ac1b1002b2a6c00ac005002b29fc00aca81002b29ec00ac00d002b149c00ac033002b01f400ac55d002b0eb400ac1db002b0d9400ac0e7002b0fbc00ac115002b0bd400ac40f0359004e42f8013807a004e1ee80138362004e54d8013800a004e53f801394f6004e293801380d6004e03e84d8800b1c84002c0c5000b004c002c4dd000b34cc002c44b000b1674002c01d000b2a04002c0d3000b2a34002ca7b000b0254002c103000b0404002c00d000b0f74002c03d000b149c002c005002b0bd400ac951002b005400bc431002f199c00bc3f3002f07ec00bc363002f005c015c2d500570a24015c38f0057021c015c3bb00570234015c0f100570c64015c1850399005e54280179502005e53d8017801a005e1138017986a005e670801792a2005e78f80179296005e17a801781a6005e1ee80179b5e005e60480179e62005e15080178336005e14880178176005e54d801786aa005e54180179a9a005e1cd801789b6005e238801788de005e2508017823e005e2ae80178d7232b200ac013002b2a0400aca7b002b003400aca8f002b217c00ac017002b07ec00ac4e1002b2a1400ac0150057066c015c29100572a6c015ca8300571ccc015c0910057224c03b401595020056009801594f600560068015951e005600b801589c200561b1801583f600564a8801585ea0056062801589ba00562258015803a00560698015951a0056081801587ba005601e80158a4e005616a8015851200560f48015810e005600a802b8e6601da00bc6671501005654d80158336005626e8015889600562938015950200560fd801589c2005600a801786c6005e1b38288802b066c00ac4dd002b13ac00ac44b002b112400ac03d002b149c00aca81002b07ec00ac4e1002b0d8c00ac023002b06bc00ac289002b01c400ac353002b118400ac2af002b1c7c00ac1e703b900160028015842a2a3a002c02b000b085c002ca81000b29ec002c00d000b004c002c0c5000b0074002c327000b199c002c1fb000b2a14002c5c1000b35dc002c227000b30d4002c3f3000b0d8c002cce1000b0054002cf1f000b1374002cd33000b112c002c449000b034c002ca8d000b3aec002c3dd000b36bc002cc09000b00f4002cf31000b1094002c3ed000b2404002cead000b001400bcbf5002f0f4c00bc049002f15d400bca79002f01a400bc2df002f086400bc763002f100c00bc483002f32b400bc56b002f072400bc32d002f005c016c155005b0754016c225005b0d54016c19b005b077c016c359005b0354012400594f6001644980058bfe00163638005819200163b38005800a00b6541802d852202aa015ca81005729ec015c00d0057004c015c0c500570074015c667005707ec015ca850057089c015c3f300570054015c4dd005713ac015c44b00571124015c0d300572a34015c0950057040c015c101005700f4015c5270057156c015c55d0057177c015c2d9005703fc015c57b005729e4015c02d00572414015c90b00571604015c85f0057043c015ca8f00571094015c06900570b7c015c45100570d14015c0310057066c015c29100570a4c015ca9b00572a0c015c4e700571d9c015c1d9005715ac015c59b00570b14015c31d0057)))) (q (q (q (ReplayFast.packedGroup 6 0xa65478029857e1d22004ca81001329ec004c00d0013156c004c77900131e0c004c5f700130bec004c55d0013076c004ca7f00130024014c1e500530ed4014c33900530d94014c3070053039c014c15f005300a4015c2550057118c015ca9b00570ca41a14029950200a61208029805600a6259802980e600a62588029880a00a60be8029951a00a603c802980ca00a62aa802880570484015c59b00570c5454640099502002653d8009801a00262ad80098ef200263c180098eda002617d800994fe0026004802b875a00ae1b5802b86ca00ae183802b81ce00ae0158031897a00c60fc8031953600c61a18031880a00c61fb8282805708ec5424009875a0026540800994f6002600680098ab600262fb800994fe00261b5800986ca0026073800982be002612a80098b36002603a80098f4e03ea003ca7b000f130454040039502000e53d8003801a000e00e80038aba000e0ed8003802e000e002800394fe000e04a8003807a000e29380039506000e00180078892001e2258007802a001e15a800787e6001e1b180078062001e00480078b36001e1d680079326001e0c18007845e001e003802b882600ae2c0802b951a00ae1fe802b822600ae015803594f200d654280358cea07ea018ca8300632a6c018c46300630a04018c24f0063057c018c3af05710026540800987e600261b180098896002622480099506002653f80098b3600261d68009800e00261fe800980560026542800983f600261de800986120026004818a8057112c015c44900572a0c015c4c50057130c015c5c70057057c12440079502001e1f9800786c6001e541800794fe001e26e800783da001e0fd808e80072a0c001ca81000729ec001c00d0007156c001c55d000703fc001c1db0007005c001c005000729fc001c095000700f4001c5270007166c001c3ad00070dac001c3650007039c001c3f500070744001c02b00072a6c001c003000f218c003c0eb000f09dc003c121000f0f84003c22f000f15f4003c4ff000f078c003c663000f139c003c405000f170c09440038a4e000e01e80039502000e53d8003801a000e00e8003812a000e002800394fe000e00b80038aba000e0ed8003875a000e1b5800386ca000e54180038b36000e073800387ea000e15a800383a2000e01580039536000e2ad800381fe000e54680038006001e53c80078ade001e01a8007800e00c625b8031871e00c61c880cc800f29fc003c59b000f2a0c003ca81000f19d4003c2e7000f001c018c15f0063062c018ca8d006311a4018c48f006300c401bc1c9006f079401bc053006f094c01bc0a7006f179c01bc145006f178c01bc581006f0b6c547403594fe00d62cd8035950600d61ec8035896600d61c8803588d200d60188035932600d62098035951e00d6215803582be00d60e48035831600d60298035847603ea018ca83006311a4018ca81006319d4018ca7f0063166c018c0070063057c018c1c90063062c018c053006308ec07d4007800e00c62158031809600c6547803190be00c6209803189fe139a001c527000700f4001ca81000729ec001c00d00070254001c005000729fc001c01700071574001c1db00070eb4001c36b00070d94001ca830007166c001c0e7000700ac001ca9b0007025c001c03100070214001c4b3000711a4001c0a50007062c001c15f000710ac001ca8f00070e9c001c13f000701dc001c4550007000c0684031812e00c62938031807a00c6540803194f600c60068031803a00c604a8031800a00c653f8031802e00c62ae803183b600c61d6803186d600c61b28031950600c62cd803181ce00c61fa8031856a00c60158031953600c6018803588d600d62348035891e00d60528035843200d60c58035920e00d60af8035827e00d6215803588aa00d6547803586f600d636e80768063025c018ca83006300f4018c527006312dc018c38f019900ae25e802b84762a1200bc005002f29fc00bca81002f29ec00bc00d002f00f400bc527002f08dc00bc013002f2a3c00bc02b002f1a3c00bc07d002f109400bc55d002f076c00bc01700632a0c018c3ef00630454018c40f0441005e2938017846e005e0158017800a005e53f801794f6005e03e8017807a005e1ee80178362005e54d8017812a005e00b8031861e00c63ae803193ca00c625980318ec600c60918906802f149c00bc005002f29fc00bca7b002f00ac00bc07d002f2a0400bc2fb002f08dc00bc013002f2a3c00bc37d002f0c1c00bc00d002f156c00bc03d002f0f7400bc1b1002f2a6c00bc2d5002f0a8400bc095002f0d0c00bc44f002f0ca400bc9ab002f26a400bc39f002f005c018c135006304cc018c7a7006315c4018ca85006303f42c5402b846e00ae01e802b87ba00ae0d8802b953600ae293802b85aa00ae150802b800a00ae53f802b950200ae53d802b801a00ae00a802b950600ae1f9802b8e6600ae0158031842e00c64508031913600c64498031951a00c61948031838e00c620780318ef600c61a180318b2600c60a4803193562422015c23700570054015ca8300572a04015ca7b00570034015c5270057004c015ca8f00570f74015c03d00570b54015c3f300571cbc015c47100573534015cd3300571674015c01d005706c4015ca9b00570a84015c005005732bc015c1030057) (ReplayFast.packedGroup 6 0x3384015c1f5005708cc015cefd00570ad4015cd4d0057076c015c017005732bc015c09500573aec015c10300570404015c3dd005736bc015c03d0057149c015cf31005705bc015c02b005b00cc016c42b005b1094016c14f005b185c016c167005b3274016ccb7005b335c016c1b9005b351c016c50b005b0a94016c271005b00b401ac16b006b078c01ac731006b0bb401ac31b006b072401accd1006b12cc01ac0e1006b10f401ac121006b161c01acde7006b350c01ace03006b35dc01ac5a9006b141c01ac517006b16b401ac515006b04c401ac2f3006b083c01ac19d006b37d401ac3cf006b38ac01ace0f006b08e401ac137006b389c01acd3f006b00ec01ac503006b151401ac513006b3afc01ac3cb006b081401ac0c3006b151c1df402d87ba00b66d7802d800600b6604802d94f600b6238802d84b200b6003802d899600b62e0802d804200b6130802d88da00b6002802d94fe00b6004802d83a200b6670802d83ea00b6657802d950200b6006802d803a00b62ae802d8ab600b654d802d814200b6547802d8a4e00b601e802d820200b6081802d812a00b600b802d83b600b615a802d875a00b6015802d806600b6215802d884a00b630b802d993a00b665b802d99ae00b60dc802d9a8e00b6119802d9a9a00b6285802d854a00b6138802d82ce00b61a3802d805a00d601a80378faa00de2c38037883200de18782b2806b03ac01ace03006b2a3401accaf006b096401ac5c1006b008401ac261006b29fc01ac617006b327401accb7006b040c01aca8f006b040401ac14f006b38d401ac621006b129c01acefd006b3aec01acf31006b2a0401acd77006b145c01ac131006b16ac01ac5ad006b00d401bc1c9006f0c0c01bcdf9006f384c01bc20f006f38ac01bc26f006f004401bc137006f350c01bc507006f145401bc2f3006f37d401bce0f006f389c01bc03b006f151401bcebf006f081401bc547006f12bc01bc201006f030c01bc3cb006f144c01bc503006f34f4699403581d600d6546803586f600d6540803580ae00d602c8035851a00d605e803584b600d61418031939600c65038632805b005c016ca9b005b0014016ca7f005b0024016c095005b0074016c0eb005b380c016c3dd005b36bc016c003005b3024016ca7b005b11c4016c259005b001c016c4cb005b1704016c021005b0984016c46d005b0744016cce1005b07d4016ccaf005b2a04016c00d005b1574016c55b005b0284016ca8f005b149c016c03d005b0404016c103005b076c016c2b5005b0eb4016c02b005b00cc016c42b005b1094016c617005b3274016ccb7005b335c016c1b9005b351c016c233005b3534016c50b005b0a94016c271005b059c016c14f005b0df4016c307005b38d4016c621005b3aec016cf31005b1cbc016c76b005b1d84016c0fd005b35dc016c591005b2754016c517005b03d4016c131005b3c7c016c2b3005b16ac016c355005b037c016c20f005b0cb4174402b953600ae540802b889200ae225802b898200ae1b1802b8e5e00ae398802b81d600ae546802b805200ae26e802b884a00ae144802b889a00ae1c7802b87060722014ca8100531304014c76700533254014c76100531dac014c73100531cbc014cd3300531674014ca9b0053132c014cd4d005311c4014cf3100530ff4014c69f00531644014c0f500533c7c014c7bb0059002600180099812002653d800988e2002612c8009800e002626580098b820026010800984c2002623680099a9a00265408009801a002600e80098aba00260ed80098ab6002600b8009800a0026657800994fe002604a80099d7600260818009820200261ee80099b5e002601e80098a4e002679880098362002616a80098026002654d80098542002654780099c6a00263108009876e00262cd8009831200260c38009877a00260278009801200a62ce8029889200a66998029898200a60fd8029829e00a622b8029803200a63b580298ece00a63dd80299aee00a664a8029986a00a62878029993a00a6007802984e200a665b802984de00a666b8029837200a60088029836e00a66a380299a8200a669e80298a1600a628380298a0600a628b80298a2a00a62898029826200a61798029879600a66fd80298a5600a63ac8029805200ae1fe802b8d3e00ae2c8802b81ea00ae78f835480531124014ca9b00531094014c0eb00530d54014c1c900533c7c014c0e10053127418c40099502002653d8009801a00262ae800983b6002601e8009800a002600b8009812a002653f800987ba00260d88009953600262cd8009831200260c38009809e00262938009800e0026265800985aa00260098009951e002615080098ab6002600180098bea002617d8009806600261be8009885600262128009860e00260e4800981be00262598009853200264f2800991c200261948009864a002606780f4800f000c003ca81000f29ec003c00d000f1574003c1db000f005c003c005000f29fc003c095000f0f74003c03d000f149c003c00700130b54004c2470013166c0c440078006001e00e80079502001e17d800794f6001e00680078ab6001e2fa80078eda001e00380098052002600b8009800a002604a8009807a00262938009856a0022014c527005300a4015c36b00571a3c015c30100571d2454740298856)) (q (ReplayFast.packedGroup 6 0x4e54080138012004e39780139aee004e00e801394f6004e0068013800a004e53f8013800e004e023801387a6004e3b680139a9a004e29380138006004e03e80139a66004e23880139812004e22580139136004e399801380ce004e0108013995e004e54280138892004e4498013869e004e3b38013992a004e64e8013996e004e4508013951a004e3dd8013986a004e14f8013801e004e00880139a7a004e28180138a26004e1e580139c06004e00c80138a1e004e138801388da004e66b8013836e004e0dc80139a8e004e28580138a2e004e09880138b56004e6a080138a0e004e28a801385e6004e02180138f1e004e3a080139e3e004e75d80138206004e08080139e62004e0cd8013856a004e1498013802600961258354801329ec004c0030013149c004c005001329fc004c07d00132a04004c00d07e5001e01e80078006001e10b80078a4e001e002800794fe001e00e80078e82001e53d80079142001e54680078e3e001e1878007881e001e03e80078b3a001e44980079136001e00b8007812a001e54080078e5e001e3998007838e001e0038009877a00260048025854200960cd8025953600961948025870e00960a68025868600960d480258292193a004ca8100130d8c004c44b00131124004c02300130c14004c28900130d64004c2ab0013119c1d140079502001e1b180078892001e01e8007830e001e0c58007856a001e226800781be001e0118007860a001e0e4800781ee0aaa001c01700070014001ca7f00070254001c003000f1d8c19e4003800a000e53f80038012000e0e78003803a000e15a80038996000e54080038006001e53d8007801a001e2ae800783b6001e2ad8007802e001e04a80078a4e001e0038025897a0096014802586fa00961b2802585620096547802587560096074802581ca009606c80258142009601c8025847600965408025876600965478025850e009602e80258506009607b8025827a00960e480258b4a009605c8025816e0092014c4bd00530014014c09500530074014c10300530404014ca7b005300f4014c52700532a04014c4490053112c014c4c100530d8c014c72f00531cc4014c1df0053008c014c28900530c14014c0c100531184014c2ab005303dc014c029005700e4015c33700570724015c35900e900a6050802981d600a6547802984262a32003c005000f29fc003c009000f0744003cce1000f073c003c01d000f0ad4003c0070053132c014c00300532a04014ca7b00530034014c55d0053076c014c55b0053005c014ccaf00530254014c10300530404014c3dd005336bc014cc09005300f4014c52700532a6c014c0a100530eb4014ca8f005300ac014c07500530ef4014c02d00531674014c4490053112c014c4c1005307ec014c45700530d8c014c0eb00532a34014c02900631374018c42500630a24018c3b100630d64018c38f00630304332402d94f600b6002802d807a00b6001802d805600b603a802d950200b6006802d8ab600b654d802d814200b6547802d94fe00b6004802d83a200b6265802d802e00b604a802d8a4e00b61bd802d806600b61be802d885600b6212802d860e00b6016803181d600c65468031806200d60528035848600d2018c527006300f4018c00300632a6c018c03f006329ec018ca8100630034018c55d0063156c018c0a100632a3c018c37d00630c1c018c005006300ac018c07500630ef4018ca7f00630024018c1d10063001c018c4cb00630b94018c0ff0063005c018c095006329e4018c56f006300c401bc767006f1d8401bc0fd006f164401bc44f006f202401bc4e7006f165c01bc2c906bd00c600b8031953600c6002803194fe00c60048031812a00c600e8031950200c62938031807a00c60018031899600c60e8803194f600c6015803180ea00c61bd8031801a00c62ae80318ab600c60508031951e00c60198031885600c6212803186fa00c61838031805a00c60758031951a00c61de8031839e00c615a803183b600c60818031820200c601b8031839200c6029803180a200c61418031847600c61468031817a00c6018825a806f29ec01bca81006f003401bc55d006f29e401bc56f006f2a6c01bc55b006f028401bca8f006f0df401bc2e5006f0bec01bc0ff006f00dc01dc9050077135c01dc135050500de0f5803794f200de54d803781d600de5468037860e00de2c0803790b200de01b803b80760116214804589ce01160ec80458b2e011617b804586be011618e8045820a16ca01fc30f007f2794259403b865200ee47f803b901202b201bc39b006f012c01bc451006f2a7c01bc75d006f1f7c1c2402d877a00b653d802d801a00b62ae802d8ab600b654d802d814200b6547802d85ca00b607f802d82d600b60b9802d83c600b6398802d839200b60168037951a00de1218037806a00de53c80378ade00de025803789ce00de2288037884600de3ae803790b200de206844e806b1eec0a5402d94f600b6006802d90c600b620e802d89ae00b609a82828057000c015ca7b00572a04015c00d00570074015c55d0057156c015ca9b00570284015ce3500572a3c015c3ad00571884015c4a700570d1c015cc09005711c4015c2590057001c015c4cb00571704015c02100570984015c46d00570014015ca7f00570024015c1d10057) (ReplayFast.packedGroup 6 0x761d6801d88e60076199801d8cfe0076431801d951a0076269801d85b229e200bc003002f2a5c00bc951002f163c00bcf1d002f3cc400bca63002f297c00bc3a7002f2a3c00bc355002f000c00bca97002f2a0400bc5c5002f262c00bc951002f163c00bc30f002f0cac00bc56b002f086c00bcd33002f1a0400bc395002f0e6c00bc1e3002f297c00bc5c1002f133400bc9e5002f2a0c00bc15d002f176400bccad002f353c00bc569002f167400bc3ad002f005c00ec36d003b0d9400ec4c9003b10ac00ec229003b042400ec3dd003b338400ec1c9003b35dc00eca8d003b380c00ecdaf003b1eec00ec30b0151005e1d68017803e005e0d080178862005e0378017920e005e485801786c2005e1f280178c7e005e262801784fa005e077801780fe171a009c00300272a5c009c01100272544009c58f00272794009ca83002715a4009c59d00270c3c009c3ad0027004c00bc01f002f074400bc721002f133c00bc47d002f0d8400bc017003b0a4400ec025003b297c00ec907003b0e9c00ec5dd0039009654180258522009600f802583a200960018025952e0096267802588fa00964a880258e860096111801d951e0076546801d838600761ba801d84f61cfa00cc2a90e85005e22a8a808027000c009ca9700272a04009c9510027163c009c9e500272a0c009c56900271674009c3ad00270db4009c67f0027004c00bc009002b0a4400ac3dd05a9004e4f280139506004e5408013846e004e0bc801388e6004e52f801388aa004e0cc801386f6004e1ca80138212004e2ad80138166004e1d3801385b2004e5468013951e004e0da8a788023000c008ca9700230eb4008ca81002329fc008c00700230744008c01f002329ec008c00d0023132c008c01100272a0c009c2fb0027122c009c21f00271674009c9cd00270af4009c365002712f4009c4d700270ca402040118996004654080118006004654b801194fe0046003801194f600460088013801a004e2ad801387f2004e604801383a2004e00f801395a6004e1868013846e004e1d680139e3a004e79880138be6004e00980158b3a00561b6801586ca00560d18015897a0056090801586aa00565468015840600560c5801582be005600a80178856005e0768d4e802b08dc00aca7f002b000c00aca97002b074400ac01f002b167400ac1a3002b048400aca81002b0eb400ac23b002b0db400ac9cd002b040400ac161002b338400ac30d002b36bc00ac1d7002b32bc00ac15f002b10ac00aca8f002b217c00ac74b002b051400acc35002b020c00acd33023d004e53f8013800e004e0e88013803e004e265801395a6004e540801394f6004e00680138006004e54b801387f2004e11b8013875a004e1a58013878a004e24580138742004e20a801386d2004e546801382be004e009801588560bba009c05b00271314009c2f500270dac009c2e301e5004654b801182d600460b280119396064a004c23b1509001e53f80078006001e54b8007875a001e5408007800e002612e80098eb600265418009899600260a3800985f600262458009857a00262ce8009939a00261b280098652002625e800980820026540800994f6002612e80099506002600680098c0a00264e684d6800f2a04003ca7b000f0034003ca7f000f000c003ca97000f0fe4003c55d000f0eb4003c437000f061c003c191000f087c003c577000f2a0c003c151000f057c003c407000f02c4003ca8d000f10fc1b54003800a000e657800394fe000e04a8003803a000e08180038202000e1ee80039b5e000e540800394f6000e00680039812000e29380039e62000e00b80038006001e10b80078e82001e03e80079142001e44d80079e3e001e22580079a66001e5468007881e001e00380099506002616b8009802a00262448009953600260e8800986aa00261f98009801200460fd80118e6e004633b801189460562004cce100132a0c004c1610013353c004ca810013047c004c7bb1869001e01e80078006001e10b80078a4e001e002800794fe001e00e80078e82001e53d80079142001e54680078e3e001e03e80079a66001e22480079e3e001e44d8007995e001e08180078202001e1ee80079b5e001e5408007801a001e60480079e62001e23880078012001e39780078e66001e5428007800e00461838011897a004626180119536004630b8011865200461e6801189a200466a68011894a00461aa801199c2004608f80118f7630d2003ca81000f0024003c72f000f2a14003ca7b000f11c4003cc09000f149c003c005000f29fc003c003000f01f4003c44b000f226c003c733000f019c003c021000f1e3c003cd77000f0d8c003c893000f0d3c003c46d000f00f4003c217000f1d04003c8a1000f2a34003c71f000f34cc003c019000f380c003c449000f3c7c003ccaf000f3aec003c3dd000f36bc003c00d000f3cc4003c0070023011c008c3d300231db4008c76700233534008cc950023143c008cc9d002309c4008ccb70023335c008c1b9002306dc008cd4700233504008c50b0023141c008c51700231454008c13100230bcc008c5ab00230674008c00100231eec008cc350023003c008c29f00230044009cd3d0027140c009c51300270f2c009cdf70027004c012c289004b3bf4012c4610235004e1ee80139b5e))) (q (q (ReplayFast.packedGroup 6 0xb6008802d82de00b6115828280472a14011ca9900472a04011c4c300470d94011c3fd00470fcc011c0f700450066012801984ba00660038019803e006600a801984762a12003ca99000f2a44003c003000f2a5c003c025000f2a04003c1d1000f001c00cca8d00330064016c02d005f0974017c741005f0134017ca7b005f0bac017c569005f1df4017c5cb005f0034017c0d7005f0ef4017c23b005f162c017ca85005f0d8c017c291024d00b6009802d953200b6001802d950600b60a18a7a80332a6400cca910033000c00cca970033004c00cca9b00332a0400cc59d0033273400cc019005b2a0c016c147005b1324016ca8f005b1d04016c2fb0bc5006654880198b3a00660038019951a0066012801984ba0066540801994f60066006801983a2006654c80198006006654b80198476006637d8019950a006600a80198e8200662f5801987f2006600c802d805e00b6213802d89860d82003ca7b000f00b4003c025000f0744003c013000f2a6c003ca91000f2a64003c003000f2a5c003c8ab000f0424003c60f000f04bc003c43f000f001c018c42704f100b6548802d953200b6001802d952e00b64a7879480532a64014c02d00532a5c014c0290063000c548402d890e00b6018802d8cfe00b6012802d802600b654d802d953200b6540802d8e8200b601680338c0a00ce12e8033939a00ce13c803381362a0a016c031005b00b4019c59d0067068c548402d806200b6019802d802600b654d802d8e8200b6012802d891600b6541802d82c200b2019ca990067000c54840318e0a007a017c025005f0974017c1d1005f004c017ca9b005f2a64017c063002100b6541802d87ba00b66d7802d805a00be78e802f9a9e00be33f802f804a00be009802f953600be54c802f9e6200be540802f805e00c60808031820600c63a0803194f600c660480318ad200c60068031895a00c635c8031995e00c611d80318f7600c63828031950a00c661a803199c200c6548803186aa00c60d280318bd600c64d680319a6600c61fe8031828a00c608f8031898a06ca017c3dd005f17cc017c23b150900b654c802d80062a42014c30d150d0096012802987ba2a1a012ca91004b29fc012c721004b2a64012c003004b2a5c012ca7b004b29fc012c8a5004b0eb4012c02900332a6400cc00300332a5c00cc95100332a0400cca7b0033229400cc58f0033004c00cca9b0033034c00cc2d900332a3400cca7900330064012402b953200ae001802b952e00ae452802b875a0012009ca9900272a44009c02b0027148c009c00300272a5c009c013005b29fc016c005005b0c04016c3b7005b00bc54740138056004e54c80139522004e0018013952e004e3a080139502004e54880139532004e01580138006004e54b8013802600b6541802d805a00c6291803194f600c600680318bd600c61b280318b3a00c611883f2802700b4009ca9100272a64009c02b0027000c009ca970027148c009c19b00272a04009c25d002729ec009c74100270034009c5eb0027016c009c36500270ff4009c59d00270fcc009c4b9002708c4009c22b0027057c009c4250027038c009c013151d00b654c802d897a132a015c3dd150d009e1868a8680270b041d34005953200160098005952e00160138005800a2a42014ca990053009c014c01300532a5c014c0051521009e1868a86802f13bc54840138026005e1ee8a86802700a4009ca9100270d94009c72100271d04009ca9900270f74009ca7b0027004c00bc0e7002f009c00bc01700572a6c015c4bd005708ec54240179532005e0018017831a005e54180178102005e54c80178022005e1488017802e00ae0bf82d4804f2a04013ca99004f004c013c4cf004f2544013c003004f1d04013c3dd004f36bc013c2d9004f3aec013cc09004f29ec013c67f004f00ac013c5c1004f12f4013ca9b004f1884013c18d004f1d6c013ca83004f353c013cd33004f2a04013c951004f199c013c56b004f32b4013ca9b004f3384013c5c5004f3c74013cf31004f11cc013c19f004f1764013c355004f262c013c23b004f35dc013c119004f1eec013c543004d00ae11d8a8480532a44014ca9900530f74014ca870053000c014c59d00532544014c6d90789004e1ee8012803b0a441c540139532004e540801386da004e54380139522004e4a880138006004e2b480138006004e36c8a968023000c008ca9700233c74008cf3100232a04008c3ad00230044009c95100271714009c58f002715a4009c9e500271674009c9cd00272a0c009c013003b097400eca7b003b302400ec3dd003b0b6400ecd33003b003400ecdaf003b29e400ec3df003b157400eca8d003b380c00ec721003b0074014ca8f005301a4014c3c300530274014c48900530094014c36d00530d94014c4c900530024014c42b00530dec014c4bd005319b4014c4bf00530d54014c2ff00533384014ccad0053353c014c95100532a04014c667005315ac014c1a3005311cc014c98b005308ec014c4ed005335dc014c543014500965478025800600962c78025875a009600f802580da00962c080258d4a0d5a00ec721003b000c00eca97003b254400ec58f003b260400ec473003b297c1d340138012004e009801d802200763908017802e0076001801d952e0076540801d92a2) (ReplayFast.packedGroup 5 0x3c000c30300030294000c1c9000334cc000c05500033504000c2350003141c000c21100031454000c261000305d4000cc9d000316ac000ccb700033344000c43d000334f4000c5030003144c000c1a700030674000c001003b29ec00ecc09003b0f7400ec471003b36bc00ec0dd003b0f2c00ec3cf003b065c00ec239003b38b400ec257003b082400ec2650f51003e54c800f9522003e001800f8026003e54d800f952e003e540800f8012003e541800f93ca003e2a9800f8996003e1fd800f804a003e11e800f8b82003e6a6800f800e003e00f800f99c2003e798800f9dfa003e78e800f801e0d4200cca970033004c00cca9b00332a0400cc9cd00332274245401794f6005e54b80178bd62a62002ca91000b00a4002ca99000b001400bc951002f0eac00b400f9532003e001800f94f6003e0078019805632ba007c01b001f08cc007c50f001f03e4007ccd5001f09ac007cd47001f142c007c517001f002c007c5a9001f1334007c013001f2a6c007ca7b001f3024007c3dd001f11c4007cdaf001f0084007c131001f0984007cc9d001f32dc007ccd1001f10f4007cd43001f141c007c515001f0bcc007cdf5001f383c007cebb001f0054007c621001f02fc007cc35001f0f2c007c00f0033144c00cc3cf0033140c00cc2391a7d0056540801594f600560068015952e00560098015953600564528015886a0056188871a8013001c004c01f00132a44004c01300133cc4004cefd00132a64004c00300133c74004c35100132a6c004ca97001300a4004c02500132a04004c16100130974004c01900131674004c9cb0013002400ac101002b040c00ac741002b0eb400ac08b002b001400ac36d002b0d9400accaf002b039c00ac011002b02e400ac23b002b2a1400acd77002b170400ac291002b005400ec3fb003b106c00ec1cf003b048400eca8d003b380c00ec01d005b00b4017c7bb186900b61ee802d9b5e00b6670802d802600b654d802d8c4200b675d802d839600b664e802d996e00b6668802d887a00b6699802d81f200b60fa802d99aa00b6135802d9a8e00b66a1802d8a1a00b628b802d826200b6119802d8a3600b6138802d8b5200b669e802d8a1200b606380ae803b2a1400ec303003b111400ec1c9003b030400ec1f903fd0026012800984ba00260038009803e002600e80088033009400cc25d0033001c00cc01f00330064016c01d005b08ec5424019804a006612e8019800e006600f80198026006654d80199522006654c80198006006654b8019950200663a08019875a006653d8019891600660068019882a006600c802d856a00b611d802d8046)) (q (ReplayFast.packedGroup 4 0x2e10f800b8b3a01f2002ca7b000b2a5c002c5eb1531000654c8001801200062658001801600067018001951a00066bb8001800a0006000800d89860036548800d80060036009800d9536003654b800d95020036541800d93ca00362a9800d800e003600f800d94f60036006800f8032003e00b800f86ca003e011800f8b3a003e1f9800f8542003e3718386800b2a64002ca91000b000c002ca97000b001c002c01f000b0014007ccaf001f0024007c4cb001f1704007c4cd001f004c007ca9b001f2a04007ca83001f2794007c553001f3534007cce1001f3cc4007cefd001f3c74007c351001f02e4007c0cb001f1a3c007cd33001f3aec007c621001f2a3c007ce33001f29ec007cc09001f0f74007c015001f11c4007c4bb001f36bc007cc35001f0084007c5d9001f072c02f400b8026002e54d800b9532002e548800b8006002e004800b9506002e0a98a7a800335dc000c00900033534000c00700033384000ca9900032a44000c0030003004c000ca9b00032a5c000ca8100032a0c000c9e50003154c000c4cb00030fec000c01b000308cc000c50f00030094000c23d0003007c000c005000332bc000c0f900033354000c26b0003351c000c50b0003145c000c00b00031704000c4cd00033cc4000cefd00033c74000c3510003) (ReplayFast.packedGroup 3 0x227000329f4000c02700032a44000c0070003007c000c00900030004001c01300072a6c001ca8300071f54001ca8100071cbc001c01300072a6c001ca990007000c002ca97000b2a0c002c9e5000b29ec002c00b000b0064002c8a50921000654c8001952200060018001952e00060038001803e00060098001953600060048001950600064f28001950200060008005800a0036006800f8586003e2ce800f86da003e1b2800f81ce0042006ca91001b2a64006c003001b2a5c006c8a514f5002e54c800b8006002e009800b9536002e54b800b9506002e53d800b93ca002e012800b87ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000000200000000210020010000000000010001000000001010000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000200000000210020010000000000010001000000001010000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000000200000000210020010000000000010001000000001010000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 52, 60, 96, 112, 160, 173, 184, 189, 225, 252, 256] 0x11000000200000000210020010000000000010001000000001010000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
