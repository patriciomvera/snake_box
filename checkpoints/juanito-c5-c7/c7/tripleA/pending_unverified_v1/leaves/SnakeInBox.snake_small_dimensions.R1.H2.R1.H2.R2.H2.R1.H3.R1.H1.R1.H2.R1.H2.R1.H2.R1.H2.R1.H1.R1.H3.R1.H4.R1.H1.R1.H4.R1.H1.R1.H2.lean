import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb7d68236)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe3dc024e)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e23c44887) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1c230450821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e93d0)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc38841) (leaf 0x1378be))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xc357f2fc)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12b8a6)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a22444788d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ce2a453887) (leaf 0x18c711620))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x103e00260)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 20 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1fe2043f83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbd5732e4)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe95cb252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15623c4688b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd5da4246)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xfcdf23e2)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x14621441803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xca58d240)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xf45e1258)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10960b414)) (leaf 0x1c2364688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 25 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1fa2043e875) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11c888)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x143856))) (.fork (.fork (leaf 0x10215d) (leaf 0xe6dc6250)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a444885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x123896)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe21a428849)) (.fork (leaf 0x1c62cc558a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xfadee3da)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x10a181) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xc6d8630a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x9a11406805)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x2023fc708df)) (.fork (leaf 0x1131a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x106e06262)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 63 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc057923a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x64048)) (.fork (leaf 0x1762744d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xecdd2254)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f23d46c879)) (.fork (leaf 0x13a24446885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a25446885)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1005f925e)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1e23b458871)) (.fork (leaf 0x18a2944a885) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xcdd94242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x12d82a)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2744a885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe0dba24c)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4d622c2)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x1338b6)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d239c648a9)) (.fork (leaf 0x1fa2043e87b) (leaf 0x134838))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb956b2d4)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e25c49817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe55c3250)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19222443885) (leaf 0x126645488))) (.fork (.fork (leaf 0xb214424845) (leaf 0xd259d338)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf95eb3d4)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1131ed)) (.fork (leaf 0x1021f438841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10a20c02803)) (.fork (leaf 0x13a26c4a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf0dda256)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1a22c44888f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdb5af35c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x105603262)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbe57523a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5d03a)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda19431825) (leaf 0xeb5cf252)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1962ac4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2a452885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e220438831) (leaf 0xfe5f525e)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23bc768d1)) (.fork (leaf 0x14a25442883) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422805) (leaf 0x121812)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x13a2644a885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11a884)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x10a60d418)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 25 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1f23a464869)) (.fork (leaf 0x1fe2043f87b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b22844c819) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd4da2246)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xfbdf03de)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x14622c42883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x120810)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12c8a8)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdd5b3364)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0559232)) (.fork (leaf 0x1d22a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x108609264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021fc3e871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x11e88c)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xee5d5254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x13a2344280d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214424811) (leaf 0xd95ab248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x101dfc260)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf75e73cc)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe1dbc24e)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6d662ca)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10ce12266)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 20 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 26 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb85692d0)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2644b817) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x125e44486))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1da2b43682d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xf8dea3d2)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1021f43c871) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xc3d802fe)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744d81d) (leaf 0x148860))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf05d9256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1a224447889) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdadae24a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e29c51887) (leaf 0x158900))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1318b2)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 2 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11d80a)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x5a034)) (.fork (leaf 0x1762744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xea5cd252)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23dc74879)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd65a5246)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1021fc3886f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x12f8ae)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10d1ef)) (.fork (leaf 0x11a22442883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcb58f240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf4de2258)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc778df)) (.fork (leaf 0x13a25449885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x109e0c416)) (leaf 0x400708de1b834050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1e23a4648a9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbb56f238)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023f4708c1)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c738c)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1922a44c889) (leaf 0x128649490))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd45a1246)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe21b42884d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xfb5ef3dc)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1fe3c47786f)) (.fork (leaf 0x10e21441803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc7d8830e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11e21c07807)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf25dd3b8)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdcdb2362)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x119802)) (.fork (leaf 0x1622a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x132834)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc157b2f4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x70060)) (.fork (leaf 0x17626c4988b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a27446885) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd8daa248)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d232454889)) (.fork (leaf 0x15229c51827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1308b0)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3105209411821441004) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xced96242)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x14226410819)) (.fork (leaf 0x1c23045089d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xf6de625a)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a25442815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12781e)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5d642c6)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x10c611266)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xba56d2d8)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4386)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15224444885) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19214424845) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xa213424845)) (.fork (leaf 0x1c62cc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xfa5ed25c)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xc5d84306)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11221404805)) (.fork (leaf 0x13a2544681d) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf15db256)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10d1fb)) (.fork (leaf 0x1a626c4a893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x105e04262)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbf57723a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x43)) (.fork (leaf 0x13a26c4581b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12a8a4)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f23d474879)) (.fork (leaf 0x13a23445885) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15229444885)) (.fork (leaf 0x1ca2b452885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xff5f725e)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23bc688b1)) (.fork (leaf 0x18a25444885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422805) (leaf 0xccd92242)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x420740c815)) (.fork (leaf 0x1c23045089f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf5de4258)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb4561234)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x10ae0e41a)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1fe2043f86f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4708c1)) (.fork (leaf 0x13e2744d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1298a2)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x11e23445883) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3246)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a29451885) (leaf 0x153876))) (.fork (.fork (leaf 0x1e22043886d) (leaf 0xfc5f13e0)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14624c42883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc958b240)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x11e22c0780b)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf3de0258)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12689c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb155b2b4)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x108e0a412)) (leaf 0x1c237c6c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 25 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3c871) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xc257d23c)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xeedd63aa)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x102dfe260)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd0599244)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x15229c14827)) (.fork (leaf 0x1c230450899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xf7de83ce)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x10e195) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe2dbe24e)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x11b886)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 5 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 9 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb8569236)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c124e)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e23c43883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xe21b41882d)) (.fork (leaf 0x1c629c528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x2022043f871) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc3d8023c)) (leaf 0x3603c0600b115c2b048030))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744d88d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xefdd8256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ce2a453827) (leaf 0x158880))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x131832)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 5 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfe1dc3785f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xbdd742e6)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x54028)) (.fork (leaf 0x13a26c4988b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd5da4346)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1021e438869)) (.fork (leaf 0x15a2a452885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e220438869) (leaf 0x12f82e)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x14624c43883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xcad8e240)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12223c0880f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf45e13c0)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x13225449885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdedb636a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb2d5e2ba)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x109e0c264)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 65 [67, 73, 81] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 25 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1fa2043e85d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbad6e238)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023f4788c1)) (.fork (leaf 0x1b22844c895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe75c7250)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15222442809) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd3da0246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xfb5ef25c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fe3c4778af)) (.fork (leaf 0x14621c42883) (leaf 0x11d633270))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc758730c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x6a0940a805)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf1ddc3b6)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1a626c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1622a4538a5) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x107607262)) (leaf 0x1c237c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 10 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11662526c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc0d7a2f2)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x6604c)) (.fork (leaf 0x1b62744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xecdd23a2)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d45c879)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xa213424811) (leaf 0xd85a9350)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a31446885)) (.fork (leaf 0x15229c51887) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3105209411822042804) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xce595242)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13225c0c817)) (.fork (leaf 0x1c22844e891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12d8aa)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1aa2744a885) (leaf 0x140850))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe0dba372)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb55632c4)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10be10266)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 26 2 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0x10f617268))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb9d6c2d6)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1922a444887) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e244)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1021fc2083f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12e8ac)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1161ed)) (.fork (leaf 0x1021e438841) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x9211404805)) (.fork (leaf 0x1422744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf0dda3b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1a625c4a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ce2dc53887) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x105603404)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 18 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbed7623a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x60040)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a824)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f23d4748b9)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd75a7248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13225444885)) (.fork (leaf 0x16a2a452825) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xfedf625e)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc768b1)) (.fork (leaf 0x12a23444885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x121892)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a624c29813)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf55e33c4)) (leaf 0x1151d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf216424819) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb3d60234)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x10ae0e264)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 25 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbc571238)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e4708c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x129822)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1141f7)) (.fork (leaf 0x113189) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd4da2342)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x15229451885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xfc5f125c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11621441803) (leaf 0x11e635468))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x120890)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd212414809)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf35df258)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12681c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264)) (leaf 0x1c237c6c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1021fc3e841) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10613f) (leaf 0xc1d7c23c)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x7f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d53a8)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x19a2b446885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xd95ab354)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x202384608a1)) (.fork (leaf 0x16e2a453887) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1025fd260)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124641274))) (.fork (.fork (leaf 0xae12423807) (leaf 0x122894)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c628c31823)) (.fork (leaf 0x1c22844c891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf7de825a)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe25bd24e)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10ce12422)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 26 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb8d6a2d2)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e25c49887) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15222443885) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212423845) (leaf 0xd259d244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1021c420831)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf95eb25a)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1021f43c841) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xc458123c)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf05d93b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622844888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e29c51827) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x104e02262)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 2 4 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 5 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11d88a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x5b036)) (.fork (leaf 0x13a26c4981b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd219431825) (leaf 0xeadce252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x2023e47a879)) (.fork (leaf 0x15626c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x15a2a452825) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c428831) (leaf 0xfddf425e)) (leaf 0x1c236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x114a27)) (.fork (leaf 0x12a22442883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xcbd90240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf4de23c2)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11a804)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x10a60d264)) (leaf 0x400708de1b836050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 25 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13583a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbbd70238)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023e4788e1)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe7dc8250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd45a1340)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x152874))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfbdf025c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12622c42883) (leaf 0x11de34466))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xc8589310)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xb21240c809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12c828)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdd5b324a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x119882)) (.fork (leaf 0x1d22c4548a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 10 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1021fc3e879) (leaf 0x11762726c))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11e80c)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x73)) (.fork (leaf 0x17626c4981b) (leaf 0x14785e))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xeddd4254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19a27446885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa352)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1422744c895)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1015fb260)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xcf597242)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0xf75e725a)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12789e)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb65652c8)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10c611420)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1d2394648a9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11c808)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x2023f47c881)) (.fork (leaf 0x16e25c43817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5250)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15226444885) (leaf 0x13b846))) (.fork (.fork (leaf 0xd216424845) (leaf 0x123816)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x19231c24847)) (.fork (leaf 0x1c629c51883) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xfadee25c)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x102181) (leaf 0x138840))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xc6585308)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x5a09406805)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf15db3b4)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x10ea1b)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1c2364688c9)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x106605262)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbfd7823a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xec5d1254)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x19a2744688b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da834e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x19231444885)) (.fork (leaf 0x15e2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xffdf825e)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4688b1)) (.fork (leaf 0x12a22442805) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcd593242)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1322540c815)) (.fork (leaf 0x1822844e899) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xf5de43c6)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1aa2644a885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe05b9370)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb45612c0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x133836)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 17 2 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 19 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x42004)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xe8dca252)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13623c4688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd55a3344)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a29451885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xfcdf225c)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x12621441803) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf3de03be)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3ec778df)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde5b524c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0x101177) (leaf 0x10960b264)) (leaf 0x1c237c688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 16 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3c841) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc2d7e23c)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x11419b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12b826)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd9dac356)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1822e4588a9)) (.fork (leaf 0x16e2a453827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1035ff260)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23d45a875)) (.fork (leaf 0x12e23c44887) (leaf 0x124e42482))) (.fork (.fork (leaf 0xce12423807) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe21a418829)) (.fork (leaf 0x1c230450891) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf85e925a)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x114195) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb7567236)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x10d613424)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a6f2cde515713e2e56e8adb14f225c453d4f859f023e145444f819f023ddc5394f819f0237ac5314f819efa3e045294f879ef23e1a7becf791efa29027bccf791ef628b27bccf791f123dd450b8a19141e284450089ed13ce25344f44f879f0e3df47c08f851eee37ac56c8de515722b5c5618ac11482294c5318a7315122a8c5418a8514f229ec5388a6114a228fc51b8a3901b2151c4904de59f0a3de47bd8f7d1f0237ac7bb8f7f1bca3e0c5438a17154228b455d8a41153a294c5418a6314e53e167c28f7714e93e167c28deb14c93e167c08f8514a93e067be8f8114893df67be8f7b145d3df67bc8f7d14393de67c48f7914053e264fd8f4913f93e0e7c18aa89f0f3e1c7bb8deb1f0a3e047bd8f7d157a2afc5548f7f154237945438a7514ca29545228a2f14363e0e5078959142137965548a7912de29ea7bfcaa9151e25cc5484f879f0e3e047c28f771bd63dec7bc8aa5154e2a3c5488f7f145e291452a8a6514ea2a1c5448a7914e6298c5298a41145a37945018a170136283a6f2c9fb1bca27f27bfcf7d1ef2286c50e8a11140639f44fe4f879f0e3ddc6f58f851f023dec7be8f791eea2a2c5468a7914ea299452a8a43148a28dc5178a1b143a283c502800d13ce27b27c0cf7b1f0228c27bdca251e96289a7c3cf771f0e29da7bbca691eaa29aa7c3cdeb1f0e299a6f5ca591e9a296a7c3cf851f0e295a7c2cf851f02291c5248a37146228946f58a269f0f3e1c7c28a4a9f0f3e1c7bb8a349f0f3e1c7bd8a229f0f3e1c7bf8a0c9f0f3e1c7c189f89f0f375c6ea89e49f0b3ddc7c08a329eef3dec7bb8a209ef73dfc7bd8a0a9eff3e0c7bf89f69f0737546e989e29f033ddc7be8a1e9eef3dec7bb8a089ef73dfc7bd89f49eff374c6e889e09efb3ddc7bc8a069eef3dec7bb89f29ef737446e789de9ef33ddc7ba89f09eef373c6e689dc9eeb37346e589da9ee33dc46ca4f739b263dc649b8d909ecb3d9463a4f6f9eca31ca7b6cf6518e13dae7b28c6e9ed33d946364f6798d63d964968c689ec700244d0800a9ec300244cf800a9ebf00244ce800a9ebb00144cd80069eb700144cc80069eb300144cb80069eaf00244bd800a9eab00144b580069ea700044b480029ea300044b380029e9f00044b280029e9b00044b180029e9700044ae80029e9300044aa80029e8f24e449789469e8b24dc49689449e8724bc49c89429e8324b449b89409e7f20ac0054f3d9052002a79dc82700153ce6412800a9e6f208c0054f359042002a799c81f00153cc640e800a9e5f20040054f2d8ffe002a795c7fd00153ca63fd800a9e4f1fe40054f258fee002a791c7f500153c863f9800a9e3f1fc40054f1d80161fbc0044f1b80161fb40044f198f72001a78bc7b7000d3c563da80069e271ecc0034f118f62001a787c7af000d3c363c880069e171e3c0034f098f1a001a783c78b000d3c163c480069e071e1c0034f018f0a001a77fc783000d3bf63c080069df71dfc0034ef98efa001a77bc77b000d3bd63bc80069de7001c3bb80049de3001c3ba80049ddf001c3b980049ddb001c3b880049dd7001c3b780049dd3001c3b680049dcf1d340014ee58e96000a771c74900053b8631380029dbf18940014edd8c46000a76dc62100053b6630f80029daf18740014ed58c36000a769c59500153b462c9800a9d9f16440054ecd8b1e002a765c58d00153b262c5800a9d8f16240054ec58b0e002a761c58500153b062c1800a9d7f159c0014ebd8aca000a75dc56300053ae62b080029d6f157c0014eb58aba000a759c55b00053ac626e80069d5f136c0034ead89b2001a755c4d7000d3aa626a80069d4f134c0034ea589a2001a751c4cf000d3a8626680069d3f132c0034e9d8992000a74dc4c700053a6626280029d2f130c0014e958982000a749c4bf00053a4625480029d1f129c0014e8d894a000a745c4a300053a2625080029d0f127c0014e85893a000a741c48500053a0624180029cff12040014e7d88fe000a73dc363001139e61b080089cef0d7c0044e7586ba0022739c35b001139c61ac80089cdf0ce40044e6d866e0022735c335001139a619980089ccf0cc40044e65865e0022731c32d0011398619480089cbf0c9c0044e5d864a002272dc0090646002a72cc0090642002a72bc009063e002a72ac009063a002a729c0090636002a728c2ff0009393e17e80049c9b0bec0024e4b85f20012724c2f70009391e17a80049c8b0bcc0024e4385e20012720c2ef000938fe16e80049c7b0b6c0024e3b85b2001271cc2d7000938de16a80049c6b0b4c0024e3385a20012718c2cd000938be16580049c5b0b240024e2b858e0012714c2c50009389e16180049c4b001416080069c47001415f80069c43001415e80069c3f06840004e1d833e000270dc1190011386608b80089c2f04540044e1582260022709c1110011384608780089c1f03dc0004e0d81ea0002705c0f30001382607880009c0f01ac0024e0580d20012701c0670009380603280049bff018c0024dfd80c200126fdc05f000937e602d80009bef000402c80029beb000402b80029be7000402a80029be3000402980029bdf000402880029bdb00f40004deb807600026f4c0390001379e01b80009bcb007c0004de3803a00026f0c01b0001377e00c80009bbb005c0004ddb802a) (ReplayFast.packedGroup 6 0x38c490513386e6064a898c15d02523842897cf9b0a2a41ac056512d844e0884114893b125222ec479512b927622ec36a88fd11e544a61488930a24f15544905125888e093a891c22304b54486427884d1e8d447e3f18934a23b07cc493511b8af215d4127511990b2217c7a351179252248429485531d121b1288ac51f0a5224fa889c22304ad444649090b51e8614942aa50538b62414a887cebb0f8624fa886c75f0ec60eb2885c5790aea0952884c9350fc627443f45107837218c4224824ea20b247c25b870908e5440e1118254a2030ac41d650ff924e08d487650fd825616ac49150fb835e0dc422483aca1f308ac11190b70c9224a287bd0bb076943d627885a90cdd43ce0d78371032543c63d690ef85da24c2876c1f1124d3ee64808fb8a1d724c43848491102e1d5c38e50e9924215d42a750dda1ba345286dd0db1ac5439e86e8d16a1cb437468c50e3a1b63592870c92121bf14bc2a950dd9a223d6c68950db9abe3d846b050d9924e089c0f850d5a1aa248a86bd0b51e86193433750718bee41c286acfbf12fe0582869c227124e089c111822b125219243425089a11234a2868d0891a55433e8448d2ca19b35fc1c88d80a19741dc31d8fbea19321e443d90c783aa2492862c9210a9e154c77d8ea11e85430e0d78256a1833d6c7a050bf9ebe0caa85ec9210a66154a85dc38506fa3d1285cc6d50e0542de3648928a16b139c27b8f42a16707e449350b1924a0eec0ea50af927610b483f83851e8942b61f081d0a15714c40668928a15324842b88552a14f24ac2b786faa14b0edc4bf83b0a14724ac2ba891b0df5428649a85751236427e3ab87e2a13b11244208441127622ec839509b92620a544c88296a1330a54498509785ce0b8c7a050958d9e1c0a849c92b1206424636e87029f9b24a449386571f99423e2df814f124d42360ba83690329422e7af8379065542266928f5d1a4d421e491848f0b3617c2842c57d0d421bea841c3bf110a249280fc601203d4206113825aa0ff10b473a8430a0fb06ec494507b923e01dc099800ea0f31f247a15077835a18f4491507591e224ea839c90f11b541c62f98f469c23248c0ae815f1c2241be7358f44a0db1e843cc8f42a0d700ac249891ea09f1e5482750699246419e1ab906580620572827c93b11f21e7c827506390860dd449950619ce639dc1da505f876a26541d7505d9e0e416e74f8f42a0b3249c34386810c9a415e7838f42a0ab1ef47a150538b7a3d1a828c5090d09413e7a187bd209b22e4478504b900e20347a35049844208c47e4504783560eb2822c5f50bf63d1a821c47b123d410649a87bd0fcd40fe3b18934a07b224c446892707b224ea81dc30d0fc61d5c499503980e6075281bc4bd126540d62d285991e8d40ce09d8192a06315d4490804700e2038a817c3fb119224ea816c199205705bc814c1751e89409e49488c30a761b22812c7ab0f521e8c05680311261408e0268932a04310cc49d501f8c0605c47a38f611e8940760ed8924a03710c449d50199256040c37d50178df624aa80ac87f078a2492809c92b036e095a808cdc91bb1403e6e38dd89f433e84678500d9f4233ba805cfa119d940267d08cea9f3f3e7c5d850079f3e2eba802cf9f1759400e7cf8baaa0033e7c5d44fff9f3e2e9a7c3cf8716793e3e7c78b269ffb3e3c5924ffb9f1e2c8a7fccf8f16413fde7c78b1e9f173e2c5804ff59f162bfa7f9cf8b15f93fc67c58afa9fdf3e2c57c4f859f0a2bba7f6cf8515d93e067c08ad09fd73e045674f7d9efa2a6a7f4cf7d15313e767ce8a7e9fcf3e7453e4f779eee29ba7f2cf7714d937ae6f58a5e9fc737ac52e4f799ef2293a7cbcf9714793f867cb8a3a9ef73dec5154fdf9ef628a27c4cf8914013f767c489fe9eeb3dd44f74fdb9eea27b27eccdcb13b13f5e49c88ca9fab24e444c4fd3925e1c627e8c9390cbd3f3e49b83dc9f9b24dc0e74fcb83be24927e4c70312553f1e009891e9f8b19243288fc383ee249a7e0c75f12693efe0b289229f7b16bc2dc8f469f771a6c7dcc88b11693ede12a892a9f6b24a429788c30d893ece2da85c31e8d3ec649887590ece24cc7d7c26105213eb643c887b03b53eae45d88da9f5320e441d81250352064a7d3c08d004602e27d2c38307163d127d1c92500e6076a7d0cce71ea633a27cfcba31ea22e926f2cbc3038e2f127c2cf8115aa3e146f24f99812a025c4938f410a223d647a14f819efa3e047cc4f859f023e145514f7d9f3a3df45404f819efa3e045424f9d94f229ec7cdc075124213d403c891e9f332a7c55a8ab71efe2a627becf7d1eee29c27becf7d1bd629827becf791efa29427bccf971ef228fa7cbca3714723e4602789210972012c48f4f879f1e3e1c5944f8f96363d5c58e4f879f0e3e147c08b17160a3e547c78ab915422a8c5478a83013229e27c7cf8b1f0e3de47be8deb1f023ddc58b8f9516322c047c98aed15a63e3c51f8a511f2229845388a849f2b2c1c582897515513e4e5838b0515b625e456e4f919ef23df46f58f77160e2c145698ad515822b0c55a8a9f1f1e28fc5288a6114e22a0453c8a7b01a615044904f8f95862b045838b05146e28e406a854312413e1e7c58f8716053e2e57a8f4f15ed3e1e7c38f811f0a2bc45798adb15ba3e2c5418aa31bca2b4c7c6cac112ee)) (q (ReplayFast.packedGroup 6 0x248c0db8353077239d40189130a4b7088412b52579026206c1d65253a4a61ea449a518d82464832929d2530812103420589a7126a1e7c4858795231a06bc7ba925724b64784080925d123e04cc864525d835e102489b923b12520fe449d8fad0402095c91b86a3230e1c1a8f0c25b049e45c431d86a30e0d496608f925923c1496e1d683b1067e0d1c73a8f452326047c92cce1b03c1383607e80b31c1a096a92bc1af1eea1e8c3ca879f05da3e6c039806d00f6155492b923b1f2224a4879819707fe0ff408f8135040e3d047a2825b067e09e40528292a31b0bb449a9253231a39e448f52578f2a1e7c2a785510fba442c91d892907f2495611082251276249c44588f09f0b179c2f8880723af3b247a351c1915e22a42f34e798b4622bc4548e79020201cc88380ad204a470273cc4091cf2227c25a87950f3e44dc2a7923b1d423e6c4948fad07f2080449d904f230e430a73cc1af1ee9463617689350f461e543cf802900ee02b405881010212463489482931f5a099c1308e3d1c0224cc7a084bd1eba43128c6c40d0816103c19f8347231a12f42a9923b1f5a43244948e1507fa3d128c6c933231a09847268e7923ae0a5c7a28e3d02463e147a0525390f22492928d0530be1493e29790b6a49b1ef43f2524b924a19bc87a85a12066247a924cf3b1e8d491e49d83f91251491675290b6a4873a9c75590b6a483040491fc073015948f68588e15203948ee292852f1e8548d60e19234a47304cc48f52378c7e18ec12b5235823e460a919c477123d48c611486ed124d47e6499919d097a248408091f8a45f249c7a390530cb21a1a916c5a70b42431a915c8fb11b548a649189250d1a17bc4409052a44f04142bc89209fdb24944e3866e9f0b07240f04fdb9242155489b8f9b123e04cc0f04f758aea15e41274f958eba1d6487d516d924245b40748f8b81923d027bdc91f0a6a3a1c7a184791df211f27cbc1bb038e249c34c888b1f27414c3434f839f062ac27c3cf871f1f3e3c7c98f7d1f3a3ddc6f58f791f2e3dec7c48a15141e3e2c5898b051fd2027c5474f939f263e047c58b131f2a2ac27c9cf8b162a3fd45898f9315d13e0e7c18f7f1fd22aca7c1cf831f1228547bd8f971ef237ac7bb8f9d1efe2a527c4cf891eea3f644eb89d51fb6279c4a489e89f173e2c7c28feb15862b047f68adb12ee2b72912cbb320ee2ed2911d223125248944958c41044a30fa911d223127631043738c3ea44b31048b88c3ea44731048b78c3ea443341c7ac8d08a43f355c7af8d58a43b35a48e88d66a43735bc7b18d70a42f36ac6d692172433231449452179b5a454c6d5521590f6365a909cd9d207a367a908c1bb03b5465e4918817232d483e7a290bb06820eba906c1c303ad3c2645a8f090e3d482e0ea8924a413138c7a15207a1764082746ce8d1d0224fa8c9c3ad03320ec472f811f2325481681e888b2035480e63b870b18f14806013815ca3ff0224046893ca20f441c318892aa3fb1a1449351fb8922247a8fcc9211f2212ec89a8071123d47de7ae8f42a3eb193c0e58926a3e7048409c90baa3e319bc49251ef9b7636fa8f6c93b227a471c49586ed04a547ae10e8928a39b01cc8e651e984fe24f28f3c14102963d128f2c92503aa3f2c1e181bf1e81478e0d58125033147860d791df86e206628e3d1c71275477609980450335476e54785051521398e1d88e63075947660cd89610331475e04082cea3ab2cfc2df8b40a3a716ec49f518ba31606628e8c355103224c28e7c9330e8627343a051cd806202b28e5c473123d47261118221044a24ec49391c7911646fa8e2cf7b1f2d470e8058c9b19b632c466351a9924201148d451c18926179a8dfc8f31275458e49281bb22c546f64928125230546ee63b871118f146e66478c9104ee0a0c49e51a3a34646728dbc92922f63d040e28216a36b06340c383b0a367248489a80e700fe45ea8d8c5010a063d0a8d7c88b11ed46b60ca8983033546ae7c8804d233946a603e9134a34f23d449d5077836241dc49551a5836a0dc40cb51a3926626cc3a351a18c0605dc494519f927623bc4e588f4a33b1d0c499519b91de24ea8ccc5371e8545b6490806f018203a28b8d17122d9465e49185a30922179a8cac3b1075a39d48c9ce631e89464649a891d231f1d7c3f1518d92660a944a882a8a317253c0cb51899036204c1da51878daa1b7449481bb124d46164938687137219fa8c1c1dd124946063818707020a096a8bfc7cb0fc945f6492806d203945ee05f80c51e8145e60a3813f1e8945de0dd81cb0cdd45d649281bb03b945ce392872d127d45c611886d7125145be1158235125645b636f8926a2d70134071516992761adc2fb86a911e6221c7a35167819642ac7a05165926a1f9477e87e2a2c704947e551618286051449e515f8daa1c028aec92101ca25b4073515b923e11f44d78474a2b3249c0e581f6a2af0a8c499515582aa3d128a9c8bd080a24ea8a8c0ed124137ee48f8dfb1c0600ac7e3514f8aea24828a6c927229619440e58928a29707d449351498c92193c8a3c21b125145160938192a2870c3449a87e30eb224ca8a0c923026604dc48f848f0bcd44fe31b8706a27b24ec481888b0dba23ca89dc261054544e63ce87931e8544de49085551362154a739c1930336385c7398f44a26b) (q (ReplayFast.packedGroup 6 0x3e267c491c4a01f370c80752139b8a403a7eec9d51fb94a3e4eb8fdc9ee33dc49474f739ee6484a7b8cf7125213dce7b99214a53b4a7494c521fa43e486a94ed29d2535487e90f921ca53b4a74871521fa43e436a94ecd552539487e6a9921ea5474a8c94f52a5a54a4a82910d22125754a8e95190cea54b4a948685221a4424222951d2a31a454a969528d20a443488468f52a3a5464392952d2a521cd488691090dca547341495152a59a064a92910cd0124413d9e6298f66a5574aac94a52ada55a4a9a957d2af25514b0e96192bea58b4b1491152bda57a306c96052c797e64b1a7cfcf9f252d401e80392b6a00b401495c5003a0064b32800d001259d48969128b8d1ffd3fde5848ff69fdf2b7c7f74f799ef23e727f1cfe31fcd3de67bc8f769fc73f8c7f24f799ef237aa7f1cfe3149a3f845098fde9fbb3f747ec89eaa2a7454c90c50119b8240446de8dbb1b72403c6e289a91b8546068c09326a26344c44904f859f0a248a8b4c5f322d1435e86b89249ef73a2c7bd5073889241ca934c4eb24d14e469088924a4ab088c92a527f907249fa8c6d18d124947068e08922a28304948a0538fa2be24aa87ad0f512494496892892aa71b444c4955095a12a24aa842d08512553ec63af8fb0a7173e6c27d4e8d9f3613e2818c58120613b6676c8e8ca7131c0c495507fa0fe24ea7a9cf5305554e1e10f8928a70b08644945383885a24ea9c0c6cd12514dfe380892a9ea33d44314537d8e0a24aa9bdc6ff12554de637e892aa6ef1b0c49453758d8a24a29b9c6c712514dc61538932a6df0a4c498536d91da24ea9b5c55512414da6008891ea6cf058c491536582ba248a9b1c681124d4d863658928a6bf19fc493535d8d12249a9adc687124d4d663418926a6af154449053558fca24d29a9c7eb12694d463f38934a69f3d2c255534d8e8a24ca9a5cf5d0f754d263a08932a68f3d8c41653459eae165a9a1cf5509bd3e660438f98a6833d84401533f8e3e24c27a7cf4f01f14cf67ad82dea67710bc49d5339842e24a299bc42b12754cd621a893a9f9f40f47e753338e4224c2998c475123d4cbe0ec8924a65b075c4924fd5a07a3f527a6cf4d00b94cae128892aa6530964495532784ae24aa992c5ef12454c8e127892aa6430954495531f8bd2248a98ec5f112454c6e2f38922a63317ac49153178aa6248298ac54f12414c4e2ab8920a62311f448f530f88f2247a986c5ed12454c2e0748920a61303ac4905307854a24ca982cf59059d4c0e0728920a6031f8c49a52ff801e247a97ec71d1261475e79d91d6a5f7248497cc5750aa9407e0bc901ea5ef06bc1b68192a5eb070432b89269d9724a47648ecb0d95421e49185f1210e124c05652f3926a3dd43f152f18266064a977c197032605d40b78e5f1e894bb649a88db11be1faa975c2b112614ba6495891b125615d438052e78e7e24ca972c75f10e540be8a9902f12514b8e40788091e8d4b8604280931e814b7e49882eb1f5f0ac40148faea5bb08841138929117624ea96dc221044e24a47d5893aa5b32144429893ea3af3cac8eb52d792461a3482985eea5ab248c1a8815ca5a73d8419d52d19ea2068a8a6c64922993e267c48a14a44b48945db52cfa44a2ee2966d22517754b2e6048c0ca593302460752c79812302a962cc3118694b0e6188c36a58330c46195223a446311295fd223188d4af69118c42a443488468552bb9a5e34c290fd21f1ab5487690e8d6aa437486c6b95215a42a3662909d2131b41485e90b8daea57348945de52b7a44a2efa95acc0918214ace6048c12a563302460a52af986230e2956cc3118754aae6188c3ca553488c62452a7a446312a952d2211a194a8e9108d0ea54334bc699529f9a5e34d294ed21f1ab94a6e90e8d6ca533486c6ba5297a44a2f0294ad22318994a4e90b8db09f1f3e3c59c5291a42a366a947d2131b454a367c78b3a9f0f3e1c5aa528b907a408a944c11d025e3d12943c173007e46b2942c393072a3d12941cf91009a0114499891f0e121cfa940c83b106e408c0ca527f907620dc8118192a4fb1164229893ea4f700c4019871ca4f301341bd8192a4ef248c05b81e902c949d6492901503a9493649a88fb249940ce2d485a1123e01148194eff8b52247a77ec93b1dfa3bfc47852738f4e24d2929c9251f4601cc0f280b2a4d706bc49a887924d6494c49084090816269c207879f0f521e543d5810100e6096c12780e9016640748b8820903ca24a4493865724e342dc8139198a4df248c409926d8c76179a935c879124949a64928f9b09d248e40ea5267891e247a932c88b1275498e8298f470b3617aa92ccf91009a153a930cf2b1e8d39e603d8f40a4bb12d40cb51e1879e0fca8fcc2012305494e929899105620aec49a87a90f2a1eac8fc8923126a1ea449991e10f561e54485879f0812103420581af1eea1f9492e891f096e39e443c92611f36139486492591e8604d43de8f0f1276468c85d8837076949862ac854f24760404039892904b6080480e525f9d5e3d0a92ec077026643228f0c879124944c649a87e50a9e154c78990b4a3f324d44858409081e06dc7ba87e523f244c443c8924a263103409281931f2243247cd80730a9d47e649984bd108247e47878879218a249408091cc9c23248c0ae812f1c21494e9298409081a) (ReplayFast.packedGroup 6 0x96a87ed0fd026e2492a1ec25d2609450e8a187a9126944ee49982b1227550ee19f943985620ecaa1bc93520aa4d42a1ac921096a13a498a5433926a1d549805431926a41549a8542f927645bc9c1542da2de24eaa15c931056244a2a14c249202d509e05490c6a84b283c0198a10a3eb2f0c8fa8bc4a84736047d28d7ea82b32fc65e94150e4e24faa10cb4102922cfaa0fc265217d47a613a91e89c6324c49b7912904f238c2a04c173281145560cb92d1007e24f282ac7c520a9423e8479154a83b3d5c88c541b9cd23d1289dc933009244eaa0cc923100e22d47979324a82f2b0c0638ac0a82b32fc3988cbca82732441408c8ea8233bec7a18ea31d4a4d12a07c0a31cdf452c73790b2a27744ec4994ec3924a168c2d3891f00fa4cb2762cec51d864d82a06c59d0b5a4482a05cec51d824d6a82bcea720ad502601f8194a467247c91989b32621501e44591fc9c33386483753cf9f224f3aa02d01f26e5500e45a887711223d0a9ffc80527fd50060de8fcaa7ff202c7a353fd837a460a9fdc88b124d48262779208a7f3491c7e453f78e9e24fa9fac33d068a3d129f9d247124d4f8e69b93e31a714fc66c091191afd4fbe7a39121110e46fa9f1c7d727c54fb6491848f24dd4fae6c088551afd377e0b58ddf12794fa613490bea7cf221c40288b4a7cb099c7a053e38faa3d0a9f0c92927bf407c9b053dd997e1cac65e53d9994232749cd93d8a7b70d4c1d653d9996a32c46658cc71ffe4f5e9678cfb19f24e747f08d4b1eed491e36786dd248d4f560b48f44a7a70fd41fe93d192761b544944e319c623d029e7c6150325432e83b89232196256c9b353cd924600c41a99364a79724ac2249322a79344349e3c2bb12614f16499875d25cd4f0e259893ea78332ac66253bf995633027b3cc7d19253f8e7f18c989ed731f464c52bda57a3daa94ad2951ecd4b1e95e8f66a5932f6c96450d1a1a24b1a7bccbdb258d436e86d8bc8a44b48945e4521da43a2dda90dcb5d16ed4a6e5ae8b7ca19f2cc45a24ff796622d2a90ad2151fed3fbe7f78ff6a5734ae47f1cfe32447488c94ad29521134224868d0d1219e436e86d90e3a1c6487690e8ff99ff24a6a898d16522613fe67fc921524353dee29c8f7aa42b3e0c90a525ba4b624aa7c4cf891ef14e867c493a09efb3e247be53a39f124e8a95ccf8925713f8e7c48fe2a4473e2491152959f124a52844cf89211143467c490d0a19f3e2486750db9f12436a871cf8921c548767c4921ca5373e2494d4ff99f123fe290dcf89243548567c49214a38b3e248e252919f124a427c1cf891f054e967c493a49fd33e247f453bd8fb21daa9ddc8670e354ee64338608a76f219c2e853b590ce126a9d9c8670c8d4ec64338848a75f0c6408653ad919e23329d5c8cf10c94ea64678660a74f101c1ef4f81880e03427becf7d1f014e8e7be8acaa74b3df49d24fe99fd24e8a9d0cfe9274147168e28ac6a5234a445634f799ef22b1a9d2d1c515994e8e9488acca7433de45664f839ef23e0a949d2931b6d3dc66c38f70a73f36147b84fe59b0e3f927efcd851fc94a7694e8d7c9eef3ddc6be52a3a5463f7a9ced2a31a813f9e7f38d409f4333447d04f9d99a23e729cdcccf1f394e666528cb8a72f328c65c5395994a32ea7b2cf6519194aae7b28c8aa56f4adc64552b1a5624aaa95fd2b1257d437686e92bea7272f4c5f5521997a62fb27cfcb871f3d4a665c48f9ea5772e2495d4f879f0e2dba7facf8716d93fae7f58ff49f033e0494c51c5a38a2ab27bccf7915594a467bc92909fb336e46df4fdd93ce3f72947c9e7251d37ae4f4928ea43f487c6bd52a5a54a37aa7efd2a51a853f869528d3ca443488469d4deba44234fa7bccf7915293df67bc8f7ca38b3de48e252939b524a4a90bcda7242d3dc66c78f709fcb36347b84f739b163dca94ecd5125393dde6a7929ca54733fc9514fe799fa4a8a7d0cce51f413e766718fa0a01b33848064fff99be4032805ccdd20154b3e66d900aa013336480452cd99ae402295cd2b919293f8e7f18c7ea5733f8c63d4f6598ce3d9295bcc651ec93dbe6318f6ea52f31847b74f6d98be3db2960cc5d1ed93dae62d8f6a9ed331647b55223a4463da27b3cc551ed13f8e7f18f66a4473f8c62b52ab985e4aaa95fcc2d25554ab661592aca55330a495652af984e4aba953cc25255d4b0e61192c2a58b30849615295a52a4b1295ecc1d25893f8e7f192bca52b3f8c60f52b1980e4ac286ecc0525614ace60192b2a1cf300495952b597fe4ad2872cbfd25694b265fd92c8a5972fe49645089a1124b2a963cbf525953f8e7f192c6a1132fdc7f1cfe317b143465ee8fe39fc62f1a867cfe317953e7e5cf8f9ea5772e847cf5007973a401a950cb9b200d40165cc9004a53f2e5c8025003972a400a800cb932005436e86d9000a44b2e3c8004fe39fc6489286dcb911fc73f8c5ba50e396f23f8e7f18b5aa43b2d7c7f1cfe316854a6e5a38fe39fc62cba7fccfe316653ff65888ffc9ff72c3c7fd521ba4363fe27fbcb0b1ff13f8e7f18ff6a4373f8c5864ff595d63fd294ccae91fe93fce5738ff29fe32b947f95215a42a3fc27f7cae11fe13f8e7f18feea42b2b8c7f1cfe315893e0e7f18ac89efb3df47c14fe99fd23e0a7f1cfe315554a465578fe39fc62a4a8e2cfe3152d)))) (q (q (ReplayFast.packedGroup 6 0x3ffc67d939d1eee352c7f08cf9259e331c6648cbf197a32b414c8c971e8232441428c8ea0af3c4c82b54e596923fdc5a08fef0ce22a447c454e38b8e3d1aa6fc70925cd529670e8e1b046e3f34856d0ad047549ee384927aa98f24aca6381a9294a537ca7189270d321a444928125279a24c4a6d89332266536c49992591f364322a71c92b0352538c9949479020224eca72887912495396a6488791252049443d9174a99322bc43b94c928d1538e1108929044e24ec11492dd10f622bc4e38877237a50c449285252959537ea6f88791249538682a888920e9537e490812500e64322a6ec1e52965536e49a87570f464c02a6ccf4125c206fc8a554d7826a407aa6ac7950f3e48eaa69c9350a4e14cc8b38f591e8653463ca9430a98724944938929037640a4a61901ca98f531c0d7892aa99f07040dd9374a997248c890859b299552b60e081bb216d532e8eb85ff2995531ea529467123e22bc4918699124e1a7c49294c7265252b44908073295e44d2a56c92b26524c8c4c5893b28ce247c43b887b295953369b98ecf216d52b64958221125208a496e8925295a1494a1854cba61a4b66246848725b1531e43b88af12461a64493892b02022484a3494c7044e088449d892929931494a1854c7915e24ac0808921126a4d44491869f0d3251a4789892510ee249ca5087c528f224ea942cd81250a35faa62d27d2689530e04c8e6ea94b529443c8924a98320dc41d89330326012492c94bf89e2247aa52d4a512560494864807312423e6ca33891f035252dc98a54bd8cba4142a5dc93b2973088c49454b79f2212dc8998932a95743247cd887910f6460c43b892128d24c5491d8f91125207f40cd54a9888224eaa30c9350f46463aa52d4a510f22492a57c04d295e24caa52d4a51256518449194a9295624848d48073123e44d40268933035e52bc99454b5870e0dfc7a254b38166255c05b54b181260b8c05954af80e621ec43c8fad24a6079487880b712ae43ac49a54ab927624aca5592dd044248c4494887b10f221dca33891f295a48ec2928efd286152b689b90b703823e8aa55c92b035e4ca2a54c92b28c2089ca3c54a7926a1e5445a8f0526a15296a519460a93b01dc0998fcaa94724ac49a8101124221e443b8925294624eca4e88a920824d443e294a4a93b24ec43c892510ee0404490949d116a41049a88f05294b51a491d94a1044224a2a4ec879124a21dc49a810112421e54a34923b12520884a4e54a39256089ca3c54a1a47624a47a181bb0a4e451aa4fc1bb1f5952760dd9147293714cc2938f42a9333cc48e35497804624f2a4ac923264a26b498f5493923e00a4130804920f5524649481c302de47aaa47c82f106a414aa46c373126551ae28e946aa91716c48905489a6c63aac9ad54879262248c7c884b712660dcc1589133032e04dc08f813502ea05cc0b593191e8a41ac19f91e926dd521649d87cb10ae469aa33c879124a01dca335313924213942569312a9074ca44c59322a8f351e44955029925224948c191eb023e04d48144fd1925224940e38fd0a9031484295893ea8ff121c49f547d98ee098c63c546396e605dc5b8546b8a4624faa30d46128d651ee495887910ee21ec4938923126a51ec49d888b24621ba43708929035e4ca4080904126024d44a3494311dc61f1475090c51d2a518aa3dc92b22de51e60d7947788824c9aa35d46b28c144ee130804925fd51ae4958879124a21dc43a889f115221ec4938923126a1e8c3ca893128d624ec91886e90dc21bac49481af26520404490946928da51cc46d83772276414ca2f93591d4e3d0c82a924d0a56469c74e8ee5127e39f498c90fd21924f3c7cd9314a2770ddc490893b124e20c4798913b233e247c7899475a0aa1f2c27290c50962518aa39c9271e3222dc7a190531d4e4d62a35c9350f2a21dca35546990f251a44925471924e19649ac8e9f23a73a9c9b554639242249c9b594631d0e3a9c28e91d326b15186a329460a8df3d0c74f8ea526b9519649a87950f3e248c43d889f10f221d4a359464a8db48ec49481c71d5e451c2998f42a8d724ac43c8925035e1104991938d020224a4490923b28d34dac89b8f9b123e519e09990c8a8cb1e7c493893b289a413ca27946326b6414c45b91c71e62236aa27cea5289d518e49281c71d5e4074039855512415186a298922a8bf21e44928923264a4c7c87e89ad2192517603b891ea8b73c4c7a154518b6e474aa29c92b28a651442208f9b035e4c8c9c6810112524d44490892710f621e443b90c9124a40740998657123e44dc91d88911e0e47f2a28c9351f36249c49d888b1f722034403887910ee2494a2890751f5a415432e944f9d3e47f2a29c92b035e249ca29810112424c049a8931526d63b8c74a944f08824e34494945528ae21dc91d5459a3a24f2492b5457924e22447839362a8ab16dc2dd9114a89f24d4493893b11163ee4406880710ee5144a275453925606bc49393232652262c49d893511163ee4406880710ee513ca28c8b7245e50c2a27c9271276222c8e3907520aa48bc798922aa89b24ec4938929117641d482a8655248647f2a25cea723f945669678d4b19f23f827e2cfc522b224a2a24c65526b9511e36a9187125208c47e15445a1763e9489e544384be42faa20c6030c023d1aa1fc1af0892) (ReplayFast.packedGroup 6 0x4d4443c892510ee4104a1887c5218a52849b58f9b1d4a3eb40dd892911763eaca90c60d26e9543ea8794c6aa3f249c829935b26c619543298f431e8e3c04a8ec8071169546e45d88daaa33249c49d888b10ee21d441988d120a641d49ad93631d56415449a5517844e0884494822925ba21e449288772a2a538449a55158452088496e94f726e63e6c039860d26ad544e4938929127622ec44591c726c2475c9ad53e790f224940398fad12524bd4080887510f64b74114822724a607949b0893b21e252cc83893e71261465e43c892500e63eb40ff892910ee1a64450892725ba08a411394ad20ea24ec29b90551269543e495887910ee248c0d79467213a24d448f950f124e1a648cb88db29f211048b78f7528ca514aa7cc9270d3221e44929467123e12d443b887510f624ec91888bb111622dc45c944d20a63e5c9ad93631f5a460c7558f9b00e601ec0c18f4326ae53e499c51979246249c34c81af10ee21d430989851066210446891972a0e24cc49891d1113a201c15883ad088224ec918922f2a23415483a550fa5ba0884114822725b624a4a70860f26e55436992888f2069542e8b39146aa1324ac9948987264153be49581011f6e261c9945277902e4bae9759256a4f720cc41f8f46a9d7414c447935aa9ff48c449d509d925624940d78921020201cc991930b226a063c0268fcb126607fc84e8928a98f531ca7f94eaa35314448fb8f40a9c71734a71548b9276249c44589291176195c8e39075216e4d8482b91d726bd53969d18ff11ff62cd4a7254ff925606a408493292646262c49a94ff10f224ac08481a926464ca44c5893b124e222c49a9231124a049443d887510ee519c8649183123e3e6c0398921296e522c7d58929038e07f40cc836d06e60d9c1cc8933235222ac9ad85db23ce4d9a8d4d1a9279a24c43d1927b26c9522e490887706ee23448f1935703fa538449451a99276249c44586991f7251343ee8f97116e41d2a6ed05726bd53fe43c81a90212249409294ff124201cc7e581e3226a53748d491d126cd53fe49292dd127648c4a7f887b291546a64928125124246a4a6e804d00e6247c9e68933204a3f2c498927724f71d5c93d54dd924a049449091a9009a01cc48f8933204a3f2ca6e90eaa9d721e4a75892b298e0424a7794cb035e4ca2a83c9230d32414ca4a5505997e0a6465e55038e1a4bf2a80cec9299d53f62488930a9f7248c4098699291e525296cc45d268953ce7c8804d26ad4fbe27284f31e8551fe491859b1d9217fc2fe947f26193b3e49d90b726e63b3c9f754cb92560424a65898b035e4c8aa65c92b1246204c49d92312996249c34c888b116a21d443b9467123e53cc96c88b9116e414c9ad93631d563c047a152d99276249c44589230d3248c4409925523923bf475b884d109e4484829922f28164d6c9b193191e863b4c767905725b23c3c256934ea9e724ec49488bb238e3bf4890923b299b194c85b54cb925624ec110892910ea21dca33891f1f56088449492dd127648c44918813105e532c4448887247653347a354cb84424b7449d9231225a41d44358eb722423b2c76289291246532c98693730a524b62a45c9250a8a52b47d154ef925653bc0d79328a9df24ac0d78925124201cc985892b1246204c991898b127648c4a7789270d32222c45a887521923eb4878813703fe02b4494906b11764c64a4591c6a9df24944908073226a46a4a57891ea9d753ac43c8924a9d721e449581af298e04249949323131624ec918893529d6248ca7794f329f653fc493888b10f621d443b94672306513448f81fd1f2e070c0cc88b706da53f2a7fc1af29ea519ca5b891ea9f701cc86454f3a98e24ac49a81af02124ca4991898b127648c4099811f026a247ca7994fb280a249c445887510ee5134a7e88b7117622e48298f9726b64d8c7d68eab1f3601ec82a8f43209e4d4c9b68f5b1f723e948e8881712620aec1d98373030224cc99c84b722ce4d5aa7ec927111648c40d7925523921f7c3ee90551f4a3ee440b8807126248bc7b18f311e723d148d183732875501649d9231035e4b7411092db29ea24a443a83770a8650140cb54fb927648c4084854500e603bca7b8927111621dc7d681ff289953de96e94ad1f5953ce099891f026a047c4958935035e04249949323131624ec9188f91031a05fca7994f5124e222c43a8877289a53dc45b88bb1172414c7cb933926b64d8c7d68eab1f3601ec7a1935729f33d6c8b354f79276249c4459231238e49547d287df0fba41547dc91d1102e201c1d98931245e0ac47988f39233953d649d923125ba0884494887729c24d5ca568f9b1f59538649d852529c248eaa79c92b127648c40848073009a24cca578927111621d443b8fad289a53c67cb88b71062236aa77c92b021253ac4918921235201cc48f930b226a53bc495893500e606bc08493292646262c49d9231111621dc7d694af03fe5132a77c92b035e4ca44908073226a46a448f8923295e249aa75c92b035e248c084869f0d324c8c9948925124e24d44c592dd044208a449d892929d63eac43d88a110ea21dca33837720ea415448f852509ca52b49b98fa323064d5c09a8f9129db407c0cb54eb925606bc99489230d32249c34f8925124246a4039891f295e44d2a74d4e11e85539e64e8cb1199a)) (q (ReplayFast.packedGroup 6 0x236ca6ed4dd125624ec918892310f621e443a887711a25454493888b0d325264829907526c64d6c755905512695456495951512693f6e0df917caa2b0884494893b24625384a8a94f7295a037c8c18fdb026a53d47c89404a93324ec45b9498a9bb248ca6e919712694a3645d88b71f2e24a28cbc92100e624ac7d6887710ea040449d9231232e249c4458699251a52f482a9075116e3e5ca2654bda97a249a946c699296602cc49890f127cf205c7dc519792564b7446d54dd924201cc4958101127648c449194dd1066210441f893312be45447d691971f2e4f9c49492f52a255376831892100e624ac49d9231124606bc43a88d11f5a52bc8e48f311f2d52be039892b219204d47d68875281a247c080893b246224a497a9361203e065ca5789270d32544aa06c04525e1547e8758932a8ef3ecc7b1908ea98f4b2c9628f68a7af3dac6598ccd1ffe3d9c6578cc927ad543e878879f01663d0c7ae92e0aa2f545c43c8924aa2f545ca8794c7125606dca3b54c7a98e543ca8b951f281a24ec495950929de042446d9525219222e4096891f096a44dc98a8ea129a1503649588391082211449981b72a1253bc9938109088224d449d952510ee4324468811d025a04bc48f84b5226e4c54750943120aa227c3d191a712623e94a1c54d1926a4fbc27994d0aa3f545c495892102025422a8bd50f298e24aca8b951f1276262c49a94f990f224944958125219201cca9281a91ee9547ea63951f107224aca7c82231f5624a2a8cd1670a4e512e7ad8f42a81744dc8628ef1297153e64959231298e543ca8f9517107221e449281b7126a53e446d92db1f5622dc494952d02125184a058930aa5b249c445892b036e24d443c892510ee21d443d93230746480448f84b52a5a3e6c039935728965464098940d23064d9c9b681c729c65372a8cd201126a502c498875f22b654649a9540b824a4f32a96c879124a0494864551790f224944908073024a4322a8fc879124a24aca8794c72a3e04240809525024a4322a65c841108a24cc15b90a4a97324d443b92312862227ca6a94b9209d547e495950f036e24d4a639323088224ec918951f2996222c493951725b5532e495950f036e24d4a639323088224ec918951f10f2249443b94cb11b64b6c7d588b711723794455952d1f3601cc03d80772a4a247c2b48573096a4d5ca7c952f12624ffca0593b2a9f34b6ca7c88daaa5b21e449281252191379643c8925125606dc9918441127624d47d589291bca306496d8bef124e236c45c88b71b4a36cc9098fd9252648c45828d8917ae21dc43a887b284a3144554952d1f3601cc03d806d00ee549456d891f0ad215cc7be84b51ffa4d5c946944b1f721a645ac8ff52a5e24c465393b30262167459591831e8e4fc459b81fd03fe071c7ef8b5316e22b045b48b832746539495d8ff116c24e4c7fd8b7b21ba2cd45a78b651702401c8028bd1179e2f9c5f190e721ca4aa4953929725823d9464493991e564db43e5905520ae4d7c2e485cb28d53cae68e8bef124e236c45c8d79126a549c6a292ed10ba216c7958f290eae40fc5a0935f192224cc66a8cf31d4e327c7a18cb51eb614342888f9d1e8224fc54795051d16332c9478fff21c633ec8018fe7179a3ddc5ef8d4b25963f849628cf91ed24b3c6428cc7193632c29d9c91f096a24a449d915b1d5a3a2c7a190551eb64db48b3853d0a7e4ecc9dc8ed70c32260476d8ed10c093b5e76b8640aa5f24ac0db81252799512e457944aaa5b21e44928125219154362888f42a99724ec91881b710f2249443b88d12a2e46fc83a89270f961ef43e287cf20aa532c7cd807300ee549448f8573096a4d5c75790571dbf148c9af8f2b1dbe49ec2e2893ea997249c4208933108a21e449290c91f5a04c408e812d025e197448f8fa5096a4fbca1c893122b61174754927b1e564d7aa8fc93b10f2249443b8875124201cc7d6930b03fe24a445d92f5216e4d8429b907120aa221c83a507d86a64402a25d04f1d5e512aa1cc353287148060969200aa333ab482a55279a6e1f4469c52d98cb24b62a87d4c72a1e549ca8c545d8b4651749165519925621e4492887b1072248ca8494ef0212236ca928fad245a51e449d9519117641f2a93c923298e543ca9389270d3224ac43b8875102620e431a909d2a3e24a411182251276222ca6594651169547e49189270d321b8c46d88c31182547c829950caa4f24ac41c92dd11b5427643c909caa1f248ca63892b10f621e4492950f29de542408495251f5a48b4a9394792a31546e49189270d32385443c892510ee21d4419884520a64c948e888a9113a201c980935124f60adc32d83b726b242ec82b813d226e247aa8cc923124e1a6449a8879124a21dc43a893b11165464a8d88db125222dc45c8f97038e414c470935926a21e54a398f431d3e4daaa8cc9271276222c491869910f2249449a952510ee21d441988412a32414c49986e11252071c0e293592a5a22d4a38d431100e51c493d552d90f6248c87888a90f2a1e8c992931912621844835943d218a02c47ae952b812e3d02a93c92b2a1e54240849527294554a61b28f44aa4724a449089352a4622ec7d594d52a41549e49594c72a1e53bca848109115e548ca3c893aaa43548498b552592423e6c03b9315096a247aa91c921126a) (q (ReplayFast.packedGroup 6 0x545aab4c17523d5559e9198932aacb05f45c5554186f25502ab1cc91131e323aab0cc7704e231e2aafc06d1f963804059555da4764d5aaadc91f2ab301dcaabc133218d5556495843f044e4c82aa9c221264145665e192f517894e7664b939d195a3ddc6649158aaa321e449250aba7462b0c56085332155553e5618531158155365a09477167d552e5b9901f16e142360ca908d02de3d12a52c1fd2949552669b8d392a8f0c5c1898f40aa8b4984765912d2a873cbc7a3554186960ef409a9442aa7f549c9ec553d951e025454850ab95524e848558a8eaa2b00bca8a553b997e264c65e550d924e1a64445936329125432a9cc92724621a64445925529124152a9bd05526a942ae55493a127462a4456090ab1f3154d64688221124e472443594faaa674154793553182e601040cb4edba51e117c7ee54e589ca3beca724ed7925606a422593229e53249409690c6a9bf537c49a4f2b92560404a9795169ecb31dc3868c78a1334dbc4c69098a9cb24d482a913926a53b7e4928125218d3c9e8cd8f2720e93ade1e9914aa32f2d047d98b3ea7ff324413e8c8ea7671a34493552f9256112c0d79322aa5b414c493540b92461a3496b90531dcf26d498e4f998a123e62a02d28f08c23f726f2d17b28a54c36491930d137a4c6aa43ce771e8951d689a897701dd514e8a8895f261551c698e89c12631467e01f80c322a1546e7a081c5203951ee248906b12620bac056547386060c247a054bb918222dca5d517da5ba08a4a5652619d964982a8bd51710f22492a8ac2b31e994ed624c93b509fd426e10591509bc7023c6f18f411c52426aa4bc02f292d3bfe491906b00523bfc98d55179256545ca8a8109020245f4a928125219145f60808921021206a409294672192247c7cd94b726294f9e3d193e6aa2b5454a8454c39f224c527a8d2e1016d548e78787c1197e34dc9ec54c9997e0a7465e5517aa2a51e4a8b95152992548c7a8893b2986236aa51c8e126a1530e49581090202530c44589230d3224a449a80fd10ee21d443c94a322fa51a40e3928d28e61e54a3d55239ea254547d594791275530e43c887b29855326a8a95089ea321ec491892b2a2a3d4441c884128ba24cca8494ef021254948648fad2992548c49481bb2a36071c0dd892310ea20cc829869911a221dc49d8f8111161ba49ac919f264a22a4a38519f9276248c34c8935124218443199315262e3a7c82b9431233e4d5445487951dca4c648628e7d2901548e49188751066414c34c8841126620e449592f52a46514c49d951b88824c9c0dc951aa8a71b84445935aaa474bd449a892111a221dc0dd81ef2a42548ca6a923b12764d443e4844120355326a8a94c92a113d4643b8879124624aca8a951728ce247c7a88109020203f408394691242532434c94a328a624a48be81c728ea53eca47886f26024d5444f905726b151d6a48892912461a6449a8921125651a4a33891f11a221dc43a887910f651e483181af12763e04445947b0dd243c445487950f4624c4a3a87db0576467c7989053290e4c548628f9b0a6643249c2813502ea3e947a294f5867e0ecaa3ac93512424d549269474a8a724d449194d528f6514aa64c92b02022484084887910f6249ca6194a3299251e449d4f51aa2a5422887c5b30b823d1aa3fcf031e0a2484294851f12464d047a3859b28fe4c34243910f1ea21aac9a2846508ce4c52a7bca8f0a122a42a32c92129aa44daa63cbdf298d3e0649d94991f2d45f6494892123d6451c0b98e4722fa38b4036830f06223e0406795198a6654628bec87b20395456a8a8879124954564959515131645f4a3294f703524c8c0849525024a4322a7bc92b020206a49915465925606a409294672646432448f810902023e6c49094b7262939967328f44a2fb54544958227124e248c34c916f131645f4084946528a545f649581af26455456a8a887912495456495893b2462545ca8a917d10f621e443a94f729ea37947cd8e2d00ee5014a9288db1dce247c25a93571d6624ec46d88b7117224ac08492db124e222c7d5892910ee48c40db89350ae6502ca96952f12624ecc2ce93fe9dcf4a340929182a80b379403b891f127624aca7b92db124e222c7d5892910f221ec91881a9024a460c0e181fd038e06640cd8f9112c224ac0d4892706da0d9c49a8f450682537c4988031279a059c34c897d26b5379643c887b024a431aa05c93b11b622dc45c84b512564b6c493888b1f5624a4918940b021254b46f254f590f221ec0398125218d53de43b887910f624ac49d923111a253dca7a8f9b00ee247ca0282212392495449388e51dce465ca9284b51d6e4d5c82b893520aa15cc7578edea32f06a4092918303fa0ddc0cc54059252501485b92f5024a460aa02d4e1126953d643c887b024a431aa7bc87910f601cc09290c6a91724ec918892929165384a7b4eab979e2f8a976c3b3261e218493e517daa2a24840398125219149c6490884112660c0c4af830922a207fc70289291e824bd47ad9270a9bf24cc3ab94deaa2b24d4a8b89231256537443b887510f624ec7d5887925b6249c34c888b2462545445c88b7251a414c7d6917d230652247169055209e3d0c9b68fb91eb647444098817100e3d044988f471c8e3d5c99c892b035e04d40c092ed1f4a0aec1d95515aa2e) (ReplayFast.packedGroup 6 0x434e78290d2a9f324ac7d5893b087e24d4a7c8920a0cf419c43c8924aaeb0da40ba8196a0cf55acab98f2b2a2e54bc83390c2a4630de47395067925624d484188db021204940d4824325b6419c49893b31e2248c449d8223125255d43ab893306a20dcc88652319242236c788892b25b63eac91887c511ba24a4a6f88830cce19943368f4323a647f2833c927126a06a41ab803120ce059c4be88b10d3252ac9a894570f8a50b2a6fc125125606a476f918300ee07f448f81990336258449984b729bd55ceab5892b2a2e06a4ab98ed7108220e42258845021224cc49a907d06a224c488687a3260155ce495956b1e56545cab98921126a06a41a89063089644343d192f2a0873ab48215573aad63caca8b89312ae655c443c8924aae32484495810903520494ab888371f52530449992591f360efc76f5573aa5e545aab5d5171e56248cab5957325ae51fc861892b0212248449a93b311b6420c11e824325b656044929525203a431c70a957f1276088c8b7892926be12d425e891f126604f4ac1875f0ec642eca94c3af07620cf4a945583926a1e8c980557f925604249d99581124a549446d88e12afd51fe49581092766248ca3f89252b02430a82cc43f1275560646d8f111106220496d94bb124e414c34695811276088c8b7892920b23c1488855819e2223744709058a8ff24ac084892328fe24ec21f9083218624d49d988db1e2208f496d822322de24a49af8f912aea1d7c3ab876312660dcc899957987623be609a8e71823e42eaabac93512424c048b295750f3a44dc9b591112aaf247c7cd9556a6bf249c9d98f11126a248498a9317218a3bec75d957520ae14a435c8f050f861d84a28935ea8ff24ac084893527663eac49487bd0f8a43147c890c3126a042411e824328fe1d7c3ab87631ce224caa3fc9350f464c029a0c3671e89502e0b7811f03354ece49a9355139e4d42738c373221a398c9774ee792463b9c99254b992760f340de9206a5af545c96b8f2b2ad655cc861883f106624ac49a8109124652e44928e71139e4d449d986112816249c1138221127624a444187bd0f8a44429d9d35112424c5498b913909ee3c4c82b9431216a24ec78282272766434a738c83f10662484898860d0c22502c493822125ba08a4494957526e552e6495823d10722114491883f1066112c49a81092972273c81f87530ec244349a883b123a20d141a78e711276088c11390bb072224a44938f5720a649ec9a0947f28163be2a3fd13728fe554277cd525123e048c1f690c6a68324843158611262a4c5c89c90e1222a122c38a933f26823be444b8f429ce32114495844b221a474441f8833124648c43e286131ce21684a0589272a8a199c9924e71aaa2247ca9290830266431aa5cc93502121e8c9805139a62a3a8498b5551924212d489b93151e264fba96bd5731e5655aca8b92d72185462e2cd9120a5af24ac08494611256090c11e89350212418c96b891f23161e8c980518ba3161d5c81f910d1266398c1d88345009239dc89981211e894b5e96b95509cc3398c1d88345290d4b5e4958243047a04248318921126a24ac89b92d71266398449d8223125214bc2929139260240fc88683b1068a0df485d9193023e386c0c992591f3613c47e54e619256418c49091371cc252e44944e6192424b5c4998e61126a273c81f910d26a2410473187c525de4fbc92c54b98a4a52e296bd137126a1d5c9aa91651e2655b2730c9350f464c02914c04925e155ce795892b2ad6545cab992291cc2430aa2ec921096a13c498a4e6191b624c40848923047a090c96d94bb124e398431a881328ba24942d0888125ad5176491893105d6420c409863525b6249c46d952528ba4c3483580b11ce2247c1a789351f6255e2abfc875251a3eb2738c927124212d489b8619262a3c6435f84f127de24a480e8511044608940e3893b112a47f44de935e9cc3420c175834f07e621e445889252602549415d90c91f5a0eb41d78e151cc239c4a0d52299262210441c844b108a24cc1a782b1035e0eb2abecef51e0248eaa34d493126555ce7958923125655ac08495732a2e51a4861539d875a0ebc1b68367283555ceab98931273a55f4a8b892b12763cacab595711242430c492882f0212248c11e82272982249c87e8813245155f6a8b957d21855366493831706265362abec9312a2e55acab88837126624aca49939d127655cc11394fb124d54d69a18f42a73b545c795956b273a430a9fec11f27f94e764989571125604249ce887912494e764988837126624844959493226e4e74a9a8928a73b1494a5c50c39256112c86155719256042422581af2ae154fe6508cb51f3a24d4a938d45193a54fc6588cbf197a333414e8fff1e8a33eca09939caaf7249c34c88a326b555d698091652ae955e64589300aae755cc49589230372545c795956b0212112c9939469a5b6249c46d94bb0d3221d4458887728d2228c829935120ae4d649b186b9044a24a2abbc2b106e60eb2abacef5247555ce49581b92a2e55cc2259326a2030d3c8805573925655ac0849517126206e412188712ae3418c1a783ad057622c4980556d924212dcab6540ba816248aaa2d2dd04425512a05c5a1281554fe49a8d452a7d55be67a903f19e555b69f79314a5bf24c41a792dea83b50747d2556baa5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6e1d88991076944aea5793df2a0224d43d4892706ee503448f93230afa4c048958125032601349ed512b92523c8c491848f210601cc7d690c911a24bd487e936122564c62768ced124653cce1bb93df295e3ccc97651d3869e55da938d3c907593cce49a952f0afa503448f87a92a023ccc9a889230f8a1ef424792090a3624d42be87a926a21ef4938892710ee46c2938d4ff04424b74921887728614bb649a837727be52bc3d495011e66248c97682270852249c8c48fb8a5db52bc1bb93df1e664bb44914f33926a1ea40929323032615f4026910927b724cca6d875d27b624c2976c935295e4f7ca808f2329fe4bb4493888b1e66414c468887722a94bb6a578377281a247c24793df2a0224d43d493230afa420c9a88073294e1ef490492ed0a3554063529322a7bf4f7c9759500a89b2b0c29b8ac0aa034f7ca57892324fe04cc48f848f21fa20d4353881327da4c64a4789272a024ca29c8c93500e64e427c0c131025e456ca0e94391261522e7568eb1216d4e4696e887710f60884a7f8fad2722522ca2953dfa7be049403990c8a7bf11049ef8f80aa7319649ac515592765224a8853dfa95e24d449186a71e4624ec468887727be4ca4a7f952d22aa54e4493888b28994f7e353857d0c6201cc38391871f59455643b88d1108224cca7f915504424f7c48f807d008e3eb4a56948b24e251d29efc9230d4e24ec24785a3263a4c64305889d26e64d8483a8eaf20a93e0603994af1246418ca06891f091e1a9c49a87a9088224ec43d90331f024f7c994857d26a21ef43e292090a364bb4493887723614bb646888771f5a415c8c394aca7bf112ca5789350f521a9c7918441127653fc9ef892729324bb29efd4ff20c624cc0268193026a065c791844112764f7c7d64f819246247c24789350f52110449d8f81265215f49a891090f7a1f1439a87372412472a7c0c831089624d43d489230d4e3c8c220893b29fe3e0449392ed91163ee482991852096196c7d64f81a9fe20c4491891f091e24d43538f23088224ec96e95452632474444e8f810f8a41d27c0c91f091e24d43d49063127620c4825859b1f023bcc77587bd286e4d4c8cd856b0af61d443ae87350e6e4bb27c0c91f241221dc919845d1e853c7e7ab90baa5d7049493f5533a1e202b2a57d4af00e604948645391927621e443b8fad25aa4e44a569361125214dca9990709dcf39a47e14f5192464c9498d905320d63d44493552d907e20cc8aa952ca06743f481990c6a4ef43f486352d58382199480e53df8376070449488bb27bd4556a7f88332a895406a7f882f2a8947b608f8fca9e673cc479991eca8bf4b8480954afa95e248c351807328be18ec4098839107620dc41a882f24fe503449990fd009a247c937932529f651ec8358927015a02dc878808501265064a398f4711a23eb4a3a9500a8bf248ca57807320c6517c8aa8833107e210449992d52102249c8299277124618c435193250b4e432296ac9230c62096ca7f86a312764b5411088791f2e249c7e5905321fa3b9c9759324aa270ac492b52d5924618c4a7f86a312524b541df8fad115a48b497a93252a8a544a8aad45f04b653fc03991550442088c493949910ea096c111893b29fe248c7cb8faca9ff45bca7f5155a0c6503448f945f04b652bc49186a300e645548408f23124e24a483189230d4601cc4688fad2192385497a8137026a4d84a228f3507620ed48c49053132253f498c512b9e6a414a8aac929124624ec45d8f231f5a432497a81372a264d840f28f35296602dcaa2893120d6205c98c545fa95e01cc22584411276517c419883f25aa45548c38faca2ab248c49d80731f2e3eb296ac9230c6224ec35189290daa22ec43d8fad245a4bd496a9361283241c2a2fc441127652bc039945f230e3eb2a2fd45f126a110449d844b295e248c351807322aa44ac78f8fad03763e04493512b9f72527c4935155a8be110449d915500e63c8c89551559e623ccc44f91bea257248c7cb8faca8bf418ca06891f126a110449d844b295e091c49186a300e624a436a88bb1e463eb486492f5026a04dca899361216e3cd480f8e8f032e013402189332026022404681e925aa43aca2f91d1113a44aca0e83b3055e4552a2fc92911761b5449a89230d4622d44438f471d9617f4a2f93190dee18e4243930126a23b8c3e7893ea5ab24ec49488bb0daa248c35190f11152227c056912b20d6498498c509da8824d82a6ed01f270152bea57807310f621e476f54afa6464ca403994af2796112c4c5956b29ba20fc8a988771f5a427449a8201291552be49193292646262c9e594aea5fb124497e5581860a0c2c9705013a96602cc3d590eaa95f01ccab591531f5a08041bb94aea107474484154df8d323ee28b5c30d22d540de3e787cb127d44361e88fc2a107495c9e4c93527924c02997c1bd265d53e634c9067911e22d2ab9cf9125fd45a649d892926e642dc838885f22d13cae49a87530f964d4aa90c929124250c4292936b1d4a5482ab5c92b2ad606a4795887912493caea8b8f2b2ad655cc83394f91252420c495910d0212549481b93b329be554448f80271e5204b4495844b2026560496a54dfa76624d449587c5127610fc1119012a06f420c08489312a4a248476f945d0cda524c81b9314a21b545c495844b2645) (ReplayFast.packedGroup 6 0x21ec46888d9036e2104499883f123e12d4795892928fa1ef482a87c52aa24fbc91385710aea4d5cab593291d5a08048e48f8123053cae490891f096a248c43b88d1036e3caca3e87bd0f8a5572a3ec9212766489c2ba947c9e57248c41c883f108a210449995d711a23cac1a4891f10f2249443b95a70f8a2224a9091a711ee1104a7f86e1214a249c1be8425217645e40de8fc2aa43248c44487c512420d243d181b7283a0ec4220952120ea489c2ba94ff2651569e4908923069212d40db923b2aba43843de92270aea569c1d8844126564dcc7939070a657248c0db94ff2651569e1cb941d2b4e4cac214919a9e57248448f84b512461e8c43c892510ee21ec0db83ad0766110479594e50ec2446c9d992270ad215d4a3e89292ae248ec8b494ff265155c648f89231de22224aec91a70dca0e2c1c19119283a49f470892890b3a42fc019826f261d557649093ef2ab951f692a9328a2371f7c3de87c521895396490891f096a1e8c43b930126a64bcc91387bd20aa1f14a72935724763ab4494915b0b3a4ca488c91c8abaf248c0db884112660adc1588931126a575c88d8449088224ec48587a328fa21e4ab8887b10ee44249a98921244e15c42ba87bd20aa1f14900891f096a53949ab923b1d5a24a48ad8131265247e4ab555df820252baa3ec8791249446e46b911aaac35584a3e891eabbb4a8c9528f779a963ddaaedc5752655446e4208933126a0ac449887a3124606dc15b95712602446c49054e39682538c59f55d9927622eca885571926a242c43c89252602489cab852f3926a15d498051f597862f148fa86511251575eaeb88791249575e4208933126a0ac449889230f46242c1cf82b7036e575c9798920abaf24d44858101295d56360db844b2b19575673a91eaa4933c9c924919aab971d5cae54fe59a963f946a4921eaba716dc2dd917320a557466c490cd1fbd573e6488713191d423e8478b3eab9b414c98c55cb86de24caae4cf9b21fa19a486355c78d9e1b5449383cd127557161b583450759570e7fe833d068a3d1485d836507613ff61d783ad06d642ea976c197026a4bb2837d0630759385e70b906ea1c3438449093ef262956b649a9317227256b27cfd0bb285d5646ac89352a57324ac3519016a15745bc113937ea98322ec83a5585815a41ac93753a5924a04cc9d25587ab0e5614a605583ab0642aaa9fd5872b0a54fa9ebd5852b0e4f5a9ecd5852b0e4f62a91d5872b0a548aa73d5872b0a539a952d58725495096a1295832571488ea12958324454226a1295832111438eac1942521c53fe6a1295831ff13fd67fa8f9ea5333fd494c52bb9fea4aea7c4d5831f114e86ac193a0a38b560c8e25291ab064a427c1d5831f053fa6ac18fe89fef50947fb5215ab0648527becf7d1ff94e8eac193a29fc75094ac18fe2a547561c951529dab0a4a72867d425219d3ddeac28f76a43f561490f4fe7ab0e3f9a7f0d5871fc14886ac39220a43b560ca12921ca1a35094ac190d0a52b560ca129294a1b7560ca1290daab83509459a55bfa84a2cda7c7cf8f16a54e969d28924ab7b1e8c87555bba9fe414caa28926a4ef16a493b55b98d4649ba730ce610759427e84f8934ab6f1a9497a81bb230e249c44591b123f956d641c883b032556ce7cd84f1218d56c681e83e5116956be491812d279956b6980916526aa1e7ca2d506ba0d600cc4915049a2de24ec36e86d5124e4124494541b9cea506aad5c92707a239ac7e155a9a0aa3d0c4639074a0a3414449352fd92621c2497e4de9832606646f48e1d1279569e37386d526555696490923b26d5568e81e888b2041472e3948723127d4c4648f87bd0f8a482498891cb0a361c3c7549054ab4318ec383559f9276222c9b6550392621244a81506f9cee41baaced0bb27b5566ea289358ab3324a49b989c526e9565e7c884bd032556561c2834107694f560b693d4ab2732fc3978cbcab233c3c9a6558f857200947a653bf925604049e553e9868e4fa2804d2cd201256249df558d86a20eb2ac5c8c311b53fae9b58f8da0ae4d427c3cf9b0cda3b7a97ac1c725ea24a27facf8f1fea2d645ab8f87167e25f45a04f7dab063df456e8adb1f1a3faaac4ccd32a763352ac3cd1b1a3a1eac49a55859af2418c6bb4f8f9f1e509659590fd1659560e5089583126250944918497141d560e5088035141d3e1e5a88f869fd74e8c7f54f659682171c59f547da8fa3d94498535f83a6452aabfd36712b63efaaa5d4632a9624a2a3fc6d50e0d4b5e44488b4a85b06fca1654c1a54a4a746a58d4d1a8e549c91054af835e52baab8c1af295d4e4663b826b18f1532e85d893a9daf0aec9804de7a26a379c985542d810a452aa80c0ad016e38d47008f40a40f481c49d4f33825e0d34a2153a580fa431a7f4cfe91efe4e9271ece3d26dd4bae48f826125fd500608f94009f673ecc99253dfa61e3a8c8e554afa95e4f7c9758f32a81b24d42be9300a5d720ec41c927f25d6503487e891f2a024fb49914f33a95e4f7c7998845108224cca16883f126a3b5c991825b0afa01cc980927129960d2486488d1023a511485d9391124d3b5e4919501264615f4318870729fe096aa16c7a912693cce9ef8f3304b552ae70d932ca5db047ca43ce63290e0ec2895c3b106fa464a799cf331276089c11194ff2255)) (q (ReplayFast.packedGroup 6 0x53fc96e9074aceb40f445a5673a09653e2b38c8b5219219e4b37d0fd264959b687e90c8acd704948645669a61a43f42d4887b218d599e0d79080accb43f433590c6a3db070c8f654c192761b84a60557f9246596c0d481251cba55fab31c63b0d261c1a976d03f035e0dcc9769638ac0f12dcb035661926a242c9a9565fa8ae52247a14e7385ce0c24a1e4e5d9cce064c72e8e72acbb204440989310062248a9f6c9230d464fb2b07c3c32c1d596e49181a920c93ca649280771e5143be64b92cf1966331a7d9cfb31245554eaa9892aa4e749cc877565995862b04b01c0c92c05595e3ca8934acab1d649805653925606bc9e5565184424ca2b27c935120250da9b4c7a312614996110822324ca249a879cf91097a43caa99d5ff0a2e41aca994fc79f8e252c9b4564d855e24f2b25d597126543c628c90f0a3bf41dc31891deac930dc49ed4dff9c9638e46ff5429abfe41dca1456478e0e4dfc83b825aac27248c0d593ccac0b4b84b029612a2df08c48b789270dda24eab22c92912760fe421c9643a922481ab20c10120313c7e8e8904b1e3e0eda824c24120ee41247e44ee7abfe09149bf54bf9f2201340248921297e4a7270bce171dcd56360a8958ca7ef1a5444888b49d2f245446d533392621c2499f93331d2e12249fb50f1a1e202cab1fc6310d463f229e3c4bd262940fe81f93c6ac7b01348994e37a176481c71b933aa78712bc9e14ead9d5a24aab1dc3f7127558e60d79132ac6f24d4488918fa31e24d2b18cf912c6158d63678926ab9724d498095cb24e13a2e7459330ac67245480b4ee19dc224fab18c0e1262958be8f58e51270d58b66549563194d58ae8a988daac4b589449456299172236a8d9c921236651cc184806f1bc9589eaff86f329fe4c82927c9291186493ab12c8bb0daa42dab11d151042a065ab10c1bb228d587e491931b20ee18ec991561d92560424756561b9276249ca03888b20ae41d2b0cd0772b2e12dcb0bc133123d4f461fb83ff27a15616491849124dd4fb69f69584ac2b3cdc83a56139e824b8404b9406ac233934983560f85ce01ec183943cac1b54641109386ac1751040cb5609913a175c9ad560786f624cab02c087280d580e05b8e351bfd3dc6835931aa6831d6422081af057642ec1d793db067e4d0290fd21f1ee13e3e7c78b6aab7f3e3c5b44f7d9efa56fab00c7c30f8e24faaffc103124215dc084892aa9a31394a68550f8f2a543a784c7991e1156a6ad4893a9bc7020c6f15545a9fe5512ae0c43b2b8154a6ae29528aa5b54b4795555faabe2492a23c6dd288d432e31d90caabf357e44905039a0722492881d10312554b5643d92d4a803500449253fda7fa2492a92c0732a493bfe0188efea46b48d4492547b891e51eaa4ed49d124952de25a94b69d87168476153ed8d4a4fb2940c839250155feabf8922a8a7514c49053cfa1fa4f3aa02d405123d57f645a867d263157060d7959d86e25672a38d47112453e563ab8931069e3e527fdc8bb216d446e6568caf223632a2882c49122093fd67fa93931efa56fc7c78b6917064a845e88be7257e4adc9d18ff11ff657045a78b6516fe4a7c5e78be325664aa494b8c87273247147f78ff716c22dec8008bcd17be4ad495392c119064f646408f69258a4b2c9648bf117de48948ea953d243957ee2008f44a0f31f0483c55f989e257de25b9314abeb049c48f5203aac2480c49955f3902e24c415d89352be315d498050659246049483255ef9f3601cc94e55ed924215c498a55eb925615f4af4c92b0d9e4dfaaf3c59924f55796495857d0d4a405aaf1c93b22de406aaf0c6dd26fd48065e192f5178937966f28920a66f24ec80d89a5266d38d60568e35016d45a68b483aca0b73c3482d935ca2d326941d955718afa24d27fece5706923ff2852c37d06ca429288dcca72ac63d9aa72ccc9201a402cab7d5d12ade33e47bb4f279082236a922cea124894cae0608f8a9f8751144935521a01a3ddc67c900ba59e402cac48cc29f032494490806f1242071405f8f8122a1569e4c086189f03063c9965407a80e249a8e4c92911764d82823c373208d50d6490856f28693e1e43d8f869bff37fc7a04ec19e4a3b047a34f0da6b63c349ae4ecf9d9e23fc49d4ead83524c8a94ec9210aea4c52951d06b015d39268578e49240d4e6e9cd8ccb1ffe33ec66392cf19f24a8c66192cd19ee4a9494e8d451a95459e5618ac12a9e459c4944f739ee6489e6a49289a43e360aacaca8f010e2a42ad7cffb2b81545e0808109262d384683580aca8fb245449a4f3384e2247aac6c14d1e893aae5b985f916e1456695492ad183243948ac8eaa9eef33ec9518fe11eed575e2768f429e57235c79554398f2a1e7c7a1507d8f4624d2795c9351072211449181b7108224cc795893120fa50e44d2893b2bae563443c892511b2234443b887b1e6620fca0e947d020252baa3ec92306a624940db892128fa15c42ba80311c2239d4a8b547d9276249443d8923036e51f43ca889f234e56bcaca547da8624d44778947d2b2b554448f4f2b9072211449195d710f224940db8f2b12761104aca90a506fa4a24913892110f224947ba95252191489e43c8925020252ba795c879124a3cac08094ae9e5721e443d8f2b28fb249449180771e513cae4908839108a248c43c892510ee) (q (ReplayFast.packedGroup 6 0x487c6a492212d824f04a128b8b107241c430c57399f3621e443d8edeadab5134b6a57378f2e50c2b9ac9331ce64a1272dc879124a3e1c4915281906e4a04499820b28a54a1666a8f9d250a3f7c49995491cb55cce7f895aea0cf2014833572d89ca5cb49f75731a52647bab95d50521dd55be6a291710daa47bc949956f1a6e5cac69c572fa7de4e6c7ac8add195a3a8c9478fe29eb334dc69c9687083e106c7ac94d8ae5b5a1cae7571daa923d64b4356fba7425bea952d39b1986574496692932d8240448f792a51b6a549cb8e572b88365362b94d2f5230e4722b93d18712755c967508ea527015c8e93987a321315c8649d81c503fa551c99b56fda4365bf4b71571f9d464a3aa73ccd321dd544649d92452a21396e72d94e71e895c7691096e1adc2485ab8dc6952bd13e2e7038f8aad9f5b3c8675719923a24d2b8bd2cb16f65b4c5ef571592561a7480b56fdadfa4b1ab89d3dd21dd5c4654791a99522025c8d4556987fa55a2b87d5ff02024dfab86d3a11fe256bc5a48b6116f64a6c5b990cf0d7e3fbc5618f88ae171d7ca299151126620dc941570992764db682a936cae0f24ac36e868b26fd5c16a62891eae07210474b536d9276466c9b688b9112a3d0ab80c2e505d245ea8d4ca8f152253dcaca91a8adff55247aa9686adfb48947bc5391a19e4e447bc56fb9fe23fcc56e96f9aa9e3e22b7bcfef219d5ba6aff857d26455b5eb6b892aa8ff15f4a3f4e5b99aa24cc72d94c9250a5ba2b7ad2af2db158ceb19892aa17324ac47e90b8ade7505487756e7a4363da491296c31ef2327496396e6a8ff241ca3f56f1926a1ea4b2756efad8a531ea6396c2abb324ec47d95d8a86f50dc49a4fe59992330c96792cd2d6a5b047f092211fc950de4839436addb3da4b618c9d2dc55baeb62900328c6486ab74d0ef1fbd5b9e65b96e2adcb0f5490356e39ed632cc88d95cd999a3e84a9056d595825b54ae6944aadc3352c7b956dfab9a3d0a8a2c1ab22895a3eb4791eeadbb2dec94d8b7316e2433c3019196adb74a9cb6cd2c12d7153965b9944116e158ce2be9632ab9f24c465395cf29c95b5e3189570adab2b0c9958ac0a37724ac48a9084aae324ac4869571202d4f5e9eb8f6b2c5a32cc8dd56d3a0025b12b68d2911fdd5b3e7c48feead9b481c1e48f44ad973da4b6156c9a0565b1c09091acad8f40ac7a28367032d4e4e05e91509feb573456051f5a5364004b628bdf25964abc96096b921de5b0c7b492c52586305c7bc94632723486c9124fc79f8e247a944c0450325487e90f90cd251143e611389271e2643e2901d3531e1e467287ccf1121f159e6b3c9203272247d47fa511ba406446aad7d3912b5d3ddeb3c8f76a73759e49cd553facf254fa9ebd2032cf24f5a9ecd67927b1548eb3c9522a9cf59e4a735425a3ea4e449019424a44747d49c89222a11347d49c89088a1c74e448714ff9a7223fe290ad39124293fbe9c88feea557480c9554f67a4063d9a7f1d1f527223f8a7b5d2031ed53f9eb3c8fe6a43b4e4490e50d1a72247d48685295a3ea4e4494a52b7a4064ada86dd39123ea436a912d1f524494aee95d91f5272548668fa92bb24315b168fa8bccad87480c64056c1acf233da7c7cf8f17053df67be8b4ead7f3e3c5c256bda3ea2f3ab5dd1f517a15ae69018c82ad6f480c64356b5acf233e2b59d67919f55ac67be8b4cad5f32c464b91bb999a46eaae6cac3282e5732b45cf112d15432e83b863b219639749b256ada6aa4594b55cf111e855aa6ae3902b12515a9e82a95370a264d4ab52d39521dd54de49a89052a6d4fe69fc892a9cf301b473c50efacf2328464e8cb719963ffc7d08f7727b233e4b1690eead4706ec49280731f954ef69de884aa4db49b449156a183763e8ab4fc0ff01f647a2b4ec9351a8a549ca90508fa11e2d02b4dcc97237732b4a90d6792a4155860268196ab7f15d448e8706a01324ac0d49328a7834f0480452999efa4e448fa92032cf22d345b28b7f253e2f3c5f190e527423fc4ad78b4916c22dec8008bcd17be4b2c95792c1190624a460c9417258a3e247b48fef1902433c64e921b196248946668f791f424b1c7b58cad2a433324a905201925207147c5c929017e451a701c8391222236a7c9cf93124d459e7c18f891fba2b0c56091671c063e2c4905099a13224c295dcf8f2576480449492991d562e2a900cf8f28c64aea7c7cf7d1f1e2d3490089272b7e50845ab52019efa3e3c5a695bf23aa2d628fad1f524022492901d203126255848dd8932a5772e0c95d515fa2be24aab4cc193032e384ca434f7d9efa4e4658395ff16094f969d08ff11fe62b6ca0b8f889bf700b46fd93e525fd46ee8dd9391123d5a5e9ff91b901763d02b4acf5b247544ee89d891ead2747444099576a9cb32c464b8ccd195a3e84a7256919f364cb2b47d5d125253fee49486e11ff55a364199688ad173c147a156899182236a8dfcf3d1e7246faab7d6792d02332c7ff8f9d193a43346c48fdf2ade4f649678ca7198e558c64b8cb2ad0f34dc83c8d38ab9b14ec49452e392464b8cae65685a00a5a0ea318b7aad03328465a8cb7194e558c64d52279fc248846a59226acff21cc79b88da9d133a249a3567d823e04d47a290bb067a0ed2799c70d1e6559ee49281bb23794f1e9e38920acf333d481f8cf2acef) (ReplayFast.packedGroup 6 0x49149c584ff27624ee449393f729f23d0cacc88311e8e414c3298ec526ba4c6485b93611cfa3a3c82b893f0ea24d4a9dccefb248a4e2c27f93b910f624a47cd92d5218e3f6c7d194b32b9242dc9b0813503ca3a3c79a901f1c96181c84b8ecb015a41ac98c572fae5a2d5c49d9739088224ac72d90e3125210f421c893520ee4c2431c862d242647bc6d98da5252657444d28f9b0d9e1b4c37789272e5e50b48e885df0bae55bc4998e9710f621e496a93012d121ac49d287512e0a412aab7c2b106e60ecaa16c93b2e7210e44948441125624d490991ef1b6610f46d292932ba2438c5ab972d2e5e562c62786cf17e2305c72d863117162aa4493953d2df656bc7be8b652d7e4a84b5d921921ba4adc83b93090dde45c43518d451f3621e445a95b121922f5ca00887b1df621d4a168133026a2f9c48f954d2a96439c5a48b7f25522d8494f929716f65af4b5b900117c65b148728bdf254e4b2c96092c52d723da465096c3272a327465b956f195232c46668fa126a23a5c782968b22a63a8ca269337251e551c7398cd31ffe57749f78adcabbb5acca128fe3195e332480593c12d6a5b04aee57359942327465b9734aadf110449586cf087236cc21e8da5134a484c84f893319aa0dcca1d8e731e8a5324ab7572f888224ac377843d20ee4c2462789a520c65cbc8e883b3207e4c02b97ce5b0d463c8c83189290d9e2fc460b863117162aa4493953d2df656bc7be8b652d7e4a84b5d921921ba4adc37790771a8a24d47cd887921922f5c7d68133026a2f9ca2d94a726a24c0448f954d2a96439c80f86af16922dfc954956115862d8494f92971266334c5bd96bd2d6e427c399900117c632a465f96c521ca4e645ef92a725964b0496296b91ed23284b618cb5193a4f64a918cb12e5d5cb649d9739088224ac72d90e30c6224a421e8439126a41dc98486a3189e24c440b887910f63bec43a95b12e5a4dfcb87854b1e66562cb44944b28df249c9fb905328dd512e4948f9b218e3f6c9d28135123e43ac4998373009a558489a901f28e65c94a254f339f3624d449486a32e1e24c443a8efb10f2205c4689245271613fc9d88f33124e4fdca7c8f432b321d5c41896611e8e3c4ca665599a0c624a4499884728a63cd429d95989e67418c43d92d5274a4d8448f8f3521d6211ab96c9350d4624c443c8bd72576205c45a88751df621ec6538b570c6224ec494907726122e2c90991ef1b6636949498d451b12305c5548f9b0d9e1bbc4938bf1213e54f4a0090c71fb63e8c86e89332df657249d28135256e0dcc02695af123e5534aa595611efa2d242488f8f203e2d945b0931925422dfc5bd8f2f28ee5aec94f900121fe2f9cb5e96c50126439c5f18bdf28e64aa487292cb252e4a9c96296b725823da49cc96b92d865a0464e928528b6562cb96913501424c147999503267e3c24796903f0ea63a0c44d9169260e4eec73d8e651fa5516e77d88d1299e529c9a88ea128b54c2643c8924a1c7438c7c393089e5b22d4498933f1e123cb47ea530990f22492871caa9125224ecb9c8441125610e472d843d0d463f2436789272a7a5becad78f7d17e21b448b8893521462b7495c857f0ada590490991ef1b66369494995d1189e305c7cd8b5716ca5afc43c892517ae4aec86e92b721c6205c403880d126232a4a7294b316fe021480396bb17ce439c95492972d6e4e6498488db2d1221ec7d686b32096465cae493a503d62b0cb86891f280a392c802921d21b64b8484b96bd20063de4739908717c65b14963893319a616cc8728bdf282a4a9c96592c1258a5ae47b48ca12d8632d464e8f6b1962446c9cd53099f3624a449d9739087211044958e5b087a1a8cb20893521463f24367892721c6201c4068817126221e449294b12966305c5eb8aa92a7a5becad794e50da245c495c857f0ada484c8f78db31b4a4a4cae89309171624ec2208c4f17e23df45ab8b6516fe4a7cb5e8be321ca4a9c96096b92576437495b8e5b102e32a4b5f90072d762f9c87392a9252e5adc9cc89271f3624c4a598085101a24d449586a32146351443d88d121923eb4ae4813503d655345a48b6116f64004b628bdf25964b147b496c31c964b8484b8e73015a24cc669906b10624c747c2904b0b66533ca0a8ea11eb243ba984c08520c621044999473056201349849157260e097472792e0a1c724ec220892b1252396c3518fc90d9e21e449291712c8224d48518f9b2b6221eca1695c9274a4c6c48f906b092202b449890971c97390499b8e511c8a4c2a720ce411c964c2ab9cc93b2e7211044955739ae72438c72d86a31cb618ecb2092731f3644bc93790fd2191438e49d84391276438c220892aa1c724ec21e90e2adbb18645c5542da85a249a871cdb32e72484c8f7893b1b4a4a4c2208e5b0d4624a431d8c4f25723f242a586cf15ba249c5f8893516ae2aa4494953d2df656bc7be8b652d7e1a8c43c8bd72576305c86e92b7124a21d477d887b0c7659047cd90c7274a57246a28135123e5064937954d2a9656149f6846b08ce2d245bf893119520b9c9478b61200e5bfcb6a90db21c64854b6e96bb1ef2400c8028be7258e5b14b5e90e717be2f9495492b525964a5c95392c52d6e4b047b493992d725b0c6508c9d1ed632d4658911b2dc63334664900b201a5ad4b598fe11a96)))) (q (q (ReplayFast.packedGroup 6 0x4d32b9cc87912494c2698488a91cb624ecb9c843d0872110449a8d45242647bc6d98da525265744984966b1256438c3518c4f225e4dfc3ee8d3924e61e8c49889290d465c3c8e6856d0fc2152c3188b8b0c7218b46548ef71f3621ec44f887910ea494c493944f28724e2c7ae88c32b1613fc83193b128de566448f88311f26414c97a9363265a43f498c906b090e11ac23680b52396021c04b934d1ce63d02929cbd7257649cc8e68b570a96305c4948aa91f3654f492990c71f465beca9990f12b9204d40f695af263207acaa5954d17e23df47258f8f169243745b292e125422d8495b8b7f1ce65aec5bd929f1266334c5f390012d7a439cb628be325522f7c872929725964a9cb5b92c525824e647b496b92d864f64ac9910f2829455e1589156a01b3ffc8069589198d44be554892912765ce4220892b0d9e249ca9e96fb2b5e3df472d843d087224d46a2921323de36cc6d292932ba24c24b358bf121c61bbc3698631171618e431690770f4632a449887950d46313c6c48c171f3621ec43c88751f0e4b548648fdb27fa4e945eb8b57026a247c95d8b652a9a552c86e96bf16922dfc95b92a116c24a7cb5d8b7b2d7a2f9c8008be321ce5b1487292a917be4a9c94b92cb25825adc96296b927323da4b619735225e4f7c56e80dd27de562c7da906329d94f7e5f88c1710f22f5c95d90dd256e24d43d18ca917162aa449489272a7a5becad78f7d1f0e2d5c5b296bf25425aec5f390e725524a5cb5b939910ea3e6c86481352a962dfc94f96bd17c6439495392c12d72328465a8e5b2a9a2d245b08b7b20025b145ef92cb258a3da4b618c9d196233347d0887b274a3f6cae48d4527be4c64b79958b28723a8ca26928f1fc65c946568cc920195bce7cd8927219204d47c38b5710f22f5c43d93a51fb657247d6887511a25bca9efcc172576437495b89292df656bc7be8b652d7e4a84b5d8be721ce4aa494b96b727322dfc94f96bd17c6439495392c12d72328465a8b4916c22dec80096c517be4b2c9628f692d8632746588ccd1f42247c2438467282a4a3c663900d2e495bce5f88c172576437495b89350f4632a45c58aa91252249ca9e96fb2b5e3df45b296bf25425aec5f390e725524a5cb5b93992a962dfc94f96bd17c6439495392c12d72328465a8e5b2a9a2d245b08b7b20025b145ef92cb258a3da4b618c9d196233347d090771a8a1754b799063126a1cec39e95610e724f7c80f935528723c4ca67512f9f3624ecb9c8d891a8a484c8f784391b6610f46d29293126a4c243d18931088224ac72d95d12cd6438c31889290d9e249c43c887b27fa3f6c8648135189e305c5f88bd717162aa4a9e96fb2b5e3df47c38b5716ca5afc95096bb17ce439c95492972d6e21d4aa58b7f253e5af45f190e5254e4b04b5c92bb21ba4adc65493992a9a2d245b08b7b20025b145ef92cb258a3da4b619735274a247cae4879524e61a8c897931929624fbc27293dd2a1e3d6473994e6a963396c49d9739087a10e422089351a8a484c8f78db31b4a4a4cae893092cd624ac49486cf124e438c3188f9b1f5a1e8c49894b303d652c46278bf1182e21e45eb92bb21ba4adc6548b8b155254f4b7d95af1efa3e1c5ab8b652d7e4a84b5d8be721ce4aa494b96b7273221d486481352a962dfc94f96bd17c6439495392c12d72328465a954d16922d845bd90012d8a2f7c96592c51ed25b0c64e8cb1199a3e846c4887b27fa3f6cb9a93a50da645c431c862d15ba392c7a08e732de7334c7ff9725251e3a8c7408f592de5438e3d1893124e624ac3518f9b2c82473489788a9263643f4864566b90f22492984cf9b261259ac49d9739088224ac72d90e30c6224a421e8439126a41dc9848b8b242647bc6d98da5252657443518d45189e26947cd8b572e5a5cbc9bf970f0a962b749dc91d1102e201c40685d72ade32a4a728b4119a64b4443c88db2d1221ec825970d124e194cb04570d982e3e3c95096bb24325ac45b28b7f253e5af45f492bf256e2f5c5f192b325524a5cb5b939912522aa4a9e8fdb1f465c34a5993a503da4004a028bf12d8a43945ef92a725964b0496296b91ed23284b618cb5193a3e746589725199a3ffa968c631101a24a4403907723a255bc499893b26121a8cb879063106245a482582b9055e4b4449386532c115a962878087282a5c7487752d19f364b44a5957259962305c49496fb2b5e2d245b08b7b20025b145ef8f831fde433c90d922525924b147b496c31f1e4a84b5d92192d622d945bf929f2d7a2fa495f92b717ca4acc95492972d6e4e647bc95dd258e5134b8e96e2a8df41dc0999288a5a3418c49488d125aa3eb49b081e903ca51040cb92d1007e47fa9dcc93b2e7211044958e5b21c618c4494843d087224d498486a32e5e5c3c9bf856d0a965cb45c586390c5a484c8f78db31b4a4a4cae88d45189e21e445a95b110f63bec43a93b92b16236cb44946f182e2f5c95d8b57232e5ac45b296bf25425aec5f392bf256e2b744948aa91f3654f4a5890c71fb63e8cb8694b32b9204d480081e503da552cb628e4b17e22dfc5ef8f41212e439c94f92cb1ce602b495496bd258a24cc669906b252e2f8c7b493192d6e4394b618f2f254e3d1c9608ec90b665ae4b92941519425a1cb5253b98d4621d477d893510f23e6c494970f11a2) (q (ReplayFast.packedGroup 6 0x47442eb889d0766418c46d91531e2241749ac92f5265a06048f55345927611046278e5b250218c45c584432612518c7c792a12d7610e443c8bd717ce4864b9c887b2d422fbc87392b1256e249c8ea96b116ca2dfc94f9159252e5adcb5e8be321ca1a8c2a595e918324a9c96096b919424e549bf935125e63bec90991ef1b6610f46d292930c7657446a28aa92b6222d49fb867b15224f94ad78b4916c22dec80096c517be4b2c9628f692d864d1448f84e527de5a2ca9188db19aa1ce46695345a0ee3e6c0998029008a4774b1e932d19a60834a91972127de099c83d505b8c6241dc3518817214222d449986792c7a43f409991fb26315c4e7cd8631189e2e2ca318f8f25425aec43c8bd717ce21ecb508bef21ce2d5c49391d52d622d945bf929f22b24a5cb5b88751df618e431690771a8a1a8ca0b8add1d1a247cb89893119525c7c367902320b65824329904aa0b7249ca7c905aae3f3e3c95096bb17ce486487392b1256e5ac45b28b7f253e5af45f190e527463fc4ad78b4916c22dec80096c517be4b2c95792c12d7232849ca8aa91f363064b8f92c52d9646a282dcf9b124e1b3caf490230ada414c7a392630ca6166c243846b08da119c82d93452b1605dc2ff90632ac224fc49987512b215c4e5c594631f1e4a84b5d8be72432439c95892b716ae4754b588b6516fe4a7cb5e8be321ca505c9d18add1fe256bc5a48b6116f64004b628bdf25964abc96096b919424e5448f8f9b1552205c83384912d025c4cab18c9b24c6408c60c92c51ed25b0c64b91a919663e247f790cf243648947bc92c72dc6446cb7f8e73126640c666995932735408eb4490631062408cb115713923e124440b8add23aa2d5ca318b8b282e3e6c65390eb126658f4026837321fa588cafe8a912e3d3e2e60c92bb1f1e4a84b5d8be7257e4adc9d18ff12b5e3df45b28b7f253e5af45f192b325524a5cb5b93991cb647545a48b6116f64004b628bdf256a4a9c96096b9194232d496592c51ed25b0c64e8cb1199a3e8480691710cf62a4494c971f2bba34dc7768fdd082e3e2cb8e51a9951e2a44a7b959523521444b8e8f431ce624cc6699712ae3f306495d8f8f25425aec5f392bf256e4e8c7f895af1efa2d945bf929f2d7a2f8c95992a9252e5adc87292a725825ae4650939516922d845bd90012d8a2f7c96592c51ed25b0c64e8cb7196233347d0900d25325774b8f9686a1b7574c8d152819276110c90991ef087236cc21e8da525264a04ae88d891a8a110462793092e72396c3518fc9202e428c75acf8710f22f5c95d887b2d422fbc49386cf1832437495b941727462b747f895af1efa47545a48b672d7e1b6443a8efb0afe3ad435196411f362d5c5b08b812d0a401cb5e96bb17d22f8c87390e525524a9c94b92c12d6e5ae46509395231a474440b8807113a32a4a318cb521b640c4ab9893319a63a5c7ce917321fa4cb497a93591d3e5a1c7bb8f47206a166c746891e9eef564c45f8ccb1e863ffc7858f771922470cb5a517399a624cc6548b5718322f5c56e8aa9263a45cc243846f08d611b4233941525ce4d2494787df0ea234e449f96791d225b728b9cf9b123e4ed473e935925ea04cc99655739f3638f483595c9263940c660c96a1124e47545ab88171952201c8e88f9b2bce38f483595c92639579ea0b93a315ba3fc4ad78b4916c2518c5bd96a117de3df45b396bf1702401cb5d96852d7a2fa487392a9252e5adc5eb8be321ca4a9c96096b9194232d495d90dd256e4e544938aa91266334c42088311f3a2e2c7a390012d8a2f7c96592c51ed25b0c64e8cb1199a403474694052bba2a3c54894f72d493a360998e8d265938f649882b11ce637941718e3d0169436ea0b93a315ba3fc4ad791d516922d84a318b7b18323df45b396bf1702401cb5d96852d7a2fa487392a9252e5adc5f190e5254e4b04b5c8ca1195232d449892bb21ba4adc9ca8aa91f3616c4829867715223e247f790cf2436400cb628bdf25964b147b496c3193a32c46668fa124f6236c79e8cbf2d36334c877939b1a725a1c65687df1d463dac8d18deb258e436c7bc569b995224c40268e7323665bfc9ff969aa4f72aa493d8831171624cc94c8e732dfd46365eb92bb2d422fbc49386cf1832437495b941727462b747f895af1efa47545a48b672d7e2d5c5b08b81200e5aecb4296bd17d2439c95492972d6e2f8c87292a725825ae465093950db23ad4b208aa9116a53e433d867928c62a449929495263e2dec7c490fd123e41ac7f7932d231a433c0e2921b20065b145ef92cb258a3da4b618e8d206a579c81892eb1266334c74b95931e7a43bc69c96ff0fbe099cab9919ca06343f42bf8931194e122c818893322e618548e750319942327465b891f2062011c18492ff054209b49424e8d808a454410591aca50324ec2218439087a110498497391cb61a8c40983a32b6221e445a887b2d42249c77d86a31f3659049408fc9214645c436786791c963e1c40986a31f364c94a4a931f21fa247c746906b265a13f40e293ad25ca24c484b8fb11d2e3f5c43952e590261d7c9728e971faf59848a98f371e223f5a9c8cfef27214a06b20887b2d42249c4098f9b295e523c8518f87264a43f4940932ca5d74c94a4a931f21fa247c83592eaa76b41ac9da8e8ca5d7011c975534da396) (ReplayFast.packedGroup 6 0x24ac36a843d126a3bec4519510ac7f24a498488bb2c7e04042249738ac7f24a49848e5b12563bdc36a86a32c7e42e48af971f0a9618e4316907712521b5435188bb248a24d42b68879124a236c43d8efb10ea3e1c8319055271651bc27f891f27625ca44238e110bbe1794454904b261e4d4a708d2451df6415443d970f1f36384447b88b524c240ca9a6d0fd2632121c235934ca06740cca9993189c2321ec492889f110e222c44490eb1e8e249c7a18ecb0b363f6c7ae9319212e3842b94c9251e6a5ca47d1571fa61224a472d892b0d46457c2a586d52e1e22ec7cd8413082210e4985893510f23bec4929245125254444458889124e3d0c7d1853b29593bde49586a30c7642e2987c91f0e6a1cdc3a8927d261d4fa609c93e8a76b4094a9991c0a3db47b44925281902a1244986530992764c24220892aae73236c43c94af12495c8e8a988daa6134c2449a4f39a0563ce47a2558fadfe4a62b4fc931005204cc0229287235a05ac9c9969f25120e641cd836d26de5b24ac791e8ad3f05ac49883a1074e06cc9b7912923d209a4815539381f64e4a79cc40123d554c645483a307520e74944891f2a0e54c4499875923463ce4439553190f61e8c498963d009a54c4ab090fd026a047cb63816b238241ac71e969f2e454a260999288a61324ec21c844326125ce44d292810f4624c472d843d088235149da90770c7618c4b3f89331716518c7c792a12d76486490991ef1b66369494995d10c7232a43ca8ef7189e1a8c554887b10f222a443a889f1f0e5a845eb8b57124e2fbc5f391d521ce5ac49588b65256e2dfc94f9159252e5adc9cc971f0a9a15242a5937f2bd21b6c60c8e7d11b63c5482995d31e7e22fc8ce94390ea23a8c9a794509e2b1e8c4988e9f28723c549a4969b123e00a4022826b20f55c7e49d84411cb6110c9849739087a10e46a29281276a18c443c887b2d423e1c5ab8927242647bc6d98da5252618ecae886390c5a41dc3d18ef70d462b74b8f95ff2bd25c4ab3fc3732cfd3a7e74f8ea526b139f63188b8b28c62d5c8ea96b116ca2dfc94f96bd17c6439495392c12d723e3c95096bb17ce439c8ac92972d6e18ec83b94172746418ca37891f09ca4fbcb43967f1266334c418905327ba43bcb618f69258a4b2c5ef96c520022dec5b08b492b5e3fcc8e2928f08d2119c98c569b88e211b498c567fac7a0134a1d8135023e5b1ab8fcf9b189e2e2ca318f8f25425aec43c8bd717ce21ecb508bef21ce3e1c5ab892723aa5ac45b28b7f253e456494b96b7113e21d445487a3195224c477b86a3282e2b74746891f2e3e1b3caf490231f26513c3ee856d20a64bd435e86bb28724e2c99688db269613fc87e906327624c64423848723954ed690991ef1b6636949498c4f0d4624ec7e4901721461f743f0857f1a723e6c3519641204a2d5ca0b93a315ba3fc4ad78f7d16ca5afc3d18ca912623bdc43d8879115221d444f96a117ae249c5f791d50d9e2d2460c8b6117025a1480396bd2d762fa487392a9252e5adc9da8b8b1d1a518c48f971f292a541cae8948f2cfd4ed63d18ca918325a845f78f9b2c8240945ab941727462b747f895af1efa2d94b5f892723aa2d245b08b81200e5aecb4296bd17d2439c95492972d6e2f5c5f190e5254e4b04b5c8ca1196a4aec86e92b727323bdc55493b51066518c46d8b7b1e6e3cf445f8873197e50e4ae88ccb29ee3e847c48fef219e486c80196c517be4b2c9628f692d8632748778cb12d36334a9dac9272a0e414c992931f1d864ed497a8e7d26b14a06b9c8f872501563e07f958ead4b2a3c54894f70a165a92b89ce5b1276110c98496a1124e47545f78441189e30643188b8b28c63e3c95096bb17ae2f9ca0b93a31fe256bc7be8b6516fe4a7cb5e8be325664aa494b96b7242647bc21c8db3087a3694949863b2ba235144988ca9274a5c7a940cb571cb64a0431d9077127610e4220843d08864c24b9c86a310f63bec43c96a1124e5c4caff970f2bd245c4ac88add01ae4bcc9a8905b207e24c4654934523a2175c44e916920c6236c8a98f11228e417497a9358ab2324ec2208c4f1cb64a043188b8b08864c24a318f8f25425aec21c887917ae2f9cb9c887b2d422fbc873892723aa5ac45b28b7f253e456494b96b72bfe3bec90991ef1b6610f46d292930c7657446a294172b22205c4988ca9274a5c7aac8c93b0882313c72d92810c622e2c221930928c63e3c95096bb087221e45eb8be72e7221ecb508bef21ce249c8ea96b116ca2dfc94f9159252e5adcb5e8be321ca306495392c12d723284a0b93a31fe256bc5a48b6116f64004b628bdf25964b147b496c3193a32dc90c92b1256e4e5443a8efb242647bc6d9843d1b4a4a4c31d95d120ee35143518aa9116a53e49fb867b0cf22a447c48fef219e486c9128f79258e5b8c7b58d371a725bfcb438cb322361f047518ccd201a3e84ac8893319a6427c9cd8ca92b263e2caee8f4723ba37ac2cd81772821564649d84432612396c31894631716484c8f784391b6610f46d292930c76574483b8d450882313ca0b8aa91f3658f47398133194e3e2ab89c93b08864c24b9c843910f221ecb5089271df62d5c72d9281242647bc6d9843d1b4a4a4c31d95d120ee269422086a31f365c4c2a592f326a24dfcaf4903f22e2416c4988ca9268a))) (q (ReplayFast.packedGroup 6 0x3eb49d281bb123e24a427188bb2d4d4b5e3cd92d6ad4f41dc49a87a920aa5a9ca18886d2bfe4ca4a7f8227233549269b08ecb249141c643c8925126a1ea47cd88b5110e21d496a8fad037624a445d907126c253fca77534da69a4ea28edd413192d4d368498e5b0d4e21e47cd934d212621e47cd89252bca396c35394c511f2503c22091db123e138c2779677926a415444e8fad2cee06ec49495d90daa5424aff964ea3b7249409990c8a81f450486453a9abca3bec72d94c5124e21d443c89251f363eb49d494ff0dba53baa62d5e5088224eab73c929182e539496296e6ae170404994534d924a21ec4549141218d5796af288f9212624ac43c8f9b126a15f49a6970b123d4d3649a87a909c613bca18570b924a04cc43d90c6abcb424c43c8f9b2bca13a4785891eabcb24ec21e95e52bfe24ec221921323de396c8498da52e1610e46d9893525261ea4ae8934d298a24a460c940f23aa476c7f384e309de5a1c7e89350ae2f5c5c9624fd19256424c49a87a9088650347718c4f10f22f5c72d96d71716518c7c792a12d762f9c56e941727463fc4ad78f7d16922d9c5bf929f2d7a2f8c95992a9252e5adc95d92bf256e18e43168d451fa2550c94796d1219d3f9eaf28fd1123d503eaf2970b269a53148498879124a24ec7cd940f10f6431aa07c929124e06ec1178135023e503c79c54c5a126396c49d96d7126a57fc221892b0d4257ac9bf893b124e57fca625425a3a2205cab78930a98b1b4c72d86390c5a424c49a87a90872110c3509351281a3b8c81f94c4a1ff249c22195b1263251dc87f4f0b924a04cc43d90c6a69b424c72d893b0886579449586a120313f468498879124a04cc43d9426ae17579449d84431cb6424c49586a10c764062af2c93b087a5792a2dc7592d595796af28934adaf24ac35096d6abcb369449d8443242647bcaf28929087236cc9498add282e4e8c7f895af1efa424c43c8c191cb624ac6278bd725763e6c2be87a928b657446a2970b23aa476c5a48b672d7e3f44318862d0c722e2ca3192a116fe50349a896bb253e3b8c5f396bd257e2f8c95b92b325524a5cb5b934d123e138c2779687251e4a447f790cf2a8724ac3189463171621e44928c4f17ae3e1c5ab8b6116f64004b628bdf256a4a9c96096b919424e5490d922525924b147b496c3193a32dcb7192c71ef22fbc0dd9542a51f247c9478fdd08aa116c49f96010f7e48227e8ce5b212624ec2219084a69b249443d8e8ca6c7049481c570b90f22494af28929124e06ecaa1c9251f363eb2a2dd0931256110c72d863b2109579649a90931cb624ac350893b08725b5c221857d0f5257acaf2937f124e18ec31686390da650349a8903f1dc6531683b90930f5221e449284431cb63e6ca6290632512247c43d89ab1dbe516aa62c879124a236cac596890d621ab443d93a52b92247c90494a72096175ca62545b888624947cd90631e4645a48e8887b116a4074ae4945b26323cd47649542ae030bacb80970b126143467c792a12d762f9c95d90e725624adcb5893a31fe256bc5a48b6716fe4a7cb5e8be321ca4a9c96096b919424e545b08b7b20025b145ef92cb258a3da4b618c9d21de32dcb7192c71ef2489490d90cf1fde3e248688a8ead3740fc9aa50d19522142c2879414a7c720c441e8f46ac7f4dec4df937ea61324ac3188fc8a25341ac2489128a127424c0808879124a4c2447c963f1cb63e6c43d8efb10ea3eb4b508927275245bc36e9508a753249c34c888b11f24a34a27893520aa110483a5093a61223e4b1f8879124a396c49586a32126152c9bf86dd124e21ecb505093a1264c2447c8e5b12561a8cb1f8879124a21ecb5089270dba5c3a9c5cf0f2345424e7cd930911f258fc4958e5b212618c443d8879124a3a3477d96a1124e222c35186dd289e4e2c27e93a915ba24d44958e5b261223e4b1f8879124a21ecb50892711161a8c36e944f10ea3bec7cd905527c610f47d6928d20e94f8e495930911f2396c351963f10f2249443d96a1124e1b749bf856d1df6222ca279055189e2f5ca0b93a31fe256bc7be91d516922d9cb5f863117164a84b5d8be725762fbc87392b1256e518c5bf929f22b24a5cb5b96bd17c643947c38b5716c22dec80096c517be4b2c95792c12d7232849ca891f0c76362431c862d20ee4f8c86888751b662aa47cd8da52d36474440b88a92c12175c65492f526c632d49968135023e508c9a688db2c5222ec7a1950d18323f447858a8f258a50146488f692446509464d96c31ed632c46568ccd201a332480593c11f425accb5a96c11fce3f84ac392211fbe353494990111b6a485c6a28f72a69b418c468907522d240fc9a9569ba61223e4b1f8879124a5a84493888b289e434472d8f9b116a50e43d1904f0fc258a445c8931083a46bcb3f8f3112663e5c829932d2d364d32849d30911f258fc43c892510f65a844938e5b12561a8c84950d188924c2447c963f1cb6104486888791fcb5a8449250d19256249c36e86a31116513c47c8efb11a610e483a905512694fc690d922516f64004b628be125924abc96096b9194232d46658fff2d6647d47ef8d811fbe35fc9f88859280a465c868929525863da4b618c9d1ed632c46568fe4aa23249409a83c1218d58feb1f8929261222eca888101088e5ce2a88c9291176) (q (ReplayFast.packedGroup 6 0x41dc31686390ada15d48008add2d8a2f7c95a92a725825ae46509395204e24cc669901303da2fc496592c51ed25b0c64e8cb71d963e74a7a8807102e32a46588ccd201a47248f792932ba25c94a028ed4a39324a445d91c924563b149f14ecba46636cc48f92131d9647bc94995d11d025054877968708ae4a42813c929009a0dcca2991352ac2409ca39901f1eb646649c04ecb925222ecb1291c91d96236ca4591d71e6a41547a3888711ed51de43d89251cb601ccb8593ab0d463b7c86390fd237610e449a96a112523cec7d196772bca45c436a94772bfe1bbc2ba931b263a201c40b8931296607ac72592e11ce624cc9198ecd1dab412c9f19688a8ef4eacb8586a3124a396c039887b1dbe431c87e926f2376110462796a1182e2f5c95d8b572a7a2aa449496fb2b5e3df45b296bf026a10e443a954b16fe401cb5d8be7257e4adcaa68b4916c22dec80296bd17c64acc95492972d6e1b3c5f890e5254e4b04b5c8ca1272a36cc21e8da52cee484c36a91ef25261b4c3688d45126a362479d891f1f4638547ed95e5202e41dc318863917164004b628bdf25964b147b496c328ee47444548817265648cc980903f0ea245a493e90632d12412aa3bd3ab2e161a8c4928e5b00e621ec76f90c721fa49bc8dd8441189e5a8460b8bd716ae54f455489292df656bc7be8b652d7e04d421c88752a962dfc80396bb17ce55345a48b6116f64014b5e8be325664aa494b96b70d9e2fc487292a725825ae46509677202e18c45c590012d8a2f7c96592c51ed25b0c64e8cb70c724aec95f92b7272a36cc21e8da524261b548f792932ba21b4c36888771a8a24d479d891f1f46385497a8fdb2bca53d4a3b923329b63a04a538ca9282a51346588ccb201a5c76b8e8add096e3b52b8ecf8919623e74aee8fef1db6433cb8e96fca8ef10e443a94771942327465b96770882405c83b8db3087a369490991ef252621dc6a289351b1224a443d95e512660dccab0901f26561e8c45a90ff26063cbc04a8fb5294e3d0c7ea923b2686226c7668e81276e173a995c93119525cd2981c04d10ee21d46a28935087a24a443d96772bca22d487f8f2f012a024ca3991352606028499593751182230c7a394a71d9a54d2995d4730a6e14ec995971d1e8650f4ae751bb924a21ec03990c71e763e8c97a96a112524eacb8586a32cee579449d91872376457c85c970f2c4a3a6c7598545126a43f449d89291176522c8e4887710ea4924aec889d29e9522e494948b1f41492649d892924921f2c82a8ed91f4314dc9198fa0a37759dc126844911765ce272dd3ab10f6396c24793a5123d396e72d93ab2e161a8cb3b95e510ee46ec31d904d087210f449a857d0f52146c7418927281a40fc904937ea9eb43f40929318a41324d42be90770cf6482445a906323a245a2741d3ab2e161a8c8dd863b209a24d42be95e50f52146c4d284390c7218b483b887710ea24940398e5b10f659dcb508f3b218e0254494891f1dbe43f409a95eb26fe1b4c87f8807284a24cc9a89233281a3b8c7838ea924fa3d0c9f1958aa09b5c2c9d588771cb61a8c43d893512762494b3b95e50afa1ea428d915f12525a8449386dd111646c28ddc9351cb646ec9d55721841a5c8279dc925026601f4863561b9172236a72dd3ab2e1621ec492967700e64074aef8441089224ec8c38875251a236ab85c92b08822494495970b10f601cc80e92f5275659dc49d8e5b124e1a64445887510ee1124a77956b29fe454c1008f7b238e586c79d93769cb721ec49296a1125224ec49581012cee52bc2248faaae174eac49584412e1624d44c388770d4e21ec0808e5a9d1b01f47464e5b9276222c49589252cee4ca4a7f91b100e640740f38e5aa36324ec28091b120aa41327bdd2f503ce3e4ab85c92b124a59dc4938449130e577c96d970aaa3b221ca8e53ab90f624944918125207141c697a932cab133ffcb594ed1a52e5ada762cec51da1573665695cc9db73b6c48f4fa1a8a624ca886c9350f4a15c4b1b5179924e45e48868f44a52334dc69c87d30f9a24fa7b2cf8f25425aec5f390e725524a5cb5b93a31fe256bc7be8b6516fe4a7cb5e8be321ca4a9c96096b9194232d47c48fef1fee2d845bd90012d8a2f7c96592c51ed25b0c64e8cb1199a403495d90dd25564e647ce94051eca5772b6fc6dd0e0d5136560944d2dbd3dfeb7b921aa38b47147bf92909d6f024c75b4f9d9f3a3e84ac48ccaae5724cc66a972a9dab48ec2ac5209a362236c7889350a5af53dc7a18a8f0a222a42b3bc44311f224ea848d09112553bee5bd96d2a44f3ec448f52cd9ed6446c6598cc91986402c96696b52d82489aa62c6dd298a249a848c69321215a9ea3d891ea98b0f440a39446a753025c05a534d9246204ca8355e5abca112c9a693a89cb72494994901d29fe424e97a9406a69b4d348498e5b298a23e4af296a7088224d43d488791f362494353887b1df621d496a8f8721923eb493493a52b9206ec48f84e32cee24d448f84e320aa24a445d89ab10f2249409a87a91f36500483b92d7116a4c6490488871daa50c49a995ff0afa15ac2bd903f2a1241c4a7f8643233619147d291d71dca4eac9bb88631ef614ec7b1893f28a645447a28e8312660634a7a9332ad4f5794849934d1cb6531447c863b10f224947cd887b1df6) (ReplayFast.packedGroup 6 0x4a7c8ac92972d6e5af45f190e5282e4e8c95d92b1256e498c7a3891f1d8e47746f5820f238a30647f992a72b5e4b045a496b916c232845bd939520025b145ef92cb258a3da4b618c9d2d4a32dc90a8f9d219e486c9128f79258e4f5c7b58d392d0e32cc88d8ebd0a0e50549cd5381ad622d94b5f92a12d762f9c8738c4f1252305ca72944d25524dfc94b856d0aea5adc56e90d11a6e34e4b4387cd20ae141c921893f270223042ff8f469fff3b2cb8593ab271218ec21c8933088246ec49391d510f6396c9b18b570c622fbc43a8d45087a369431c862d263a2aa435196770b7a16c482993e32d1224a4a3193e4a59f331c96796b519963ffcb5990cd1b124a929f2cc4f17ae5ac45b296bf17164a84b5d8be721ce24ccb448c1925524a5cb5b8929282e334c6d9892524264dfcb878e970aea22dc79e8add1d1a47bc48f9293234657443ef8d3921a157f62208c4f17ae4754b588b5716ca5afc5c592a12d762f9c95d90e725624adc6a284391b6610f46d289a5124a01cc351967724260134b1e837321fa04d408f94f52ac2552c8298b7f1ec64a7c7a296bd22b250ec5f192971262329c87296b70f464e6445a94df2bfa19d48f78a912526574474293e52b5e2d245b08b7b20025b145ef92cb255e4b04b5c9681189e2e2c9bf970f0aea44d456e96230612563a742c92911824f829c4d31d1d964eacb8586a32cee11047e4531d926a46ec5f78bd725765c2c49386cf183243749d591d52d6221ec72d936316ae2d94b5f892928c62dfc80396bb17ce439c95492ab2cee484c36e91ef0db21b6c8b88ecb15521a8c4928877263a41dc37886310c7618e43778c4f17164a5c94f843d08722694b5b96bd1b4a36cc6a28be325264394ae892a725825ae46509395271224cc66994db126232a465a8f9d1d0a4744454889d0bae4c049a8903f0766418c1b6836711b6454c788949125ae3d149f294132b5e326c5a48cb116c233345bd90012d8a2f7c96592c51ed25b0c64b8cad2a424e6cb439593282a412c28395389d0b249472d807310f64eacb8586a32bca59dc5eb8aa926c62d5c8dd89270db61b6436789291832518c7658875263a18e43788c4f0c622e2c31d843d0872351490986dd23de36946d992932ba241dc4d293891d0a53d48634e859266334c5f792bb21ba249c8ea96b116ca5afc5bf90072d762f9c87392a925564a5cb5b929f2d7a2f8c87292a725825ae465093950ce616f42dd85b10cee19e482995d3282a4f8c54888b511b64f9445f95af28722d245b08b7b20025b145ef92cb258a3da4b6190ef1a724a443ed919d1d0a3a1c9a15389acee58f4a12967f29ea24c433c97358f4622d298ec92510f601cc98e90c6a83f4754b588b652d7e2dfc80396bb17ce439c95492972d6e328465a92bb21ba4aac9ca93a31fe256bc5a48b6116f619dc8298a911ec6564c7c48fef219e486c80196c517be4b2c9628f692d8632748778cb12dfe4e6c6568c9728263d141b6941ea0634aec3678c1921ba4754b588b5716ca5afc5bf90072d762f9c87392a92556313c94b96b712524e8c35190a315ba3fc4ad78b4916c25a14b5e8be321ca4a9c96096b919424e545bd931f0cee19e48298a91116a564c7c48fef219e486c80196c517be4b2c9628f692d8643bc69c87dd202d4c76492887b27565c2c72d93632376249c765887710ea2fbc5eb92bb0d9e306486e91d52d622d5c5b296bf1252518c5bf90072d762f9c87392a92556505cb3b92130dba47bc0398aa90d4643f409a811f24de4c6c98e8d89115a205c33b9053088210e46d2893119522a447b18c4f1b6635149498f8927ca3d1494b95d12b5e504cb5b8b49272e327c5b08cb516f65a147ce96bd17c6439495392c12d72326c6588ccd21462b747f790cf2436400cb628bdf25964b147b496c3192e32b4a9096872dfe3d5473990312e693b2e49a88772376249c49d888b2e161b74492807327561a8c43d96772bca3b2c409881712624e2483b86312c12177c2eb92f52912455499695d92e1222dc0998135023e24a47d2904b2cfe3b4cab35389a7563b2c40b89311026474443b887523765c2c43d9363124a01cc863892712761b74b3b86a3124a579487e8133026a047c98e9053116e5854a229055271248cc7548eb1280d4e26b3b89332ade092c9c44ecb90ee21d48dd892712765c2c36e892500e64eac351887b2cee57947658639234224cc863893b111643f409994f5123e48cc82988b72c2a52143e7905508ae51428d0d70b27563b2c31d86390c6241dc43b88752376249c49d888b0dba249472d80730d4621ecb3b95e5009a0dccb1e946f2ac243f409a811f29ea247c2df90531ec622dcb0a91a11e8a5214a2287cf20aa5144a1d84571e9624c48ad87a3095a3a1c45a95b107de0fc4969901d07664bd4a5e82b5055a4ddc05893931bbd3b2e8dd892710f64d8c4928073261a43f486356159276222cb0a959ea8ef18c42e9946f24654d8e9b18924a377249472d807315524eacb8586a310f62f5c95d967724265794b508fdb1f4654f479d90c71252305c97a891f1dbe43f409a96fb16ae49bcad78f7d16ca5afc8dd8441087a10e46278da51b6624d46a2887510ee552caa68b7f1692401c5b096bb16f62f9c80292bf2d7a4adc5f192b325524a5cb5b947726123f249bf970f1716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c995907308823f22b98c9331b4a436c3ac87e12ba2537cb984e3d926201cc71e83a1074659faad8d5ff02024de2995c9351cb621ec492970b2c061b3c49496a12cee484c36e91ef0db21b6c8b893ab23aa41cc98e906b00e62aa43518441087a10e48518da51b6621d443b9293265656c4ae8968523a222a444e8807102e17642f08e3d12625a7c49988412e06405c7c091530afe569c48f8133008a4cb497f915125ea099c9ac93a922f5569e499892920d601cc24384bb0c32569c822938523d624fc06292f50ea2425c9ac92031f3202d2b42d0732cee484cb8596030dba47bc21c8db3087a369494995b12ba236244928e5b00e61b3c494887b265621dc43a8d4527561a8c22090a3189e1b6c8b891d5263a41ac9b18aa9202e46342bf92730f461f8405a89312d3e5a1449988412e06454c86d891f0266011499692ff22a2082c13380c5236e37fc71f9336a1b724cc86d9494ad0b5c2cb0186cf1832396c43d892512525a845f78bd726c62d5c9d591d52d622d94b5f946316fe401cb5d8be721ce4aa48398441189e4a5cb5b941727461a8c8518add1fe256bc5a48b612d0a5af45f190e5254e4b04b5c8ca100e659dc90986dd23de10e46d9843d1b4a4a4c6a288752b62362480b88772ba246343d18ca9196a24c498e906b265649cc05a92bb21ba4aac9ca9171009a46cc73992eb1c7238fcb8885bd0b62414c99b927b2e4556c64928e5b00e65c2cb0186cf125221ec839932b10ea4eac3518441214610e421e93632cee204c1ce83a92b6224cc3ac88372a6221cc7618f372e053b0ea839053123e4c9409980451d86426c0ce55b187460ea41ce93ab1026249472d80732e16580c367892910f641cc36e9171263a41ac3519677009a38f4a2991b30f4612443af80bf1c4256c448f96612a8e04cc99b932d041a0672995d6772e164eac3519640ad3f30645eb92bb124a24a4b508bef21ba4d8c5ab96b116ca5afca318b7f200e5aec5f390e725524aac2208c4f252e5adca0b93a315ba3fc4ad78b4916c25a14b5e8be321ca4a9c96096b919424e545bd8b8b20025b145ef92cb258a3da4b618c9d196e3e746a28073126232a48d48cb12532333480696872dfe5774173969f1db554c6039967710260e741d49531251222d448f86792929580e8398e5b263a41ac43d936316ae24940398aa927565c2c3518bd72cee249c5f896a11fb63e8ca9e8f3b218e24a460b92f51c2a247c09a8935091a121c24889312c0641dc318863b0c5a17542f28b8b1682110421e887510ee552c995970f26fe02b405b856d0aea54cc84b81e503d6409c45a8f5d1c9624cc44488e91e865894b3085350ea224fa995cca90882313cb7d95af1efa2d94b5f92a12d762f9c87392a9252e5adc5a48b6117024a7cb5e8be321ca4a9c96096b9194232d45bd90012d8a2f7c96592c51ed25b0c64e8cb1199a403495d90dd256e4e6421c8db3087a36946c48d45126a247cb3b92132bca1b5437791ef2526574499594a7289a5c72b01d3ab20e65c2c35196772c0611047e45603a7564c7443d89271e76247c2488931126a396c49296a112523e8c7ed907320d601ccb8586a32cee45c436a9641015a02dc84b81eb0882428c7255073926a249443d970b1cb624ec765931d20d601cc9d586a320e617542f29603111652b4b2c935b25ea4072b2cc92500e63e8c0f680b0a95b49cc1f894deac072f5cb8593ab20e618c45c5887b1cb64d8c5ab931d0baa2d04b588b652d7e4a84b5d8be70c763624b018cd31276549c4928ecb2cee484c7ec906b00e62aa435192bb124e2fc4b508fdb1f4654f479d90c721ce24a460b96fb123e04d495892a92b5e12449558b49126232a46a28b6117024a7cb5e8be321ca4a9c7b796b7273221d443b928d2a9652b4b8794e1015a38d4a3d8add05ce425c6d2965922ce45b47f783051c86433c6d99739197a4a4c62793f0a0e7249443d970b1cb624ec765931d20d601cc9d586a32cee41cc493888b10ea21dcaec89291f9224ec493888b0d462494b3b824d203a02dc7cb94bd20aa58529d4c2e3275141ce492887b2e163b2c9d586a32cee5a847d1892910ea4a3485c95df20e5580e492887b2e1624ec765931d00e64eac351804d06e6580c83b86310baa064cab0813510ea4f84493888b26b64bd480e53e1924a3b2cb508fa325ea4a349f05603924a21ecb858e5b12763b2c98e906b00e64eac35188772c06249c44595d91252013403996772c821c1c71a85752365580e43a892510f65c2c72d8ecb263a41ac03993ab0d4659dc7d18f3b123e12444988e73251a52b4b2087070a8a580a765c925230e3e8aaecc93b124e1b74b3b95d92c82195482880b6ac07580ca29531d926a4c7476593ab2376249c8ea887b1cb64d8c5ab8bef124a01cc554970b0d4659dcaf2938920ee18c431d862d0c72110421e8439134a36946a288752bfa201cb0485df284a4bd4499932d026604d4919954b1da6412c9f193e4abfb46ec5f78bd72756249c8ea887b1cb64d8c5ab970b271218c45c58ecb0c7610e443b88751a8a36cc21e8da50882313c31c862d20ee4c74492807315521a8cb3b92132bfa24cc6698fff29ea4c6499692f526b63c349ae888b111e47bc94995d12702518c763883127c93b1e8ea96b116ae2d94b5f8b8b25425aec5f390e716fe) (ReplayFast.packedGroup 6 0x3da4b618c9d1962333480694f72e224b5cb438e2b1c5e0f1ca909157195a4f7464b90ef2826334c02683732119403660c8f8f25425aec5f38929282e4e8c7f895af1efa2d245b38b7f253e5af45f192b325524a5cb5b8b6116f64004b628bdf256a4a9c96096b9194232d496592c51ed25b0c64e8cb1199a403495d92bf256e4e647ce92992bba3b6cb4356a3ad462492b57c93119524ffcb57569d916e44f277dcbdf16c23bea847d2bb1f1e4a84b5d8be7257e4adc7be8b6516fe4a7cb5e8be325664aa494b96b721ca4a9c96096b919424e5465a8f9d1cb2504c8478c9b169232c45b08ccd2d3a2dec65690012dde325a8abc933009a0dcc8ab570b87023d12b40ccb52d0232a2801d0032d89462e31d95bf12693c96792918aa7574eacb3b970b0d4641cc22089352bca4cac2ba937ea6575c2c9d5932b0c624c7443d89252a7659fc2489685123e57fc746567f924a4eacb85931d265641cc31d89a52a7659fc6698e5b087254542208c4f17ae21ecb508bef0c622e2c9b18b572c064754b588b6528c62dfc94f96bf25425aec5f390e722b24a5cb5b96bd17c6439456e941727463fc4ad78b4916c22dec80096c517be4b2c95792c12d72328471e8c19258a3da4b618c9d196e4aec95892b7272a579443b8d45126a36cc21e8da5219a36242f285d520ee41ac0398aa90d4659dc909893119525a7c6588fdf252647bc210841911163ee4a48935b24e64bd49ee932d23d64b3c09a817f195a476cb63567f8c7618c483b83732cfe51bc8fd8930aa2b18ec318907712665454b3f95ff2d0a24c271ed53b2bca41ccb8593ab265610e443b8875126a10f498e85e50baa177431890772c06396c835892500e61a8c43d96772e1e3a34811891f1c7a562c46d92730d8253e49fb8f4725b23d0a71ec92510f6396c98e906b2bca4eacb8586a32cee41cc995863b08725c3c4d286312a763a3448f84911c7a334ca8a89352c061104b8d856d0c7218b42439415189e2f5c9b18b5723aa5ac45b296bf17164a84b5d8be725765a845f790e725624adca318b7f253e456494b96b72d7a2f8c8728add282e4e8c7f895af16922d845bd90012d8a2f7c96592af25825ae4650939510ee35146d9843d219a36242f285d50bba2344867889f0fba49cc9ad91cb0d764d2a867c91f23aa4e8c7f895af16922d846d2921329be53e48f793e3252650147ef91c51fde433c8fa9687252217fc96c553b95ba5794839970b27564cac21c887710ea351449a8db3087a36942208c4f134a4c74b018e5b10f64d8c5ab89250d4659dc4948c172e1e5454a9d8cd32daa3cec48f56d5adaa32a449890732e164eac9958935124a396c21c95e50d4659dc494887710ea10f498e85e50baa177431890772c0641ac2438e8f2d12562c93994f927ee53947a38f4328de477496c836d203d49ce43d9273113e50e4b2c9488a9cb5c2c9d5932b0c76362483990cd087a369421c8db32cee484c4948935124a396c03995e50d465c3c46d88bb23de4a4c7ef960310ee562c96b9689182e21d46a28441189e18c45c5931d0bca475443d936316ae2aa45eb94f927ee53947a3944d2e1a2fbc7b24e8fa0e65c2c9d5932b0c7624d44928e5b00e610e4af286a32cee24a4b87960308825c6c2b688771b6610f46d290cd1b124c742f285d50c7218b4835887b242623447478fdf252647bca56888b1f72596405a935b0fba543432988f723964d2c29c93e310b624fa747d70b27564cac318892520c651bc83988d1126a580cb3b844112525c6c2b686390c5a5054b6a8ca9182e579443b887517ae21ec72d936316ae4754b588b652d7e2e2c95096bb17ce3514627843d263a17942ea906b00e62aa43518e8f24e6227c3ca87dd2cb24d6ca268d3917de4bd4873932d255204d494b954b2d6e4342747c929182e53e49fb94e527c651343299405216e4d84b3c8e8f25215b569d5931d10f6124479d891eaa772494a8a8bd723aa5ac45b296bf0c622e2c95096bb17ce4aec95f92b715ba18ec8668d8920ee41ac0398aa9009a514c1b9953b2c7a44d40cb8e4728de04d4184829f1bda247caa5945f2daa5bfcb888f4d09222dfc5f796fb1f1224c4654929f21ce56bc7f7943b2d7a4aa45a490cf27aa2f8c94b8b612536486cb4b90e52d6e40049129397254e327cb628f79258232d45ef92c72d72332c9658f6719364b146588f69201a331cb6196b31ed65b8c88d8fdf20164f0494996b52d8240447f092212dc236d2a8ac63b0c6241dc835807312660134a2983732c7a44d40cb8e4728de04d408f83091bda247c2488931056255bca1d951527aa3d1473d9371050e0a3c05a8dff1c12378c7a9893cabcb41ccb8593ab265618ec21c8877126a36cc21e8da5134a43346c4931d0bca175431c862d0c6241dcb0191d51cb6249455486a310f659dc90995e522e21b7436d86ef0d9e47bc49492932d423f7cb4289312d3e59fc49994a724fa236c8a9946d274a247aa36c935090e12dc2ac8f1928da3d0ca358ea70ea24d6444f9300a4fb17943519677126a529c43b85d50bba18e431686312bca418ca379619123e1564243927d113e497c9aa87510e6a3a2c49f525fa0ae3c4c92f9358a4fb247c49a94f925e64f8c3a8873524fa4cc2b42c9350c6259dc3d18491213e247c499837328dd4caeb3b93ab2e16)) (q (ReplayFast.packedGroup 6 0x579c6a2918cabcf334c499892500e604d443d932d25ea21dc1b68e571ebe30645f78bd723aa5ac4494946316fe505c9d18add2e662d245b08b7b200a2f8c87292a72db22aa49d591d1102e201c44e925728b242fc4988ca91a8a5984144828b283e579c05a935911b6144428496aa9e23248c80390911246401c3498f111f91436e60c8bd723aa24a4a0b93a32e662d245b08b7b2da62f7c96592c52d965ac45bf96bf17ce439c954900517c643949538f6f2576437495596d919424e544928073102e24c46548d4523513c4649d8da51b664eac80791ef2526574462789252dae01ccadb95ff0aea15fc2b68aa91252518ca0b8e3317de248c803869317ae45c478887a30fc224c46a2887b10ea22a490690bb27b6418c1b988db1266334c86d91532062247c71b933b026601147208dfb22a13c46adb893b1b4a36cc9d5900f23de4a4cae889252dae01cc2ba89291246401c3498d8910f621dc7888d4523193c4649496d72b6e24949d58923200e1a4c039917110f621d443b937519a624cc49d920d21761b646d28db3201e47bc94995d1183238cc5f78bd716ae4754b58946316fe5afc5f390e72552505c9d1857515ba5ccc5a48b6116f640145f190e5254e3dbc95d90dd25565b6465093950afe15b45548d8923a2205c403889d23120ebc4988ca920c60d9c81f8cb51d2e3d14b308d4522a6504c7888eb52676326c96b87c920f232c47c496f72436400c5ef92cb258a5b2c64b8cad273632fcac994152ba63d1c231850724be4d0e32c9342a6eb24ec6d28db32756403c8f792932ba215d449280731246401c3498d892d2635148c655b79246401c34993ab2b6e040412d91710e0d56de95c89229fe33fc48d4d1a9201949561b3947eadaf24a44928923200e1a4c9d58073281e2034b6b810110ee3eb444e912304b624ec8b88f7b297649543de95b6adaf4eac491857d0f522494803869300e6503c841836d125247b49bc96d722e21b749ba887b274a247a9bac93b0f5224a449293ab26ea590c499840121d65034a3f520d924a047c906547fa17651fc7a25643ac86524481e88b523a24e74a06d03f281938ce7198923200e1a4c8c09077035e4a5a8c0c9251c66401c36789230d264604318923300e65c3c7858ecd123e22ec46d97391e4657a443d88771f5a4b5486485751fca3f6c0f68135204e404c49952339c6624948c08923200e1a4caf58073020248ca8c0d0070d9e248c34993ab124a46040f380731f5938ce4948925037601cc7d65693902e5a4c49852fd8eae4bf2803c92500e6249449190070c6241dc49393ab1c665b94785891f2466500476688bb0daa5ce446d963f10f621d443b90c925aa418c2ba8fe51fb604d49f09027032e24cc01f804320260224046970b27b64da4764570ba96a24f41c4970a9d9b18c4492923328023c2c48f9077275624ec43d90c71fca3e8c7ed813525ea42ec766893306e651cc9ed903f12621e8c43a887725e64c0437790269d9b24ec85d901303ca07ac76692070f46454c8438930a46718c4785891f124a26fc83b93ab0afa1ea443d90c7026a047c9ba8933246622ecb9c915ea46724ec8558ecca6eb51cc81f940cadcb2494493892903763eb2719c9251246401c31889bf20ee249c9d595ff1c663b9c080940122be24ec43d90c7026a42ecb72893306e651cc9ed903f12621e8c98056e5927642eca6d893127b6418c1b388db1e8a454cb724ecd927642ec8758ec927b6454c1b3902107aa3d12764d0eb210f3a5c83193da9c672494493892903763eb2a39c04d06e65a628dac3af236a0cfcb63547f867e0eba803c92500e6401a857d02b2359401e49190072542248c43d8f3b123e51ec43d90c721fa248c45686a326354a86aff81012571401e492892712464eac351900710f6431c09a811f254224cc02690af28fe3f6ca3981af2e724b7412d5473a14642e47e49453226a24ec723830928e642ec97083d7285e38cc05950af924e21ec7f28928a543249c43d8f3b123e2494863811f026a43f480389230d464eac950947f1fca3e8c7ed92d5202607ac0f28093215e06bc12d50af923e21dc49186a321724ae47e49207215e39242b693b50da2454c7a0941921d63a5c17393e3015a421c7648ecd20d64dd4919930f1d4241e49a9547fa8fe4214b33893aa543249c43d8fe51251401e49186a32c815afeb5f90069f1f3e3c95056c3ad7e4a827becf7d16cd3fde7be8b64ad635ac45b24fef9fde3fda95ed2bd2d853dbe7b796b69edb3db4b5c5007a00e5aea950d2a12d75401680296bca53f4a7cb5e4ff39fe656ba987c75b261d37ee6fd891eac8f591c99055cba31e572a746ce8d1249498e9318922a76b57fc9da4f399e7224a2b66c43d2d99432e31b90ca9c6f38dc49d56098bc658226edcddb1bc557c6af88934a52f4a5c4955281a502248ab8dd71b12554e4e9c98920a84b204ca124e179ca6385a715d5ff02153da6b3b844ca58340fc3b456c5a0c6211a800d5b9124558feb1f892aa7d30db49f44ee7a2e23b9a7edcfdb124945ae8b58920a52f1b3c7e44ff198322f5c95d8b8b1252518c7c792a12d762f9c95f92b7282e4e8c7f895af1efa2d245b38b7f253e5af45f192b325524a5cb5b939916c22dec80096c517be4ad495392c12d72328465a8f9d124a5a8c5f792cb258a) (q (ReplayFast.packedGroup 6 0x46cc09a8205042638da866c929282e57fc2ba89232b6e18c443d8e8d123e24942be8073241a21dc43a8da51b664eac80791ef2526362449d90cd1fbe2aa456e86f7189e2e2c83b94631c662fbc803869323aa2d5c7f8906306ce0dcc1b688db28fe3d1486d903f1ec2468c6a28f3d23523c4624892629fe341dc494892527564f6c7f89091195204d41a390bf051a0eb2a0bce331246401c49495b70d26505c44586dd10f621d443b8f111d12413ca449053293222dc46d4e8990ee222c7dc85d7291250c2788c6dd111618c431c9077124a1a4c9d58f110f4624c4039920d2a42418c1b3837306da3d14499947f1ec240fc926935528721f2c47188eb0f9e597c91795d328a23a248ce55218c6241dc49293ab28de4f6c48f9091026a0d1cb1e8193265a42fc1d689331f223e5c388883127893c464928fb900e6205c90696271261505e60c8e3317de2f5c5ab8923200e4754b58892928c62dfcb5f8be721ce4aa4adb863117164a7c5f190e5254e3dbc83b92bb21ba4aaca0b93a3124a36943498db32756403c49d91ef2526574478887a90f461e7c3ca8aa9126232a4039939910f621d444f920d2a42418c1b3837306da236c7a2893319a651fc7b09413207e327cb569355196a53dc7c48ff316922d845bd96d317be4b2c9628f6d193632c49cd86f104460404b23539b8c7218b43498c4f26fe5b2c36d8c97195a4e6c65f9593282a574c7a384630a0e497c74f9342aa43249403987a3126218c483b93ab27b6424409a90c89e233c4449d89232b6e18c483b8929124a01cc43d920d2c4e24c49c9837329b624ca9c9c63120ee24949d5946f123e43ac499963d2ac204d4a43903f25e53c4649d8da51b664eac80791ef25265744adb9077125238cc5f7900716ae248c78881012245548e49d93ab2176481c8a99523250f418c74b5523a0ee4eac1d8903f26013c4643b887b18322f5c8ea96b11252518c5bf96bf17ce439c954863117164a7c5f190e5254e3dbc95d90dd2556505c9d18add2e662d245b08b7b2da62f7c96592c51eda32849ca893b0c7218b483b89252756313cb658c9d196e3c443d487a3155224c465480731fe232c4906836706e60db4a3f8f451266334c81f82af0572504ca918d4526aa325c099804523ba43446569287272605ac69b939b127a1f4c7a494149e2321ec49d863120ee2494039920d2c4e3c4485d95e7826a0db4b1e946f126643ac48f4f11a0ee18c449d892510f601cc906962712623c441b994db12653c4683b93ab076240fc9805627a756589c1b3836d1dae51fab13c92527564f6c84883471dae0eb2848c3851ce240b27f8cd4520ee4eac492946f27b63be47f855b79246401cadb81af212230647198bef17ae2d5c491900723aa5ac4494946316fe5afc5f390e7255256dc0d78c4f1da24aec86e92ab282e4e8c34990a315ba5ccc5a48b6116f640145f190e5254e5b6465093950366069c4928da51b664eac807893b23de4a4cae896272bfe15f4554807310f621dc78887a30fba22a4af38931195234e46a28cb51f3a46a40c581892726454406280c32372326c6588ccd2a4232b464b96cb258a4b2c5ef900324365bdc7c48a8f152219dc04b94951bf64c7a8d4c92500e62b744948bd717163a348d44f1190ee21ec49296270afa01ccaff893b1b4a36cc9d5900f23de4a4cae88923200e1a4cadb81af2146313c4c189291c662fbc6c48f11026a4cb40e294bb2612062c82486d922a20844a0c8931102e35148c65419826a21d443d95ff0afa15fc2b689230d260d1c9f49443217e247c49985a309765c0c420871128324d2430c8f3d2ba6541c7c2889d2b4d52ee0d78bef29753c4649289290afa01cc43d920d2bfe24ec4918693035e428c4c181b3034e4eac85d94bb031606248249393226a454499680c501860844ad18e37116a45ec8e888171c4e0edc49882af1e2152ee43b887b2bfe15f455489230d26428c62789291d1a247ca5d8491102e4c7c45a86791f9152ee49495ff1d1a2e2c492807315ba518c49191d516ae2f5c6a291a9995224c460c8929282e4e8cb998b4916c22decb698bdf25964b14b6596b116fe5afc5f390e725523b4495d90dd255640145f190e5254e5b64650939523513c46a4b8f111279589e49195b7035e4ae2788cddb01693fc6492807318322f5c4949463282e4e8cb998b4916c22dec5c596d317be4b2c96296cb2d622dfcb5f8be721ce4aa476892bb21ba4aac8028be321ca4a9cb6c8ca1272a3fc2a91cc191252505c9d1973316922d845bd96d317be4b2c96296cb2d622dfcb5f8be721ce4aa476892bb21ba4aac8028be321ca4a9cb6c8ca1272a40fc9aa8d452a464b5c80655b79252249449190070d264eac03995b72bfe3c44b13912304b65ce449d94bb10ea3eb44458f7a9e23248c8039091124a3c4409a8e571ebe30647198bef17ae2d5c491900723aa5ac4494946316fe505c9d195b70aea2b74b998b4916c22dec8028be321ca4a9c62796d92dae2aa46d286931b664eac807893b23de4a4cae893750f461e7c4988ca91a8a0d1cabb893319a6579c43d88a927d2507ca4a891eabcf1a4c7e453759246401c3498fc9124a24a4b6b80731e2256dc43d8877127636946d993ab201e47bc94995d1189e15d42bf856d2bfe38cc49190070d262d5c6c486d926ea) (ReplayFast.packedGroup 6 0x24940398fb70c7645c4ad8947b123e21ec9d2517b925250a449280731f6e248c349912310f6431c87e926ea85324940398929124a50a449381bb10f64072a14d123124650a431d86972aa64eac8bd96331bf3040412d517ba246248ca14955327565ba48b89662a853554c9d5892b02024c8aaa9c92500e624a44929553124e06ec43d901caaa72494039955321fa4322aa9c929124a448c83b955328523edc8f689230d32204c9d59325263641ac8bd81011bf256c407d90a322de1b74b3887ab0f4621ec43a90c91f5a24c49d29053026a061c0e2891f1ec63d141d583a5034e44a49b782791cda47a472480c31e8238a48ae517ba0d6248c34c881320ee02b471a87ab219259c40998187123e124449882e722f656fc8a8542992461a64891881320ee503c4925553924624a4aa98fb70d2650a483b96a69f6f4eac495956b02023edc100887b2039554e4919553091e247c43d93a4aaa7554c43d90c6aaa7554c4918697224643f493755539256248c492892927560404aa991031f6e45bc34b91b0a24724940399122ab6f4eac08095b6a247448c492812521914a0e9418930a9df10049c25123924a01cc49189251252448ca7786a712564eac84981bb035e4e34993916f2361424e7d68924a9df55aca7782011f5953e640394f8a36324ec493888b10ee3eb48d89092a82f0d141a79416a45b40fc98054179262474419e93f520560d9cab091dd12664bf448f51239c6622c48914f55aa8e3d5483c5123a00e38cc89186dd282e248c3498631245a1c1aa0bd0072246248c7199417236624a449280732c4e4c348f690770dba21d444593ab10f63eb49d28f97251a247c7b19499237e51149fa83af20be40fc8d151b3a82e448c49190070d261b743835417a00e448c36e892310ea38cc492892900e6505c83b91b31f5a3e5c946949911b546ce49291b3126653c47d65417924a01ccaff96a7200d448e7198923124a24a449d9123282e01ccb13d0770c6246cc499863120ee47b4b13909f126146ce49293ab009a0dccaba967d2c79505e491863120ee24ec8038693124a4eacaff86ef0afa15d403991ed282e46cc499887b114621dc43a8fad1fca3a3497a891f23fa3e4c8098ec90a12144445f8f42a82f47b485d930d924a04d41de90c6a24724ec7199007124a24a489195ff00e65a9e491887b115a43249d290fd2d4d48b649280732bfe248c43d88ad245a4e94b53d6a72619448e49190070d264eac95c81af2c82448aadbc22304b538ce7198923200e1a4c9d595b70d9e505c83b95d1111622eca8e87a312625c3cb9c88db2bd2418c3ee93db29820e448d7551d917641dc36786932a3a3ee4b4996091266194c9f18e96aba3248cadb94170c6218e43169077200e1b3c4928e3317de369434991d516ae36cc9d5900f127647bc94995d110f621d443b96730dee15d42be8c4f15ba2aa40398f610f461e543ee889f1262513469c8d4528fe418c9ed94ab056224cc66990d1106204d48388f92a1a32f5cb588b8b2d862f9c87393a32e662d245b08b81253e2f8c87292ad1da22494aa59091182e4342a3fd58b2d1250e432a8f929ec359ccaff892500e615d443b887510f6248cadb94170c6241dc80386cf1c661a4c7b0947f1262579c40b9067116a4fdc9e2906306e6562cb4489331e86414c875865526ba247c75391dd1d1a53729e2c9231262205c49295e70c6241dc349946f123e43ac248893324c658f4ab091b31d0a19d4a7a547f9246401c71989252b6e1b3ca0b863100e63d8443a887b127641dc9d5947f026a0db41a393e92c7a4cb4a558193033242fc48f893325ea3e4410787112c124f14a7c88d121393d8643a887b20ee24947ab811f265a4bd470d9609033253e483196891e8d51feb3995ff124a15f40398aa90aea56dca0b86f710ee21d449d8da51b664eac80791ef252657444918631171618e43169077200e1b3c7198bef0d2647545ab8bd721764f6c831836706e6562cb4488db28fe3d144998cd320a6454c15796611ec23514b2f94572d1640f4ad18f550caa4cd49ae8e0f06264e042849097233e08cca4b80b4ace721d449195b7200e1b3c4928693275657a4b39889f020252bc03996471f5a5a247bd5673924a248cadb9417200e41dc318893b10f621d434980732ce6579c4988817116a40f483395e91e2246d4a9155e78c6241dcaf351b5823e4322788c923102e21d443d89250d263b9ca5793a52d123c4448f5673a7563b5ca55906306ce0db4b44947f1eae59cc7a354ab924a0eb48958347290e047ca5550cda41a589aa0bd0070d9e2494491869327564a5c38381af2bfe01ccaef968921923eb412d88752b7643f47bd889d264956de4928e331246401c34993ab125256dc31894170dde01cc866888b10ea46d43ee93e52c2a413c8299488a7cb505c9d58923200e1a4c7198925125256dc31886ef0afa01cc86691b51a8a1e8c498887b241a21d44458aa90dee18e4316946317de36948ea8b572a42418c1b3837306da58a47a293e528723d8491751b590f6483443b888b20ee24947dc85d7102e5824a44893125ea415499681352cc246d4b84cfa521765c22b30d03f2cc14336492941700e615d4aff89232b6e18c483b892910f63a34906891f219a24c48d987a32a3d46ce49293ab009a0dccb1e956128a6)))) (q (q (ReplayFast.packedGroup 6 0x222c9d59039124618ec9b190770f4624c4b24879f0f2a0dc449291af2b52513ca4486550baa501c7549476a35f24ac36e83911176457c3ee91ae9e4357a449590071fca40e44918631124a4d8c83b837125120c14039830b28924eac31d87a31262592443d87ab127652ac1c6838f207e0ae44c88f211252424409a90bf265a502414581c5016a3d046ed808b12793c86491892b0c72468aae9c92b0aea4dfa8d1c91f124a24cc491945f124e1e7c49586cf10ea5c6c2b688d92346574c44f935b29124bd4790932ca89340e4491892b1fca18c4492936320ee0dc4944891f0c76401c49980732756405487594490dde3b2c76b94ab127551269d59039124624ac7f2863b0c624d8c83b9007126624941b89289123e43acb2495e9202a0c14039830b28be249ca24893b29560df481f967d116a40f478793531252424409a932d2e42477a787c92526c601ccaf48305061640e4491892b1fca18c483b83712512247c803893328be249c80a90eb289224ec9d5863b2c923c3c8488135265a083c8ef5449924a3ee4175901d0166490e97a96049e1f40e4491892b1fca18c4492936320ee0dc4944891f060a401c49980730616517c49393ab0c7643acb2495e9202a18e449d94ab06fa0e4481f8ed726a615b4b3e94f927ee23648d18f0f23bb249c43a887711a647747a19243289159f6492967d216138e671c8e3f2bc53f967f2892726c60dc4af493ab202a3dc49fc84149ee357a4492936300e640e4182830b2a03405493a901d2a0243f47b84fe5a6c657a4492807320724eaca0095111fca1eac05680b320d6024c98d90fd1f965a8c8f281eb03ca24a485c8e489fcb4d8c49280732a22500480389332bd240e449193ab202a49d47f28f3b1fb63e8c87e8929123e4c6c80990eb20d607ac0f2923f212e42e4724500792562494039903912464d8c9d5836f200e41dc318863b2c7a558408f813522d6521c15889310f464e4a803d5e926c6249403990a322d557a681c892326c61a8c49581af277d587e186836f082940e6492812510f640e2aa9d03f22114d8e43d93632aa559a631892b8a65f249408e932ea2c345840b355558c764ae2a6cc423084e5362aa9d5531246555435196692bfe587c80c95e90c76401ab0fc1012cd359a449195550d46554c9d589252c3e38cc31d88131dee4a5c84292b91f92428c493917100e65004b328837105e20d4499804d28a644d472383092cda3d42b32c8db10f643248a99665026a4ed4b3a9206ac3f59a449195550d46554c9d5892500e652bc719863b10265a24b0f973910f621d47d690c91176454cb328e15026a4c94add9206a3bb414cae991dd268e46ac1b9960aa3bb414cae99347234651048ee891eaaab24ac0809554ad1f5a3c49d555592564eac0d79322ac3f248cb348813207a24949d588b50f561ea4080887b00e602b4b32906b2c3d59a649196692aaa2494803863b00e621ecb3293a5123e4a84491947b2b715556492892b2aaa0404a575555925659a44939553020255547d5893aacd32494039966910f6431ab34d6692aa6248c3499647124a494431d90770d9e18c4af595df2bd215d48319289123e01ccb87947b261a4eac87e811f10f6407497a91511e46230ca5c4f2392463c8c72090531e6a408c9b04e41915a4c62a5cd2f51176454c49d9207297242ec81e83b5267647f41f38e411f3202ca8a8c925203a418c944891f124651ec10181e722a20134945893310623dea8a8d151032e382c7028e1d1f9a42b411c55eb924a554caf58101295d591e4929251124659a431d95530d9e1a4c83b93ab2b16591c039970f261a21ec46d9689218e599480e88bb22a6047c97a893b21764204af485752af6481ca5c96cd267640f41b38e4123fa0ed47cc83e7016555ee492892300e64e9448f947b203a1a4c43a8f7aa10324944918073203a4bd49d590812af5591e49289232cd2554c36786932bd64eac2be81012c8e21ec039901d2d124bd40f3957a9ef7248c8298f7b114a4c62b34d25120ee4eac495810126453c8608f81352e1149464919553124a494434986cf1f921c1caff94af00e621ecb4493a52cca247c491869328f63c84b345251a75624ac9288101264549460d7892aaaf721d4829957a9e433c8492851238aea4deaaa9c9252aa601cc09290c8aa8f551c9a85553924a24a4aa98927037601cc7d655539246554c891881322f61a8c31d95b124fe523cb3755b1aaa6248c891917b0c761a8c9d595b11bf250a480b540f85620ee2a14d429124a24a4aa989232246204c8bd863b281e01cc86490fd10f64e9448f9281195224c4351926f20d612347f28bef10ee21d49d595b11bf2428c56e8c4f28c62aa48ea8b571b66403c5eb95ff0ada4ed40568e3529be59c41738de512764c246a297112e6156c649489252246248caa99429102645ec31d940f00e6518c55491d50d462d5c6d993ab201e2f5c8b895b110f63eb443a88771fca4e94b3281ff17de247c937928127da12344988ca90f560b9ca6f8d452e2224ecadb8c4f21464de49848add28a615b4b98d73117164032a07c9230d462494039940ea2f74eac4958101264550a649289292852249c0dd887b1f4550a6a14917b20d624a449280731f6e248c34991230c76554c9d596331bf2405caff85752e0202b2b19d1231252) (ReplayFast.packedGroup 6 0x587e4929363210a41dc1b89289123e57a481c89230f5201cc9bc887b27560fe4b0f84151266450c86690ea9ce3421483b95e926c615f49df5379924a4de487e887b00e6431ab74d5ff0afa4c8a9bcd3791252421483b903912464d8cb748631277d5ba649293ab26c640e449195e9210a5ba483b86a70f520dc4944891f091e457c93c893321d639c476b90fb068e4c46b4c8f9126224d42738d0852072248c7389362a4f340e449195e9124a4d8c842907706e21ea49d5804d24f204d4aa98e712d315ba683b96e89ce341dc31d93bea6f34d8c1b8893b210a21ec81c95e90f524d8c9bc8923124a41dc03993ab277e18ec7388ecaa6f324ec9bc908520ee4d8c37b93bea6f3421483b95e90f5240e4491892526c64eac495857d0c760dc49bc8ef91d954de6492807310f6431a765c3b1207e4c02842d36306e242128f0c2e123c145060f3901ca31348444925085a10a57a4492903912461a9c3d4918900e621ec9d581af21064502842d5e92072248c3539189210a21ec4958ecb26f14626af4857d2bfe594c9b15085927621ec81c89232bd21a9c4929363275601cc84281af228239c48c45141924a45048635085a072248c84295e9a072248c9b195e91386204c40b89312a920404495887b203224ec765970ea0334eac492810100e6406483b8e712c9155269b19549125606bc9df5549a072248caf488171262204c492807326c64eacaa490772c9221ec9218ecb1ce224ea921c87b2072248caa48631124a4d8c83b83712512247c9d595e928b2204c40b89312c92175c40689c300e6490c6f68415205e42fc49d8fa7124e222c8e3935b283a4bd409a932c9f4f59247d387ab296942fe1fc90bf1251490e43d9039124657a49b188171262270c4928073060a0c2c9219363124a40e449195e9102e24c443d954920ee4eac409964900e639c449d50bf902641dc40b89312c925a4c406880723a2249485f90bb1eae047c825932d23be4bd474250bf926618c41b89077124a04d499691df032642fc97a94411f221c449b088d525cd39c649290c72a2239c2aa4c92526c621ecaa48ecb2072248caf488171262204c4e191d100e64eac1b89581082a40bc7e4943f035e431c80e9511296607941da811f1f855606492936310f655247659039124657a440b8931138601cc182830b2487249480e92432965552643d9039124657a49b1954922e224ec40989c323a2249403993ab06e250fcac084152146491c89a892727fa431ca8890f6ab0324948b8943f06e224ec40b89311026270c8e8807327560c141859581124e491c36792011252524485190971e82467c71c8e37016a04d485f828b24ae0edc0d3838d292e02f418a8f4eaa9324ec43d9039124657a440991d1124a01cc9b193ab06e255240d790c72a2239c41da5549a072248caf489c31f9143de0c390f69c4b3894aa496aea3db47b44945595951e2a44aca952aab0301ccac094b2abd32494039903912464d8c9d595e91fca57fc080892b2c8241dc318863b06e221ecb878ecb1276469420a9247124e4ff4a8890bb232a592481f89310f464c028d2c37120ee57fc49293ab061a036c49991a50326536c70981352b3a24c2b20cfe52bd259027f2d5e9124a01cc81c892326c64eac7f28fa320ee441c9df8df90de218ec1b89511295e1eac3d19241016638344988023005e592470f8de9127658146f68fa7292e5c2c157837f023e464c7e5955f294958164928073060a0c2cb0292f5202a40726f4c3712b820e3408f8de8a95f4d8c4928fe500e640e44918fa32a220dc483b93bf0c761bc437b94af275637e4af4901524ea407408f92f528de40ec20a902f0402465485b903f1dae4a0ca3a503b861a0c14185903b12664c04b028931268224eaa37c92526c641dc9df90391246441c1b8946f123e18ec03994b3202624cc9c9916a9f4724947f295e900e640e47d187ab248241ac98d90fd10f6431a7d1cfa3124e24947f295e900e640e44919363202a49d480e90fd263641ac92080b71c025404492807327560dc49d28415123e1244a3d89311f7258ec84b5501924a01cc182830b2a013e8e4928fe52bd201cc81c9363202a49d47d190fd263641ac05b81e5287d3f96af4892500e640e44919363275624ac7f290770c6218ec1b8945f1cea1eac3d189312c9237b47d39007125221ec20a83f9291224ea803d363124a01cc81c892312563f943188e750f561e8c49893ab0c7641dcb24945f1bda3e9c49383712512247c31c9007126657a436795d3261644d47c8887b082a3944b8d87e123464c1438888d925cd3e9ea0080ad1f4e5444a59802f01125c2a6f6c03f01de37b48d24e75a8be40e4491892b1fca18c4492936320ee0dc4944891f0c7218ec80389332bd201cc9d5901521d61054b24902f1cea21d4a5a8927248e44f4a55839107f259f481f8ed72cc224a4a7c93f70ada23649c591dca27b2494039893b227a3ee4986941ca96b592473a837128025444a598f45296a46540468089071240fc15c893d25e6379aa2fd039124624ac7f28631124a4d8c83b83712512247c31d9007126657a403993ab060a0c2ca2f892728921e8c498964910f63c8436e91af12523d7ca44c9270dba222c43a904f291216c482991192d393d7e318863b20ee24948488f5f2a4146be493892b0dba)) (q (ReplayFast.packedGroup 6 0x596aafdc925292a4c9448f90fd2bf549ae93584149feb3fd480c8920a8435b2cae64f598f5624d29bcd0e5256a2fc45ef91d526f25b4a97bc13925ed572e49a87a32b954b26495950927964c8aa07c34f281d5946b28892a9df73fbc77d92c8a2ff24d43aa917eabf701dc863561f82f6587a99dc925026a0ef4863538392764e0c99d83c92bf5597e49283bd026a45d2b74d6e91255448e4958227264d40967c88fba9ff724940dd949caae321e49b189212ae215d449a5571926a55c448f887b1ff555c6ab8893b26c6248425a929d22722494a9284f32cee54fca189025115e093480b5571acee54fc21c843d088224d46d28c4f2ae2448c7bf89210aea59a4b8a9417124a597c25a91391eb224d47bf89210aea2aa44928bd72842249ca929162a84324d47bf89210aea44dc25a8b59124e5084b588adb2a7a4e84b998b4916c22e04b5f8be725762fc487392b1256e36cc6a28929182e3aaca3286d52a9e1acc87092a916f64d448f78f891c063c0c768900525265bdc6488be32436327c8729003272a4a9c5ef81252c265b64965968119364b14b6595ceacbf59dc220953f126a3dfc49085752e2a2494a928925123e04b443d90c6aa7f21e47bf89212a7e24d4b2f863112464a7425a891f10f63feaa9fc6312a7e248c43d8f9b1dbd54fe336887912494bce49a891525e5578634a95e0a087248425e95aca41f24d448d8f7f2b593ff648d8934ae4f59dc22484392e4d42968528ffd241d3c264988f092085597e49a85751efe2482a96c8890f3222d28f1cf4323f33c4c78c9074a107420c5614ffb924a549409690c6a9af1e543cf955ca6e7581ca4c54e9a9d224ea96dcf9b25a955463e287df2aa152667c884b503254f2e43d823f048653fc4c582472cee24849e5956b126a454c43c887510ee2494a4c892704424b6c494906329c245f49b99183203a3e6c03b9357123e3e4425a94d7032d52669e589212ad621dc8a9893b29fe222c83a87c520aa52641108929247619547fd5499927653fc9e5956b22a6222c83a87bd0f8a21e4492887710ea5264794891f23f2418c8f18f2b2a5a1a64b2f51e39242478c0928207296e557449451f9924a3eac494812523f1526649d956b22a6222c83a87bd12461a64b2f90532932236ab95d6811f3a32a4498892519aa24cc6a28c9d2e5654fcb578e7928014066561949b15814ce649481bb26715be69d0973316922d845bd929b28c65bdcb7c8928ab9b327c64b8cb52b995526493822d011242ca765cefd286143366598cb12c5a325aa85d1652b4942de46390b6a86b50d448f53d1a2e201ec73c93d12a15450e1808414a5e73dfc9798920a417482c3518922a417482c49a519792423e6c03b9196a4171a74492812524155836b068928a4171a749b18921124a06a49058077123e52dcaf7520b8d3a21ec90556ed924a549409290c6abeb12dcafa506da5ea460ab67d3a32e663fdc5bf929f16922d845bd96d317ca439495a8bef17c24894a9e96cea20b3e6c03b9105123d3bb67768eeb20d940b61b982b122d20d1c19f902ca8073c4c862506d902e41b4a0152c7a58e4b0cb765311926a1d64af851338266012489955d789c2575ab6fc9032dbd3eee7dd8920a4af57cc92b5569aad224a27ddd23b262d46b636a88fd0e0d4f1e9e394c32359420ea8c8ac0a1d7418c1b888daadd318ecb74527992a640728ecd02b23b157deafb8920ac3f58bc73c5197923e52dc98a50dfa1be2482a85d50b12513ce60dd8f38a087247c49093ef1e86410c9ab54e3a9c6465c4939421124539c673b8e171e89448e7bf8921122a448aa0bd37b1392405ab40cca12d015ba64899016a5f74a7474392faa3171a4c36e918aa3c30d0c8f0537d8daa15d43835095a12a1b3c4dd937cabd3123c016891ead9f5b3c90d537996f65bdc5b156a987a25aa29b2c2ad23fd3dfe43c9362ac9b0ae4b26528786e24a1ab62d03f07615b2609c96c8a77b04d4b6352c1a5824ef4b6252c9a5964b245f8922523aa3dfa9c8cf8f17ce439c9548ff716fe4a7c5f190e5254e3dbc95d90dd25565b6465093951fde2d845bd96d317be4b2c96296cb193a43bc65b96e32b264b1ca719390ae4f5c9c9bf4e5d9cba4d92845c25f211547c6325859f23e142be0c9836d215d4a2609081391e893efe87e812523e158ae204962aa6db44849b64eb79d6e249a72ece5d1f7d4efe0148fb0a8e3248c2dd848728e14e7e117893aacbb597477f5363a6c624d272ec1591cb94b36966939f2525403e1b393f4a5c720c441e92e2ad1f5a3c80751efa3de403a7eccfd9201d4eae1d783ad06da42eab44c8312d1142160c0817b290d484e77c893a9f2f461c7cb557192561a94ab8500fa01e59dc90954eb96fe5afa7e3cb491ef9381e7038fc69e3b249c78e94eaa6c7242c9b1522d8f5648b281cc92b137e457a9b1d3632072248c8429077275618c49df53aba756421483b9289125604049915289924a4d8c842907706e240e4491928926f257a43d493ab2dd201cc43d920d282e18ec938528990f6249403992891ce243f48635289a10a41dc81c892326c618c49df4e71abd2249481c89230d4e1ea4738807326f2421483b887b26c64eac1b89289123e123cb0f893b24f224cc87590831dae3eec49390c724b604d431d9310a4f339c4b0f92791275) (q (ReplayFast.packedGroup 6 0x5cd431d88132be24df475f8933123e24d448d9461126200a4130942aa6fb5b6c9b181af26fa5264aa8887b2b664c52800d3632db624d4a539137262a56b49f7875529014df69b196db241624d431d95bf29fe4df4409973512365544a539001024a049c0ab8925123e21f489b90f529363f149239148a0035b6c9b195512be24df4b9a920b126a18ecadf88131d7e24cc48d94a721fa06bc80093251dba39fc7d795ad262e1d543b2948121893ebea3093632db63a4c7c8893108920ac41dc906b1f5e50ac48f825f226e12b425a8eb9127e065c8bf8e1329953afe9b196db241624d4adf891b035e1d6482195ad26aa3e449e79597096e3afc0cb95f5123e384c800932502723b7473f93c30f961f3449d84491f3d5cd649a937d123657c4aa8920b035e5cd431d881306e24d8cb6d8935241640f448d88b50f4624c43ca879f2b7e53fc43d81af089243cc49982b107723ebc48f9137293648ec49494411cd241ac77f8031200243f49b04e69925239a4498942b2132097412f8e3b20563d049c29387039a506a7d7cfaf126143ceb6d9363126a246c0d78759208656b47c884b7123e4bc443c8924ae6b4d8cb6d903d126a43ec1b88449207e0ed47349735126656b482184b71f22247c1b890f325e22492b9ad5772d265cd449850f3a6c65b6c1b891311f2243cc25e92891cee065a9bed37d2be2554443d93632db624d448d90fb207e0dc40d79379088e0fcc73495cb2b5a24c47c89577126643cc25e84b7032e247c8309288a6fb5b6c22389352be2554490581af0c762474adf937d1f3621ec1f995c72b9624a4498933b12761b74493918909ce13dc278965d244e54da99dd6db241624d431d95bf2be2111c43d83f32b8e24a4409937d1f360f341e4892710f248d499d8edf1e8a57ec7b1887520a5534e3ac95aca6fb0dc49b196db26fa24ec90589350c7656fc48e84472aa206bca6995c707920f8c49495cb262a24c47c890bf288604d4099902b24ba247aa21d6db1f22565c0ce8933288640aaa69c4472be2534a9bec4472be24df4a69c87b07e54df69b196db126a111c31d920b2b7e1b744938371123a4df449494ff2aa206bc1e995cb262a4dac49894d31ffa461c9c396a92a8204d4b254ffda6c65b6c98a8f9126d624949258eaf116221f4a1855f1abe23d6448c90fb207e4bcaaf8d6db1eb257c47fe971912653ff6b6d95512be23ff47e0920b1eb2204c45a837b207a21ec31d870729fe24d48c893511262239c49d843b05ce3e9c05380a121b221dc7aa942f2bc641fc70c8e6b07f25444a218929229a04d494490f5123d3f067ac8fc0abe3554487d903f1eb24c027fecffd1eb2554490595f12cc653fc92386dd127610ecb189015102622d4902893506e24d4420a8e2710ee3d52b18cf591f8157c6b6d8f5921f640fcaf85551adb615d449a5695a6c65b6c7cd8e792d2a4d5ab57c6492039568648c95a0a6f311141b883b49fdf21ec0f0559590f648d286bd6db1de23bcc86b53ff887e4e32892d1251255388e43d83f2a00b4d8c56d56dba6c6248290cd6c324322f9c87390dd25524adc768929f27322f8c87296db2009388665492bb16ae4e8cb998ff729d62f9c95f92b716fe4a7c5f192b325523b449cc89231c42388c9ff9595193e3e2465a8fef1df64de47ce92af258a5b64b658c9b2d5d423e5ab8923124e2fc484755bdab7a24c297bd2f72d314dbe1fc9384a48708847d3565dacba00c49214e6d9cda4dba9b1c87926c540164998cd327ba43bcb6592c525962f7cb69946316f55a0eb419004aa53454c1fc88daa6db24449b6893aa82f24aca9f9416a13f4ecc9b189250266247c89b8f13023e24d44909301213e58dc81f89332a523be449d87c52aa24fbcb1892eca6c324948cb90c6a47b249408f9197247951061ff836f22853a1644491a6a3bf24948ba8953231152d681e83cd11694dee9bd920b0e0d4cb68fc94e8a83b24ac111843b264d4d6e43c9363258f249443d8f291f0e57dc48f561fac3e24a2912d29f200a2e2c7558b7a9eff3dfc490857512693b3e7678928a46348c40c95691a6c65a4498a4ff992164c02a8dce792a3546f634a86a3124e248c0dd91bcac3f249c0dd9175203a3adcb0f52e992561a749745311835e5922b8cd71926213df67c793a32e663e247f78f7d16fe4a7c5f48ff916c62decb698be525664aa47689219257e4adc90d922517c24ad495396d919424e54b408efb258e3de67fc921b244a3de484491d517e1471e49a891126a138668768e1922953e9e0d7825aa17f21e4492538f9256241c9c74fc19f824c028a7c073229e5492817cf5911693f061758fc09dc33b947704e0790f621e48ba4dfd9bfa381a966d52725993c76408965b1261433664e90cca0d3248c0d49068a24b06a48924fc19f8224c284ac695212958aeb3b962a9feb3bac7fa52f99efe4be4490508f9ca6423a8cbc073232d409602290249c4b38847124f1f90263c7ab64d6c9215d397672e8922abc3578449556df8d2a5b7a8f8d1f112493c6e78d8f1ca10b384c8424dedacaa24d2a0bd417125559a6b34892aa5f73dfc97d529d9efe4a727faceef1fe9490e34f8922ae1f088c9c255cfa64e4a7449a4f03a6c624847948edf123e3e6c9b99314a3df46244944ecfa4763b3a8b1c023011a02bab2dd1d11026) (ReplayFast.packedGroup 6 0x4d8c98b5125a6c64c52aebd6db126a13b427097372bad55de43d95771f3621e476f5577aaee24a48929177124e112c9215177adb645dc8929511126a24440d490d726523e9c2ba843f1276462c83494611261435eb6d91772aee24a4a888935122206a4a7f90d7241615d494e913f1f22066c0fe887910f6460a86bd1252a5d3d569b193caa2ef4d8c8929577125224d4a8881a921fa049c092891f124a220c44091771eaa53fc11190d724161a3c9e59322a1af435c8f8936c9eab4ca47d3920b087e435c8f8893b0dba4db28bbd6db024a249408d812921fa4494abb8929126a06a449382212652482c2ba929d22ee3d548bc5125a24a049443c8924a24b449443d887920db41b44925125a6c65b6c0d49125126a55dc49495ff262a3d54b76936b1d0e3e44a8889111f7e4b1c11182211276249c8bf8fed2b6a236c43d91532ad644343d489311bda471c980835712661f3c46e8e95211646148f3945126cd3fb687e81251fd93d56b6d8f9102ea3d5409381252bea247c492893328ba55d27aacf91033a3d5482352c7a1863efeb6d96ed126a57fca88920b2b7e3efc31d906912621e8cb1b56ed90f24d8c89289352bfe4c547c89511122224940928fa911b621ec8a996ed284e55aab76d363124a57fc98a8f9110f63b7c0929183035209348c383511276029c05296ed258e0fcc0b38933079248c2abbd3632a22449449a891110f22494abb950b2bfe4c549b58f910d663ea446d550baaee53fc43c89352a224494a858fa70daa4162a85d3632db6249409289110352520c991900910f624ec45d8fab1c064f2c8318571298555de43b96db26c621e449281252a22449449a8911035255dc49d843f1eea4c54a858f910ebe3ea449888db10f6454c76f93c92196509cab550cbadb6482cadf80a521954f26b6d9363126a544448881a910f22494abb893b087e3dd4a85875f12624c547c881252646482cadf8031219555deb6d936310f224940929511224a24d448881a911763eac43d8e0320c6530caff85711eea15d49e59008a08f0da449955dbadb657fcaed5511adb606a422583512a2224cc1b99047126a55dc4988f7520fa242c9e45511adb6112c0d495111eea24d2a88d36310f24b1a892c87b2db64d8c9f981a9224a57fc43c89251dbe3ca40928f9b123e4dcc98a545da6c651727aad6db1f2212f40cd4e5da6c64c52874d36321d1486e9f99326ad5f4bd4b57523da47a3e54499523dadb640fc21f8f7507760dbcae283b1217621e491e4eab8d32482c8918926ad0f5a1c49a5003ada6400c5c58eab243550d6a1a87a9126950d6b6d887b286a15bc35296db26c621dca3392691fd6247c247851aa14f40fc9795435adb650d435290a710f215bc9b18923124a049443d90c9258e530c055893312c23972a1ad36328ce50d2960d09112513b967728f312581495e92b96daa14f5b6c83b81af214d55467578ea7280d534e9b194d312694fce43d93f32aa2248c0d788791e0724940928f02a7e75b6c2ba8934aaa34d8c90581af2aa247441b893f308923d54a9f86f70c761be443c89252a224fd445a887b11a6530c72f8133023e247c89b944513224c44ae096991f4a24ec7c8919b1112500aa22d3632db604cc48f9137023e482c0d78931092253d443b88752afa0ec473191951f4a42eca228f452336249c7b18f051e265514a50557da07e4c029fac879124a21ec2248371035e55447aa86f70c76544437c8345069e54fca61811f27ea55f420a909f126155f68ca83f52aa624eaa61d363298554469b188791eaa1be431d86f72a7e4fcc1b89551035e21eca8889292afa530e86381931f36530aabed3632db63bd446989251cbe04cc08f891f226e48ec77e95c10f3224c2a88d3f310f2227c1b888d31eaa1be437b953f2aa2482c0d79511067e24c43d18934aa234d8cb6d887b246a3bd449292ef1f224c5498b8f9b218e544480e918902fe3d1497a83fd23fa55f4780905729365c3c83a5021a07a47447ac83e711693d5649a96db27e6482c2ba890b0e0d4fce43d94ff0dea21e49f98f552042573a9f9d3fd27e65242ae7c8790de655440d795cf08924d8c37993152aa20dc47c888791d71524649293fd2c6a5242ae7c15b1e053ae6b6d9363124a53fc49a92f91d7206bcae793cf25f61bcc37886f523a2482c992931b1dba39fc74994fd127e39549b08133123e1244afb84b5126224ccaba8197056224a4a4394652865408637a86f110f22494379955123a2482c7cd95c9218e3b7ca88901d023e04cc992931b230e247c76e8e7f12761244246846b12624004ae054fda6c624948e8920b035e573c9e793611cbe056c0998f452636247c19f94fc9eab21e443d95511eaa249c9fe902127a64fd2810cf55124e55441f48879124a21eca7f90210daa461ca238e672051408643c892510f6111c1b884151eaa55441f486f329fe24ec49a90212bc638b497993511f2a24cc18394d89c5b1e8c1a789309eab55441f48879124a53fc223887b0de60dc492386cf0dba1054af19491126a24ec458887726a2481c7aa8e2d2a2144c69b189350eb244c2aa8c37126c65b6c49a891b2aa2482c0d7973521f6112481f83b524e24594ae595ad26aa1e7c4988f912aee24ccacb84b7123e04cc8f9892512761ef482a90b5224e3abc9255735aaa2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c9368934a51b248c0d5892306a6419443c8924abab440485f5039921a58fc35190af230e40e449491d92056575296ac93b220221d443b86a3121a3eb496a81bb230e24a4b12928d24753c5e7778f17197e32a45ab8bd7203248ec4948c192cf2401476d91f72a354a3649d928d11123bf445a5255826a421408f92552255491e43d9246aaab2464aaa5247a48e248c09281ab2b1a4ae448f93732b66397295cc8792ab1491e923890d0d460dc49f9963f257259a470a863b10f2556448f9619026a55a480e9727230e4d9449d908b1df20ec481f920eaad304d4aac891f22e24fcc7cd81d326ca10e449d95e10daa249cab4902927a239ba9b2c371126a39747c891852d3224cc81f82b126d24c02b0cc8790d46243470a9360a48f56d449a5569826a047c8b895691e8a491c4938e6f27a221e480e53d1812604cc48f958d27a244da943c83711b556ae7bf8706ab1b56d449a554daa9a249a801cb8b27214a6e94d90029ca7461448f4e59926a56d4a6954c59f3640729bdd53f2b6a4dea7f7c8910f2a22d29e6c923024a4f328afd5b51269597e8808879124949b6ada89151c294406459910124da54fc83b89352b6a597c21e844b134624ec9bf915f230e24a47f78f912816531449196e924da54fc83b91871fde3e44a058e591ca61b7449383d1288e56348b88e6f2b5644049439619032e0ecc4998173056a4d92943c9352b6a4a1c45894a29fdf24d443d929d2bde40747f7936d2c2d440648a8934a4db22cc49a89152b6a405c225965facbe24d4ada926d1c2b41dc0d79016a4db21ec49a95b524da453c43c9361203a38548c391011266463c96f8e212b79463e49d89352b6a1e8c980918f207e570a880d26d23ce56f649a95b510f256f4a85526d90f221ec49a95b526c204cc48f91372b7a4c048b293551e2655b4499837324da44043d18930a4db24d4ada887b2b7a45949b08133123e44dc9aa8f132ada24cc1b99301024a248c09a811f21fa204c936849129aa3adc498892912764244a0755bd90f624d4ada9361023e40fcade87590ebe24cc4988eb706e6484ca0755bd90f624d4ada9361023e403c77c8eb71275597e43d89352b6a4dec9bf90772a7e55dc491863b2cbe24a4ade891f226e5714a6a88bb25e621e4943903f26c25b6c895811f1cc156f683b887b126a56d4099887926c1571649d965f125224d4ada937b26fe54fcabb89230c7641dc43d913729aa4bcc81f95c5126656f4afc834f26c2047c9d555c5a07e21ecada837325da57141d8912b1f2252fc77c90bb1c365a42b2fc9352b6a4dec9bf953f2aee248c31d907710f621e49b0965f2db6565409981351df249c4111891f2706403c7df96ed20f25a6ab6dc9352b6a4dec43d893b2db64dfcabb89230c7641dc9b08133026a247c89b965f125222ec94395ed2d3240fc88491651dea48eaaf6d13722ee24ec45d8f912bda43847df8ecaacbf24d4ada937b20ee21ec9b08133123e04d408f937f2aee248c31d92711f363efcb76918920aa249c9aa9709207e403a938c9352b6a4dec099891f026a047c9bf9577124618ec83b95ed2bee5b1c499833d06e644049b492709d6f21ec49a96db22e21b548c386dd12523adc4938879203a597cb0f95ef1cf23e44b1796c72d5239bc19e809d1c455b6e43d89352b6a54fc8a7937b230e21e480e4f399e7224a2807c3b1201e0eba85bc9292a2242da857c92b2a7e405ab2ad655126947667a2811f23b14ef6a4d9386a817502c9de90aeabdb3e448924e21a38e247ab9bc935221a3bc4b9b527990f6199483692f524f140168028e20a6c74d8caf64f7da00a3df27bcd0051ef13b3e76796daa5d34ba4b6d4efba00a3bea9b9d3732db5581eb0396daa107420cb6d53cba6c64f2a9fad3632795432e9b193ca9e134d8c78454d7a6c6535a964d36325914f269b193caa0874d8c82155ada6c656b2a4dd49b2db5441688296daa78f4d8c9e355f7a6c657da7ddd3631f75437e9b190dea7a34f44b6d56cfa00a5b3ab7cd6db200a5be2b06d60d2db5406680c96daa72340149c855d3aba65b6ab7bd0052ded5cce8029732ab7f56fcb6d5059a6c657b2af9d5f32db559e68029678abf34d8cafc5619ac325b6a927d24f2db5542e9b195acaabb4d8caae50e1a6c643827bacf752db556cead996daab4b4d8cad24feba6c63faa98ad36326295346a6896daab07560cb6d554faa9e5b6a89cd36322715466a8c96daaadb4d8cab65465a6c65192a40d4812db54c4e9b19312a9435284b6d54e1a9c25b6aa5bd4b72db54fbe9f796daa8ab5154b6d546ba8d65b6aa6ad4d52db5488e8029222a11340148445295a00a4a52934d2692db548ee91d96daa4b34964b6d52319eea5b6a89bd363226d442e88596daa2234d8c8885115a22a5b6a88bd363222d42a69b190a8a147428cb6d50c5a6c6431285ad0b52db542f69b190bca1434284b6d5047895a5b6aafac4b12db54dae9b1936aa6cf1484b6d4fb59f6a5b6a9abd36326ad479e25e96daa30b12dcb6d508b93625b6a8e3c4b52db537b627b96daa21b15c4b6d55b58aea5b6a7f6c9b72db54b1e27396da9f7f13ccb6d56ed89ca5b6a8bcc4e92db54db627896da9c574d8c71551f18a525b6a89fc51f2db541a629196daa31714acb6d50d78a5a5b6aa88c52f2db545de29296daa62f) (ReplayFast.packedGroup 6 0x6bc85152afa54e4abc60c92cb25362f7a851c92b20ee06ac49186a3214624d28e2c9030daa56aa7f4cfe92e662d245b08c4f1fea4f748e296f723e9588635a9620a8fb59dca3e9326abaf479c98b50a9888224ec45d88daa0b324d482c90a9221a5444aeb51ffabfe44349644df7925656d480b538d835e4e32aa6d1d52a9937be9b586b31beb274c46d4df1aa224d5a978c1af25e1444e889892aa2c3458448d8934a2c345844938df11bea37bc6fb91ff279a24c443c89252202435435188172a52377488e81bb25ea54b449d8935124e56d43d190ab296a43b2a96c9292a5a589443b923aa23b205c35189252202447481e88b50f4624d2a94d3cd126221e449290d5102e1a8ca1a91011be237d46f78df722c2249c8ff952921fa0494099891f09224c640a9967503a642cc88e8ee7207a40bc0575675a86a02dc0588ee71eb259d48765529a19221e449290d50d4654a470a9196aa5356d449a50d5a2c2249c4918021028a049486a5263916e236a971c9250d2a24d4ada926d25fa21ec9b05161a2c2440443c8924a14324d43d190a0a2c3458443c89249e1356d449a5161a2c24f3478492fd12693bb64918931123e124440b93190b7a16c443a8eed25c6498c45f88daa5fb049449889230266247c248869521fa205c98d9077263256d43d192fd27ce55f445a8933127619e41b98ef92a5258fa784d0c90d2a24d4ada926d232d3bb6498891f0e12461440b8eed09223c228b0d1612b6a24d28b0d3cd12622464a3056139a7234dc18989352a4e24ea9e6c879124a4f3449181252c254f369e6893322c246e4afb9467123d45868b086a3124a2434a1a8f9b237237ccad5937f2b4254fc49a8f1b1eb248b492a824d088252cc49d808d0122501a92ac90d0d4638547cd887728ce432448f92552dda50dc49d4f1b924a2434a1a80231f3646e46f991610d464f34499924701620234048892723fa3c6c9ae88910b624f8c46d887b2ade5b7a8dcd5b5126937ce49293cd2202491c7cd920b230e21dc43d890d286a008c554893310ea36cc6d28bd72576334c6f88def1be637d48dc935b16ae5b7c8c296ed2d0e3d244938bef23aa560c36796b12e6624a460c8b4928c6070c86390dd16c22dfca759467026a5a0c5bd8be717c6439c87292a9254e4aac7b78c9f272a459c6f080911fba2a447c196f72dd62f7c96592c51eda326c49d92471b6644046d2890d126a3514a6d8e59241e32a4b4793411962313ca105167a86a560cb99893b15522a3c05889351a8a396490782e305ce5a3c9a09167189e59a48014f49a26e461448694351e9237dc6f88def1bea47fc0dd80b1125224d49078f590da243848f8875b2c024d42b6fc9252ab2247aab7d1371e324fba946d147293a526c89b891ea2c3249497a9161251a3e6c905cfad1249458649292f529394a369e68933123e461494e8934a79b243443c93cd251a3dfc0d794351e9237dc6f88def1bea2494a49916106e60ac4905956f22d20eb412693f5126a5b7c49391ff29663e6c8cb914f03a6496408f81351ce2065ab6fc935226e24ecb6f888b0dba18b431c91f929a24a7497d94b7023e04d47d290372b3d482e492916106e64a347bf920b035e0d1cb2b95d52b565b7c367893b1252110443d93db246a42eaaead657124a45841a391d105620dcc9469435292657549e68f7f241606bca9f86f129be4f6cb4c8f9124b23e6c7df9139126a529cb8490e123d9537e7bf920b0046093422089351276537c44591371eb2413c05791631d5e4142b2bc92522c20d1c19f835323a20ac41b9928d286a524caea8f7f241606bc6fb8df11bde37d449391ff2cae54fca00824d27ea458ca59887b20424d7c9b05401868e47441588373124a524c7bf920b035e5a6489b92591f363efca0094a7232a521c91d949b2671595e6f88df51bde37dc49391ff241606bcad5949522e2054c85981bd230e3d1449d837d2a5311041d85161a51a524caea93cd1efe482c0118df71be237bc6fa863b102656841b982b122c20d4c19f8347292a529ca94892723fe054cb2b5529a26e45c4b6f86cf29f624ec49488772a5240ac9c251619efe482cad088130c7606bc7a491612dbe1b6449a893b08820ee477c94b7241e1d948005161a2e23dfc90581af1bee37c46f78df5124e47fc8b0949502a642cc87681bb207a24a445a9465126945866fb8df31be237bc0929160acaf249c7bf920b2b4245c44099435216643b40dd903d204224a445a88770162595c7cd893524764be29e6d28d035e21e49e68924a51b4a3449181ab06a6419485f528da51a3da415883732bc25754a499679075a4f6c1a383731cc65a4c35189352b6a428cb34963f294e45c4b4c90391f2224ec87092c09ed31a8c31d90a312695786af0928cad930124b64528d90f22492af0cdf11bea37bc6fb94352bc2249c8ff928d2cf2491caea8df3126a56d4b1f91712dd224ec7b4918708a2113c8a58e6f275e4e9c7158fcf05c6458ab74c9352b6a1a8cb748373056258fc8b89493134a45a4a12943b068e529cada90af205a4964977892910ee5692816d5b51f364db4845940121c23ce2af0d28d2cf2524c35195d5126a56d4b1f96e9215e5c6caf0913722e224a449d8373134a40b4a12943b023e04d47f796c723b240ac92c84011f7e4e16a4d9384acf3)) (q (ReplayFast.packedGroup 6 0x227c74e8e999dca469aa54c44112554706495893526ae59dc8e0910d0f524104a5451c1a37a24ac49a8925024a04cc48f892321fa4d5cb3b8eeb1de611047aa893b11724ca482a95ff226e4d549a893672316227c8e0904f234e3a642438ee0a37b24ac4c39357a6ae24ac8de95b5126946f649293571256491c48690a310f63bac77793fd2ab2555c48f8929226e45d48de967b1e32526c7898135202e4dfc49188db0c7645c4b109063232a40fc9aa5357924a21ec0d794c512664d5c49a95171dd63bbc7d395571252088492d96f123be45d40dd91892cf6247c09a928d1f36248c89b915324b2453c04c8f1311b655d49aa91d925da39bc31d94faaaaf24947758eef2a22569489b95569f4f3bac7778fa7248653fc494924f25b656929abd2311269545e4858934a6e74dcc7cd8e5ca98b531449a951726ae06bc8ff551790f653149ab8879124a545c4948fbb23be394aa62d4c5125645f46d98935122a516c97995b510f2249478b8f1911b61cdc7dd52f3926a56d492692f32d1e22c46d2545b926a2454ada8ef31dd6516c943517d9256491c43c8924ade34fcc1109326a5ef06bc97b54c5a98a5bc48be822122de24ac923892525d224d28bed4c52de245f44959171248e24949748934a2fb24a4b7894ff2a22493c43d8879124a45f493c901d123e3e6c8c28df0a98b5bc4a62961b0e7a4b744948df122be53fc9ab924f0cc6545a8afd15f12694b76b0d887b298a1cf4b788221131224ac43c8925203a57bc49a561bade2586c49592dd1be9586e486958b2c364e7c49456f1a98a5bc47fa95da9f773bbc7758fbb224a24a47cd949eabb724d4aed89291ff6247c874892b221657e4afb8f9b10f64622874d185126a3bbc48a95b521d244dcab78f1323de3a5a7fdd5db125221e47fd55db926a3bbc77588c322be06bc6fa95db0e7a3eea8afd511125656d478b4ff59fea24ac923887912493fd6b7881af24355bc6b7884492cee53147fa93a32e6624ac627924706f624945ea869d0872457c49d893521422e2cada938f126232a4afc90a32e0e24a460c891f28c60124b649145211d5bc643c96f0a3df1ce49aa56f1a98a5bc48f7892b2cee21ec492962b11b61cf48828e5d21be3e6c9088928a20b56d449a562b92563c6478b95b5126947be43c91ef126a59dcab5962b28f2261c39c893b23fe4932b78d0d51dd63bcca3c9509127657fcb7852f19f22461497854c5a98a3bcc77596871fea3d74882935718a221e44928bd72a2e24a460c9463044206ec0d794792a12496c49d95ff2cee3514b7894db155224c47d6935b200a39e2a8bc1af2a223bbc775887b2a2e56948ff8934aa2f24947cd9269218e4b240998e532a2d4d5e43c91ef9dd63bbc7bf946710f6247c8c295f71f763e6c8f74f17a26e519c48f51059256441449a95b5226e519c48f528792264a1a882d10510f22492882d5111252518c627892b298a334c7798eeb2d0e06ec86a8aa910f621e47d6807b1ff659ec8c18f9b123e248c87e9185220a4a744988d471e2d5c0e4918b571df54f3698b95ff2a1153165c591e7298a4f34b8193172b6a24d2b81c69d2a7e3c6449a970327e6246c6fb53cd971653149e68929125608849ab8f19035e4c9ca3e84491e4d4d5e495822123ce545ca8453cd92564f34110892b23ce54449ab93cd044e24eca7f8663216d4f367778eeb279a57fca8454c599a63514a628c511f962fc49ee8b3f298a24ac85e95ff1716479c43d8b8b2d2a3e6c9ab9511125245d40c49650ad2b2e2c80e90c703c6062499454c5924a2e2c8f39247121a3c9c43d88c31e3224a49ab81bb29893f2e4928b8b23ce3d74775892b217a57fc7e589292d2a4e1c0c4887b22824ca29c3c87b218d3f2e49582212a1142f64928b8b23ce3bbc7758e5d279a3e6c49481bb044242f47e58183270d4f769ee8bd7124a2e2c8f3929b03763fb472e92391f8d3fb64928b8b17ae4f7494d81bb23ce3bbc77595ff1f8e43547f6892b2ca24d5c11095652a224ef29eecb8b23ce2d5c9ee89292a224d5c7c38924a7bb2d5c43d967a9f8f2f5c7fa93a32e663f1c5a48b6117025afc5f392bb21ce4ac495b929b2d062f8c87292ad1da24e54a318b7b124a06ec8f393dd1de63bacb438f5d155254f47c496f72dd64abc5ef96d9259643bcb6592c518325a5443d901ca5373fd49d197331f8e2d245b08b812d7e2f9c95d90e725624adc8f393dd1dde3bcc77596871252305ca8893cd244a4aa49ab8be31da23fb4872939515524a9ca9e8f892db25bdc877929b298d544e498836f2a254bfe48f92ff04ce37f47a0505da64e417486986a30d3a248c492812510f6549486350d3a64e2434993953f21a641748d6893b10f624d4b468879124a5564880914f123e432476f91c728ca4384abe8191026a248c78f94a6a1a74174993953f2436491c492869d121a405a82ed3272b6a24d287ccded21f2417486990b4a15f242c49a515facee1124495915f215d3d1e43c8bd6ab272d845c052f1a5e2247aae6d0cd21de57349ee95931922323c7a187171e8d4ad687292b517de2f7ca9e96f92da548e68bc9239273157a62478495123e24c409995e922754e667cd88791f954e569ca93992c5a327a8e2c6a323894d8e94e93632ad54b5e96b953d124d43564869434a79b479c7dd51f5a462) (q (ReplayFast.packedGroup 6 0x3e541dd8e5d12664ff47ed8f91238e581c83e893105d6583caa0926b26a24c043e8903f22863d041e991e107e63d14970933d04e609ec1439371053639ec49e81a5032d450e499914306025842935d571126a58dc480965f1256111c8238f9512664dec9ab95ff2aee249c8de94d1124a39748e38f9120fa24c4aa0960f2c0e0eec7ed93fd24d60c047a091e11e8a55d411e94652c3d411e45895712c6e597c49593572aee249c2239047125206bcb785047926a24049bd95ff26a21f1449391bd29a221f4ad25357923e55c443c9356aaef21e4ab88f9512660dec49289352c6e2404b2f892b2aee248c223937b2bfe4d5c48f88b126a24c0482094d11cba3e448e392ed102645faabad37b2bfe24d4aba9465125145fe49a890122fe248c34c87cf0f7a534472e90472bea52527cad571126a58dc480965f12564decaff8f9526aa1ef49ab891f29a2461472e5637aae20dc4b2f892b127658dc4938227218558deb1b9571126a242cb2f892b2aee248c34c9525124a0eec9bd95ff127610dcae48e5d1f22386caac891f230a24cc83e89312c1e55048e9881326d650cca6a926b12520c041fc82232a360f2c9035433abea411c491935128663aeca4ad451292a41dc31793cf28e224fa83ec935121657fc83e946125da4c0270dc925023e460c70d8194a3a706bc8e955c9926a55c449d84372a4a24941dd890b2cbe24acabb892326f657fc7cd95c9203a431c97a8133123e422c7df96ed2a163e54499923d10265184498960f1e86249c34c918a9e8724d4ab8893b086e24941dd890b2cbe24ac9bd95ff237a089c1e68fdb28723d0caa390c0a47b55c449a965f125624ec0d7923ca31757fc49a890b2a162494099891f226e248c49594710eaa1d948c594391e864d4444887c71e0e47f44699077047a05ec992945128aa435c9b79116a317248c49a91372a16462c9b387550eca514449f862f2bf55496a92902511624db448f937b2bfe24d44859461126200a41758ded258e3e6cab8965f125655dc491869f127610dcb2a9351260224cc87c9079277e3ec489d834320fe4a22812d52526da247c6f696372ae2597c495957712461a7c49d843726f657fc861938d21f224a449a890b26a24d543ca903f204a4bdaa92d5252ae224d4485965f125655dc491869f12764decaff912526d63a1c85894d5227e19249a8930111463e347ae8ee31d2a566a858d5712cbe24ac49d8437271a24a2a92d65f125624ec4938227218550769b69492ac6f58dc43c89249f1b4decaff88a710fa3e32b1bc8792c6d3ec649a83e907d63ec2b1bd637220255c449d941d26f657fca928189216158de80d8928aae355c44958935121621e44929637218653fc0d7844b26f657fc4589301207e21dc45188b310f655649b0891f023e04d489b900f1df23e9449d912d2aa250c2b1bc93512164decaff88b126024d447719571125621e4492887510ee22b4459887b2caa58dc3b28933126255dc49195e92ad6524c8a991371bea3c4c417886910de53eca4a8fbd2b763b04a3591151d0a24a4b0f93fe9d83525449184870b823b0498d55e9abfe49a47f5851b015257a29bdd37b220254ba82ec699124d4dee43c8924a6af24941dd9558a3fb24ac993912329fe47f2ab8d10110f22492851c1af2145406e49a901b10f2249280dc90b203655c49ab892b26f645c482e5357aae24d5c80d8f7521c2247c09990c910ee3e6cad25571a6ae242cab88449088242a449d88770c2e184c795923b20b247149fa93cca6af242c80d8ef11dd21e549ab957108921104854893b0c263cacb9b9431238a57fc9645571925656d4ab8966912454d5e3ca890b26ae406c9e3892b2a7e4decada90950daa5c54b3489271276248c43d935b229e24cc99790a721494f1e9ab890b20363dd49e3905d29fe1e5477795251ff240fcabc90c89ddf3bbc7748ef1127622eca7453c7830a06441b9893321923e6c9e35357926a406c9ab892b1216531491891e721c23ba477895d720ba53fcb3b952528ba44dca18935120ae24ec7828227124e21ec76f96af12463aac8fe51e7a6ae24ac49a890b20365314918946126ae24acb3b901b126a242ca6292311262524c8f38932abaf4d5c80d893512565314918967720fa1e54a6a893121c2575ca3454c5a98a519c48f51e7a3ce534aa62d4c522a64d5c49589351216471c8ba9179aad645e49b15175887622ec49d54c5a6ae24ac49a84491c0559de43c89249d0b24ec7a190551d094d5e9ab887912494d5e49a890b26f656d49238e0310f221ec35991372ab2247a80dc1af214543868e390e0aa8f0fdcaa3901a9ebb089c9f99478a37b21e48de892b1eba4d5cb3b94c5126621ec8ba90c720da24a47cd95111e32562c7da94f30c1e58e278cd1bd125611249ab51bd9eba21ec86491751f3624a4a8892f912693d769ab9677124a53144998f5d024a04cc09a8923123e24d48de924722021a8cada8e15226e21d443d95111e323c4c49488db27664d549a881bb20c624c47ac88a9113e40747cd95252bde39e492c95f50126065c81583db21aa5ba4aaa8e98a1ab049449186a321aa093412392a3229607ec2df94f49eab24acaff910d1eaa4ca28ded1bd125624d49ab9677298a3bac77991c1295224ec82a844910ea22e4b14861310e247fc82093b326aa) (ReplayFast.packedGroup 6 0x3e1c95656f59f0e5bd2a18c93511f650c28b2d15311b5544eaad84492192205ca895121a2423a12991d559124948c60d7955a9dd356fcaad87951dd23bc4485957124624c8c8b294311cba24ec7c89185238e24cc83e92ed1262596cabf8eab294d569643b95a4ab6756cca5b5435aae236927c3d5bf18a1556e49595bfab7e246c49a55bfab7e1a8c86455bfab7e21e449255bfab7e556c7c38d891e8e21eca1a8aa92202491c43c8da51b6621dc43a968f2b5641dca9f8b8b22e224a491a9133123e4f6c49d8fd9252624d4ada937f226e4d84092813516ae5534a118fdf257e249caa8888b209e50c295fcd452576306449494631f1e2f9c95f96b116fe4a7c5f192b325524aac95a92a71ede4e5449d9527123e46f4a9e8221231206eca6893a100f657dcb9990832a323e248a38efb22a64b14a748f6d1db65a047bc92bd193a5cacb7193e717e2488a9edc9352d1e56ac83b88792b7e556c1b9887b2b6a4dfc9b084411df20ec49ed9369214d45c6b4795ab2a7e41dc43c95bf2ab60dcc43d917126fe48a448f90a3088224d4a329361214e04d4842912aa147556c1b9968f2b5641dca9f91712452247c43b893529c324ec45d94e1226d45c6ada8934ad1f21dcb478f9b22e21b5449d90a31e12440443c955b1f0e21ec9b095a51df25094a535171ad1e01dc48f807b1f3645c443b95bf2ab60dcc49492fd124e06ec9068e152bee24d48a792f924b25464b10940b032e39bc70b92e12876100c7268e45126224ec98387a32aa54836ada8934a5fb3c2436e893b2d1e24d4adf90a31f3621e4880955b06e621ec8a7925926c2502c77c943b25f95a3e8b8910110ee21e4adf955b06e63e1c43d968f1252431c9069559203a04d448f81bb230e249c49d90a31df2509449a92e32b6a3fbca1d9137293640aca778f44ad1f440443b88792ab63e1c43d86d51276428caac90c7123e3be449a94252b6a529c91d9136aab721e4492955b2d1e57bc9059263037658d2af7c879124a24cc43d9559123e4614af78934a4c721e4492924724c624ec499957110f6556caac891f230a48d49ad8f87218e482c93b81350376249c77691b926fe24d49a095acad1f3064adf8879124a491c931893b2ae236946d9968f126650d443d955b2ab2247c8c2923528c621dc43a935b16ae334c7c38f4725762aa47cb90c7241649dc09a81bb2a9a249c5f796b12b063bb486e94eb16fe5ccc5f38b4921ce2d84954968325562f8c87292a71ede4e548dc91392d0e24d46a290a12b5a32a49a08c4f282e5b645c597172d7e5b2ca0295cc9f2f21e4492893310f6556448f91852bde24d2931c879124a491c499887b2ab6556448f918510ea3e1c9318f97241657bc49a52639062498aaadd5712ab622744948879124a21dc499887b1efe5564aab891f230a529caae555baab649b449a555baab624d449488bb21d61b5443b95b5248a53549a8555baab6305c7a3935b16ae55c4494901b171656fc7c3954f27465ccc7fb92a9257624cc43c8925248e21d4b4494e32d625b0c5f392bf255650d45548b4916c22e049128be3256a4a9c7b793951b66369449d968f0882313c49a8d4521425b64ada95d31bee24c465096812e363e744938bf1237a54f47c496f92dee5b4c5ef92cb258a5b2c64e8e25218a22d4af9935123a2201c82585df0bae45a4b73906321d634dc6f786b10f925042862d5b51252406c5c5954f182e249443b88751f0e3d1c43d943515521e54a3294392b4a431448f8f9b1d463e4409993e90052482c6f5954b25fe584c7be555baae224a4adf893310f2249492396892ab61b3c36a892712763d5c45a8925125246f443d9559123e4614a6b8934aab7428c4948f872ab622ec87592571252556c45d90eb2ae222d449a94d5a03624cc43c89252b6a574ca6a92f1262d556e43c8925248e24cc49496892ae256fc43d893b1eae22d449a95b528ca556a7abd0a31f0e4744454904b2be63d5c9d552579152495ab5fcc4f2d622d245b08b812d7e2f9c87392bb25624aa495592a71ede4e549c88fe925ae3e0ab8bc9291832518cb8b535b92664d6cada8934ab7f24d4adf863b219156feada90a310f637dcadf93f32ae221e449295591e3a247c9b090fd024a04d408f958512624c6c7b1882f1e8a37d419f88b71e6e24ec43984411df240fc3ac948d07714c6e98d906b12623e1c43c892510f6556448f913710ea21dc8b891611f66541c4938fdb12764b5436a9187288e01ec494960d2a9242cc0b5817320560274b26833f1cd93f6e43c887b1fb646f449889252ab2247c89b8877294e48eca50956d12523ce4201893323120cfc84b82b11c6144c648b913112664c54a30941d12613c0e0d4923110f621e4781511f926a240488f879f2a6d43268648879124952dea5b8e5ca24b471ca689124a193432443d8923024a248c7c3892b036e3ab4a5b95b32629432648f8923025a01dc8644eadabfe3e1c4918ead2bfe24ac49a910d27924022966c93b259a3f62922c9290daa22ec82a87c5248a56927c3c87b124606ac43c8925024a3ca47c3891f296e4a7449a52ada55a3b427fbcff72d862f9c87392b317e22f8c8ea929f1692564a996c92b12024c9cb7894ff2aa24cb2ab8d571126a58dc480965f1256111c9bd95ff2aee249c8de935729a203f40839047124a)))) (q (q (ReplayFast.packedGroup 5 0x418e49a9231127621e4886890122ca418c43d8fd92ad6454c701961d105e519c48f887510ee4324493869911164d34a47923729fe4552918c37124624c9c92d8926a64f24ec99394ff126a3dd48648fd910262404445887b10f2234caac8f2920ea45fc48f525b9276443499394ff126a3dd47ec8901237a496c4948eef2626524c4999655230a3d643cf891f22225272a49d313127624d4480932729fe496c4948eef292646f49f7925b125224d47ba95a4a62724d47ba8fd9262624c2a4ec077293a00a40f280b0aa2724d480d951328b224cc82192f12a153f6649a965b1fb2406c49d921b29fe47fc48090c910f621e4a3388d310ee4d8448f8135226e538449492652de24174adf4fd992764434b2d893523fe36245549527120235147ec90c91b6621dc43c956b10ea4a4c43d8f4728ce454c8b29361123e049408f813516ae508caa6954b1fbe5ac45bf90410f2a1e8ca32889f11524064654892918324e8c5a48b6125ae46f43de924d124e2fbc8d38f312a0e184c74e8b8b1dca1ce47c352d78f2a406448f95271202432496b912528722e2c76d8f7ca08324d448f91372a4e24046a290c9208250c496b91251de245dc76d8b8b2585443649a890121921a9c3d4887710f221ec8865165a2ca55aa8c2d18527de3972961d01918323df2962d2c525863064aa790889e53049479490c726e6247a8c1c125122221e48c1915311b6418cb0e8f552985460e43c8f29123e04948c189112ad645e4a138f9129064ca47d4819b127607f47d58928a4d321ec86486a7126a242c43b87a910f2443649a910d24d23fac28d955924cd49964949265207a596cb22925b27f54b3640b90c8ac3b478c092961d298550d6a1a92ccab7f56fc996518bab7e462a8bcd5bf22f147d68fa955aa5e34bc4aad5479ab7e51e2b78d6f12ab53d56adf8f54a4cb4994aad538daab656fc9c651ffab7e47fa993d5bf264d486e90d955a9d573aacaad4f879f0e4862a41d55b2b7e520a7becf871ef94f2e9e5955aa197432caad5123ab7e448ab65cf872d95594eadf9652ac3b56fcb0e4f759eea556aa7fd4ff2ab55426adf9508aad756fcab554b7ab7e51e2949d43525254a567c39294a4b756fc92d5237a46e556aa53c1af2ab555fe111955aacb706bcaad52ed8882556a83ec2212ab5471e113955aa65356fc9945733ab7e4c9a95bc43b2ab5406e224955aa3c706a4aad4fa99f52556aaa8d55112753c0eaad893508923c0aaa8d55123c5444eadf81932226406c4945571aae222d2a2cd45921915566aac8924a6272424a305069a0d24c4a958cf8725624ada9d0d3a12e654e8e9d19732a55b) (q (ReplayFast.packedGroup 4 0x44dc3b29480a94f57fca539328a7df24d48648fd91026432c49386991276240444595710f2a443443d88792646247c9f794392aa21bac91893cb2a16469c42890692bfe529c9945069a192249c34c9069226e39747538eaf2bea566aa85c9350f3e1e54493888b21921a6448087cb0fb61f74a859069226e57d4a28925eaaa31e7c3ca893b124e222c48095511d0a41d2865d23112764434865893b221a48c449a8901237a454c80d956aa37b21dc49d8935120246f49188fd91f5a415480d88da9f5b3eb4494887910f64c8c48f8ef12dda5694aff95089f5b21d47d64e858fba44da7d6c93b246224d44808fad2036236a82ac93b126a2404a1c90551d0a21a49a94fad837646f47ec893b126a2404a338fad00f6420c7a394051db644827a3d0c91fb220e45c58f4712764434554953d2742381c0928b571fee518c41794e32d9e4ab47c497032dea5a040dd8fad00f6519c48f883719aa24cc09a88d91b664b14b6590cd193a3334ac48f8f10e24d327c7d46317163e3c5f392bb219224ec8868aa92a7a4e847fb92b12d9e4ab49ca81bb1fb24fac49a95271a8a2fc494a96e3286a5414a64965b25c239bc8ec52319fb224ec8868935120248c443b956b10ea454c8b2882f20c653fcb2d9732a9ff46f449d890129fe41f4a748ef11d9d) (ReplayFast.packedGroup 3 0x24d47ba83712a2555fe49a957f1fb2596ca41557faafe57fc991891f28ca48c2991c87b10f24c8aabfcfd92afe249c8e39478aaff24d4abf965b23fd55fe43b957f23a2224491d887b10f244dc991891ea3a343248e895710d32249c7ec91c728f1474649a890b1fb243248e88813259a24c4976926923ea459476b965b20dd55c64e99570aaff3f64494957f296d48c64948fd92afe52da7eccfd9127624d44809231221a454c80d956a9fb324ec8648fd92196249c43c893510261a64480888b2ae248c488693cb10f64c8c48f95510dd24fbc3de91a710a23c947798f0323c6380c8c14ef3926a3bcca3894a7223e))) (q (ReplayFast.packedGroup 2 0x4e367ec957f256e24d443d965b271a24a47ba9649222604cc48f912321163ba4ad251239fb255fc95b938d1252596c89189272c92444c099891f10f2049487e89352a26594c7ba93151f365bb47df96af2315444e7ec957f256e24d4b2d8f7506e256cc889891f1f2244c4aac55139fb255fc95b965b215e) (q (ReplayFast.packedGroup 1 0x43247ba965b1d553dd67ec957f256e596c49a8f7510f642bc77c95b328ce247a857cfd92afe4adc49a965b1eea0dc4857938d12621e8ca3096c51ff1) (ReplayFast.packedGroup 0 0x10f22494abf8fd9256e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2220000010000000100000000000000000020001000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220000010000000100000000000000000020001000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2220000010000000100000000000000000020001000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 96, 113, 188, 220, 245, 249, 253] 0x2220000010000000100000000000000000020001000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
